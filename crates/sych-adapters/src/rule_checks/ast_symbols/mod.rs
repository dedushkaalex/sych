//! AST import and symbol reference extraction across Rust, Go, TypeScript/JavaScript and Python
//! on pinned `HEAD` blobs.

mod scripting;

use std::collections::BTreeMap;

use proc_macro2::{Spacing, TokenStream, TokenTree};
use sych_core::rule_checks::{AstFileSymbols, SymbolUse};
use sych_core::{Language, RepoPath};
use syn::parse::Parser;
use syn::punctuated::Punctuated;
use syn::spanned::Spanned;
use syn::visit::{self, Visit as SynVisit};
use syn::{Block, Expr, ImplItemFn, Item, ItemFn, Macro, Token, TraitItemFn, Type, UseTree};
use tree_sitter::Node;

use crate::syntax::tree::{lines as ts_lines, named, parse as ts_parse, text as ts_text};
use scripting::{extract_python, extract_ts};

const STD_PRELUDE_MACROS: &[&str] = &[
    "assert",
    "assert_eq",
    "assert_ne",
    "cfg",
    "column",
    "compile_error",
    "concat",
    "dbg",
    "debug_assert",
    "debug_assert_eq",
    "debug_assert_ne",
    "env",
    "eprint",
    "eprintln",
    "file",
    "format",
    "format_args",
    "include",
    "include_bytes",
    "include_str",
    "line",
    "matches",
    "module_path",
    "option_env",
    "panic",
    "print",
    "println",
    "stringify",
    "todo",
    "unimplemented",
    "unreachable",
    "vec",
    "write",
    "writeln",
];

pub(super) fn intersects(start: u32, end: u32, ranges: &[(u32, u32)]) -> bool {
    ranges.iter().any(|&(s, e)| s <= end && start <= e)
}

pub(super) fn push_unique(out: &mut Vec<String>, s: String) {
    if !s.is_empty() && !out.contains(&s) {
        out.push(s);
    }
}

pub(super) fn extract(
    language: Language,
    path: &RepoPath,
    source: &str,
    changed: &[(u32, u32)],
) -> AstFileSymbols {
    match language {
        Language::Rust => extract_rust(path, source, changed),
        Language::Go => extract_go(path, source, changed),
        Language::Typescript => extract_ts(path, source, changed),
        Language::Python => extract_python(path, source, changed),
    }
}

fn flatten_use_tree(
    prefix: &str,
    tree: &UseTree,
    aliases: &mut BTreeMap<String, String>,
    imported: &mut Vec<(u32, Vec<String>)>,
) {
    let join = |p: &str, seg: &str| {
        if p.is_empty() {
            seg.to_owned()
        } else {
            format!("{p}::{seg}")
        }
    };
    match tree {
        UseTree::Path(u) => {
            let next = join(prefix, &u.ident.to_string());
            flatten_use_tree(&next, &u.tree, aliases, imported);
        }
        UseTree::Name(u) => {
            let ident = u.ident.to_string();
            let line = u32::try_from(u.ident.span().start().line).unwrap_or(1);
            if ident == "self" {
                if let Some(last) = prefix.rsplit("::").next() {
                    aliases.insert(last.to_owned(), prefix.to_owned());
                }

                imported.push((line, vec![prefix.to_owned()]));
            } else {
                let full = join(prefix, &ident);
                aliases.insert(ident, full.clone());
                imported.push((line, vec![full]));
            }
        }
        UseTree::Rename(u) => {
            let full = join(prefix, &u.ident.to_string());
            let line = u32::try_from(u.rename.span().start().line).unwrap_or(1);
            aliases.insert(u.rename.to_string(), full.clone());
            imported.push((line, vec![full]));
        }
        UseTree::Glob(u) => {
            let line = u32::try_from(u.star_token.span().start().line).unwrap_or(1);
            if !prefix.is_empty() {
                imported.push((line, vec![prefix.to_owned(), format!("{prefix}::*")]));
            }
        }
        UseTree::Group(g) => {
            for item in &g.items {
                flatten_use_tree(prefix, item, aliases, imported);
            }
        }
    }
}

struct RustSymbols<'p> {
    path: &'p RepoPath,
    changed: &'p [(u32, u32)],
    aliases: BTreeMap<String, String>,
    enclosing: Vec<(u32, u32)>,
    uses: Vec<SymbolUse>,
}

impl RustSymbols<'_> {
    fn in_changed(&self, line: u32) -> bool {
        if let Some(&(s, e)) = self.enclosing.last() {
            intersects(s, e, self.changed)
        } else {
            intersects(line, line, self.changed)
        }
    }

    fn record_segs(&mut self, segs: &[String], leading_colon: bool, line: u32, is_macro: bool) {
        let Some(first) = segs.first() else {
            return;
        };
        let mut candidates = Vec::new();
        let joined = segs.join("::");

        if !leading_colon && let Some(target) = self.aliases.get(first) {
            if segs.len() == 1 {
                push_unique(&mut candidates, target.clone());
            } else {
                let tail = segs[1..].join("::");
                push_unique(&mut candidates, format!("{target}::{tail}"));
                push_unique(&mut candidates, target.clone());
            }
        }

        if segs.len() > 1 {
            let stripped = joined.strip_prefix("crate::").unwrap_or(&joined);
            push_unique(&mut candidates, stripped.to_owned());
            push_unique(&mut candidates, joined);
            if segs.len() >= 3 {
                push_unique(&mut candidates, segs[..segs.len() - 1].join("::"));
            }
        } else if candidates.is_empty() {
            push_unique(&mut candidates, joined);
        }

        if is_macro {
            if segs.len() == 1
                && !leading_colon
                && !self.aliases.contains_key(first)
                && STD_PRELUDE_MACROS.contains(&first.as_str())
            {
                push_unique(&mut candidates, format!("std::{first}"));
            } else if segs.len() == 2 && matches!(first.as_str(), "std" | "core" | "alloc") {
                push_unique(&mut candidates, segs[1].clone());
                push_unique(&mut candidates, format!("std::{}", segs[1]));
            }

            let bangs: Vec<String> = candidates.iter().map(|c| format!("{c}!")).collect();
            for b in bangs {
                push_unique(&mut candidates, b);
            }
        }

        self.uses.push(SymbolUse {
            path: self.path.clone(),
            line,
            in_changed_construct: self.in_changed(line),
            candidates,
        });
    }

    fn record_path(&mut self, syn_path: &syn::Path, is_macro: bool) {
        let segs: Vec<String> = syn_path
            .segments
            .iter()
            .map(|s| s.ident.to_string())
            .collect();
        let line = u32::try_from(syn_path.span().start().line).unwrap_or(1);
        self.record_segs(&segs, syn_path.leading_colon.is_some(), line, is_macro);
    }

    fn visit_macro_tokens(&mut self, tokens: TokenStream) {
        if tokens.is_empty() {
            return;
        }

        if let Ok(args) = Punctuated::<Expr, Token![,]>::parse_terminated.parse2(tokens.clone()) {
            for arg in &args {
                self.visit_expr(arg);
            }
            return;
        }

        if let Ok(args) = Punctuated::<Expr, Token![;]>::parse_terminated.parse2(tokens.clone())
            && !args.is_empty()
        {
            for arg in &args {
                self.visit_expr(arg);
            }
            return;
        }

        if let Ok(stmts) = Block::parse_within.parse2(tokens.clone()) {
            for stmt in &stmts {
                self.visit_stmt(stmt);
            }
            return;
        }

        self.scan_token_paths(tokens);
    }

    fn scan_token_paths(&mut self, tokens: TokenStream) {
        let trees: Vec<TokenTree> = tokens.into_iter().collect();
        let is_double_colon = |idx: usize| -> bool {
            matches!(
                (trees.get(idx), trees.get(idx + 1)),
                (Some(TokenTree::Punct(a)), Some(TokenTree::Punct(b)))
                    if a.as_char() == ':' && a.spacing() == Spacing::Joint && b.as_char() == ':'
            )
        };
        let mut i = 0;
        while i < trees.len() {
            if let TokenTree::Group(g) = &trees[i] {
                self.visit_macro_tokens(g.stream());
                i += 1;
                continue;
            }

            let leading_colon =
                is_double_colon(i) && matches!(trees.get(i + 2), Some(TokenTree::Ident(_)));
            if leading_colon {
                i += 2;
            }

            let TokenTree::Ident(first) = &trees[i] else {
                i += 1;
                continue;
            };
            let line = u32::try_from(first.span().start().line).unwrap_or(1);
            let mut segs = vec![first.to_string()];
            i += 1;
            while is_double_colon(i) {
                let Some(TokenTree::Ident(next)) = trees.get(i + 2) else {
                    break;
                };
                segs.push(next.to_string());
                i += 3;
            }
            let is_macro = matches!(
                trees.get(i),
                Some(TokenTree::Punct(p)) if p.as_char() == '!' && p.spacing() == Spacing::Alone
            );
            if is_macro {
                i += 1;
            }

            if segs.len() > 1 || is_macro || self.aliases.contains_key(&segs[0]) {
                self.record_segs(&segs, leading_colon, line, is_macro);
            }
        }
    }

    fn push_span(&mut self, span: proc_macro2::Span) {
        let s = u32::try_from(span.start().line).unwrap_or(1);
        let e = u32::try_from(span.end().line).unwrap_or(s);
        self.enclosing.push((s, e));
    }
}

impl<'ast> SynVisit<'ast> for RustSymbols<'_> {
    fn visit_item(&mut self, it: &'ast Item) {
        if let Item::Use(u) = it {
            let mut imported = Vec::new();
            flatten_use_tree("", &u.tree, &mut self.aliases, &mut imported);
            let span_start = u32::try_from(u.span().start().line).unwrap_or(1);
            let span_end = u32::try_from(u.span().end().line).unwrap_or(span_start);
            let in_change = intersects(span_start, span_end, self.changed);
            for (line, candidates) in imported {
                self.uses.push(SymbolUse {
                    path: self.path.clone(),
                    line,
                    in_changed_construct: in_change,
                    candidates,
                });
            }
            return;
        }

        let tracked = matches!(
            it,
            Item::Const(_)
                | Item::Static(_)
                | Item::Struct(_)
                | Item::Enum(_)
                | Item::Type(_)
                | Item::Macro(_)
        );
        if tracked {
            self.push_span(it.span());
        }

        visit::visit_item(self, it);
        if tracked {
            self.enclosing.pop();
        }
    }

    fn visit_item_fn(&mut self, it: &'ast ItemFn) {
        self.push_span(it.span());
        visit::visit_item_fn(self, it);
        self.enclosing.pop();
    }

    fn visit_impl_item_fn(&mut self, it: &'ast ImplItemFn) {
        self.push_span(it.span());
        visit::visit_impl_item_fn(self, it);
        self.enclosing.pop();
    }

    fn visit_trait_item_fn(&mut self, it: &'ast TraitItemFn) {
        self.push_span(it.span());
        visit::visit_trait_item_fn(self, it);
        self.enclosing.pop();
    }

    fn visit_expr(&mut self, it: &'ast Expr) {
        if let Expr::Path(p) = it {
            self.record_path(&p.path, false);
        }

        visit::visit_expr(self, it);
    }

    fn visit_macro(&mut self, mac: &'ast Macro) {
        self.record_path(&mac.path, true);
        self.visit_macro_tokens(mac.tokens.clone());
        visit::visit_macro(self, mac);
    }

    fn visit_type(&mut self, it: &'ast Type) {
        if let Type::Path(p) = it {
            self.record_path(&p.path, false);
        }

        visit::visit_type(self, it);
    }
}

fn extract_rust(path: &RepoPath, source: &str, changed: &[(u32, u32)]) -> AstFileSymbols {
    let Ok(file) = syn::parse_file(source) else {
        return AstFileSymbols {
            parsed: false,
            parse_error: Some("Rust file failed syn::parse_file".into()),
            uses: Vec::new(),
        };
    };
    let mut visitor = RustSymbols {
        path,
        changed,
        aliases: BTreeMap::new(),
        enclosing: Vec::new(),
        uses: Vec::new(),
    };
    for item in &file.items {
        if let Item::Use(u) = item {
            let mut unused = Vec::new();
            flatten_use_tree("", &u.tree, &mut visitor.aliases, &mut unused);
        }
    }
    visitor.visit_file(&file);
    AstFileSymbols {
        parsed: true,
        parse_error: None,
        uses: visitor.uses,
    }
}

struct GoSymbols<'p, 's> {
    path: &'p RepoPath,
    src: &'s str,
    changed: &'p [(u32, u32)],
    imports: BTreeMap<String, String>,
    enclosing: Vec<(u32, u32)>,
    uses: Vec<SymbolUse>,
}

impl GoSymbols<'_, '_> {
    fn in_changed(&self, start: u32, end: u32) -> bool {
        if let Some(&(s, e)) = self.enclosing.last() {
            intersects(s, e, self.changed)
        } else {
            intersects(start, end, self.changed)
        }
    }

    fn walk(&mut self, node: Node<'_>) {
        match node.kind() {
            "import_spec" => {
                let Some(path_node) = node.child_by_field_name("path") else {
                    return;
                };
                let pkg = ts_text(path_node, self.src)
                    .trim_matches(['"', '`'])
                    .to_owned();
                let local = node.child_by_field_name("name").map_or_else(
                    || pkg.rsplit('/').next().unwrap_or(&pkg).to_owned(),
                    |n| ts_text(n, self.src).to_owned(),
                );
                let (start, end) = ts_lines(node);
                self.imports.insert(local, pkg.clone());
                self.uses.push(SymbolUse {
                    path: self.path.clone(),
                    line: start,
                    in_changed_construct: intersects(start, end, self.changed),
                    candidates: vec![pkg],
                });
                return;
            }
            "function_declaration" | "method_declaration" => {
                let span = ts_lines(node);
                self.enclosing.push(span);
                for child in named(node) {
                    self.walk(child);
                }
                self.enclosing.pop();
                return;
            }
            "selector_expression" => {
                if let (Some(op), Some(field)) = (
                    node.child_by_field_name("operand"),
                    node.child_by_field_name("field"),
                ) {
                    let left = ts_text(op, self.src);
                    let right = ts_text(field, self.src);
                    let (start, end) = ts_lines(node);
                    let mut candidates = Vec::new();
                    if let Some(pkg) = self.imports.get(left) {
                        push_unique(&mut candidates, format!("{pkg}.{right}"));
                    }

                    push_unique(&mut candidates, format!("{left}.{right}"));
                    self.uses.push(SymbolUse {
                        path: self.path.clone(),
                        line: start,
                        in_changed_construct: self.in_changed(start, end),
                        candidates,
                    });
                }
            }
            "call_expression" => {
                if let Some(func) = node.child_by_field_name("function")
                    && func.kind() == "identifier"
                {
                    let name = ts_text(func, self.src);
                    let (start, end) = ts_lines(func);
                    self.uses.push(SymbolUse {
                        path: self.path.clone(),
                        line: start,
                        in_changed_construct: self.in_changed(start, end),
                        candidates: vec![name.to_owned()],
                    });
                }
            }
            _ => {}
        }
        for child in named(node) {
            self.walk(child);
        }
    }
}

fn extract_go(path: &RepoPath, source: &str, changed: &[(u32, u32)]) -> AstFileSymbols {
    let Ok(tree) = ts_parse(source, &tree_sitter_go::LANGUAGE.into()) else {
        return AstFileSymbols {
            parsed: false,
            parse_error: Some("Go file failed tree-sitter parse".into()),
            uses: Vec::new(),
        };
    };
    let mut visitor = GoSymbols {
        path,
        src: source,
        changed,
        imports: BTreeMap::new(),
        enclosing: Vec::new(),
        uses: Vec::new(),
    };
    visitor.walk(tree.root_node());
    AstFileSymbols {
        parsed: true,
        parse_error: None,
        uses: visitor.uses,
    }
}
