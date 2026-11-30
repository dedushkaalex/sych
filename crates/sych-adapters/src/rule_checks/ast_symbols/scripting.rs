//! TypeScript/JavaScript (`oxc`) and Python (`tree-sitter-python`) AST import and symbol
//! extraction on pinned `HEAD` blobs.

use std::collections::BTreeMap;
use std::iter;
use std::path::Path;

use oxc_allocator::Allocator;
use oxc_ast::ast::{
    ArrowFunctionExpression, CallExpression, Class, Expression, Function, ImportDeclaration,
    ImportDeclarationSpecifier, JSXAttributeItem, JSXAttributeName, NewExpression,
    StaticMemberExpression,
};
use oxc_ast_visit::{Visit as OxcVisit, walk as oxc_walk};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType, Span as OxcSpan};
use oxc_syntax::scope::ScopeFlags;
use sych_core::RepoPath;
use sych_core::rule_checks::{AstFileSymbols, SymbolUse};
use tree_sitter::Node;

use super::{intersects, push_unique};
use crate::syntax::tree::{lines as ts_lines, named, parse as ts_parse, text as ts_text};

struct TsSymbols<'p, 's> {
    path: &'p RepoPath,
    src: &'s str,
    changed: &'p [(u32, u32)],
    line_starts: Vec<usize>,
    aliases: BTreeMap<String, String>,
    ns_aliases: BTreeMap<String, String>,
    enclosing: Vec<(u32, u32)>,
    uses: Vec<SymbolUse>,
}

impl TsSymbols<'_, '_> {
    fn line(&self, offset: u32) -> u32 {
        let idx = self
            .line_starts
            .partition_point(|&start| start <= offset as usize);
        u32::try_from(idx).unwrap_or(1).max(1)
    }

    fn span_lines(&self, span: OxcSpan) -> (u32, u32) {
        let start = self.line(span.start);
        let end = self.line(span.end.saturating_sub(1).max(span.start));
        (start, end)
    }

    fn in_changed(&self, start: u32, end: u32) -> bool {
        if let Some(&(s, e)) = self.enclosing.last() {
            intersects(s, e, self.changed)
        } else {
            intersects(start, end, self.changed)
        }
    }

    fn record_expr(&mut self, expr: &Expression<'_>) {
        match expr {
            Expression::Identifier(id) => {
                let name = id.name.as_str();
                let (start, end) = self.span_lines(id.span);
                let mut candidates = Vec::new();
                if let Some(full) = self.aliases.get(name) {
                    push_unique(&mut candidates, full.clone());
                }

                push_unique(&mut candidates, name.to_owned());
                self.uses.push(SymbolUse {
                    path: self.path.clone(),
                    line: start,
                    in_changed_construct: self.in_changed(start, end),
                    candidates,
                });
            }
            Expression::StaticMemberExpression(m) => self.record_member(m),
            _ => {}
        }
    }

    fn record_member(&mut self, m: &StaticMemberExpression<'_>) {
        let obj_span = m.object.span();
        let obj = self.src[obj_span.start as usize..obj_span.end as usize].trim();
        let prop = m.property.name.as_str();
        let (start, end) = self.span_lines(m.span);
        let mut candidates = Vec::new();
        if let Some(mod_name) = self.ns_aliases.get(obj) {
            push_unique(&mut candidates, format!("{mod_name}.{prop}"));
        }

        if let Some(aliased) = self.aliases.get(obj) {
            push_unique(&mut candidates, format!("{aliased}.{prop}"));
            push_unique(&mut candidates, aliased.clone());
        }

        push_unique(&mut candidates, format!("{obj}.{prop}"));
        self.uses.push(SymbolUse {
            path: self.path.clone(),
            line: start,
            in_changed_construct: self.in_changed(start, end),
            candidates,
        });
    }
}

impl<'a> OxcVisit<'a> for TsSymbols<'_, '_> {
    fn visit_import_declaration(&mut self, it: &ImportDeclaration<'a>) {
        let mod_name = it.source.value.as_str();
        let (start, end) = self.span_lines(it.span);
        let in_change = intersects(start, end, self.changed);
        let mut candidates = vec![mod_name.to_owned()];

        if let Some(specs) = &it.specifiers {
            for spec in specs {
                match spec {
                    ImportDeclarationSpecifier::ImportSpecifier(s) => {
                        let imported = s.imported.name().as_str();
                        let local = s.local.name.as_str();
                        let full = format!("{mod_name}.{imported}");
                        self.aliases.insert(local.to_owned(), full.clone());
                        push_unique(&mut candidates, full);
                    }
                    ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => {
                        self.ns_aliases
                            .insert(s.local.name.to_string(), mod_name.to_owned());
                    }
                    ImportDeclarationSpecifier::ImportNamespaceSpecifier(s) => {
                        self.ns_aliases
                            .insert(s.local.name.to_string(), mod_name.to_owned());
                    }
                }
            }
        }

        self.uses.push(SymbolUse {
            path: self.path.clone(),
            line: start,
            in_changed_construct: in_change,
            candidates,
        });
    }

    fn visit_function(&mut self, it: &Function<'a>, flags: ScopeFlags) {
        let span = self.span_lines(it.span);
        self.enclosing.push(span);
        oxc_walk::walk_function(self, it, flags);
        self.enclosing.pop();
    }

    fn visit_arrow_function_expression(&mut self, it: &ArrowFunctionExpression<'a>) {
        let span = self.span_lines(it.span);
        self.enclosing.push(span);
        oxc_walk::walk_arrow_function_expression(self, it);
        self.enclosing.pop();
    }

    fn visit_class(&mut self, it: &Class<'a>) {
        let span = self.span_lines(it.span);
        self.enclosing.push(span);
        oxc_walk::walk_class(self, it);
        self.enclosing.pop();
    }

    fn visit_call_expression(&mut self, it: &CallExpression<'a>) {
        if let Expression::Identifier(id) = &it.callee
            && id.name.as_str() == "require"
            && let Some(Expression::StringLiteral(lit)) =
                it.arguments.first().and_then(|a| a.as_expression())
        {
            let (start, end) = self.span_lines(it.span);
            self.uses.push(SymbolUse {
                path: self.path.clone(),
                line: start,
                in_changed_construct: self.in_changed(start, end),
                candidates: vec![lit.value.to_string(), "require".into()],
            });
        } else {
            self.record_expr(&it.callee);
        }

        oxc_walk::walk_call_expression(self, it);
    }

    fn visit_new_expression(&mut self, it: &NewExpression<'a>) {
        self.record_expr(&it.callee);
        oxc_walk::walk_new_expression(self, it);
    }

    fn visit_static_member_expression(&mut self, it: &StaticMemberExpression<'a>) {
        self.record_member(it);
        oxc_walk::walk_static_member_expression(self, it);
    }

    fn visit_jsx_attribute_item(&mut self, it: &JSXAttributeItem<'a>) {
        if let JSXAttributeItem::Attribute(attr) = it
            && let JSXAttributeName::Identifier(ident) = &attr.name
        {
            let (start, end) = self.span_lines(attr.span);
            self.uses.push(SymbolUse {
                path: self.path.clone(),
                line: start,
                in_changed_construct: self.in_changed(start, end),
                candidates: vec![ident.name.to_string()],
            });
        }

        oxc_walk::walk_jsx_attribute_item(self, it);
    }
}

pub(super) fn extract_ts(path: &RepoPath, source: &str, changed: &[(u32, u32)]) -> AstFileSymbols {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(Path::new(path.as_str())).unwrap_or_default();
    let parsed = Parser::new(&allocator, source, source_type).parse();
    if parsed.panicked || !parsed.diagnostics.is_empty() {
        let msg = parsed
            .diagnostics
            .first()
            .map_or_else(|| "oxc parse panicked".into(), ToString::to_string);
        return AstFileSymbols {
            parsed: false,
            parse_error: Some(msg),
            uses: Vec::new(),
        };
    }

    let line_starts: Vec<usize> = iter::once(0)
        .chain(source.match_indices('\n').map(|(i, _)| i + 1))
        .collect();
    let mut visitor = TsSymbols {
        path,
        src: source,
        changed,
        line_starts,
        aliases: BTreeMap::new(),
        ns_aliases: BTreeMap::new(),
        enclosing: Vec::new(),
        uses: Vec::new(),
    };
    visitor.visit_program(&parsed.program);
    AstFileSymbols {
        parsed: true,
        parse_error: None,
        uses: visitor.uses,
    }
}

struct PySymbols<'p, 's> {
    path: &'p RepoPath,
    src: &'s str,
    changed: &'p [(u32, u32)],
    aliases: BTreeMap<String, String>,
    ns_aliases: BTreeMap<String, String>,
    enclosing: Vec<(u32, u32)>,
    uses: Vec<SymbolUse>,
}

impl PySymbols<'_, '_> {
    fn in_changed(&self, start: u32, end: u32) -> bool {
        if let Some(&(s, e)) = self.enclosing.last() {
            intersects(s, e, self.changed)
        } else {
            intersects(start, end, self.changed)
        }
    }

    fn resolve_callee(&self, raw: &str) -> Vec<String> {
        let mut out = Vec::new();
        if let Some((head, tail)) = raw.split_once('.') {
            if let Some(ns) = self.ns_aliases.get(head) {
                push_unique(&mut out, format!("{ns}.{tail}"));
            }

            if let Some(sym) = self.aliases.get(head) {
                push_unique(&mut out, format!("{sym}.{tail}"));
                push_unique(&mut out, sym.clone());
            }
        } else if let Some(sym) = self.aliases.get(raw) {
            push_unique(&mut out, sym.clone());
        } else if let Some(ns) = self.ns_aliases.get(raw) {
            push_unique(&mut out, ns.clone());
        }

        push_unique(&mut out, raw.to_owned());
        out
    }

    fn record_import(&mut self, node: Node<'_>) {
        let (start, end) = ts_lines(node);
        let in_change = intersects(start, end, self.changed);
        let mut candidates = Vec::new();
        let mut cursor = node.walk();
        for name_node in node.children_by_field_name("name", &mut cursor) {
            if name_node.kind() == "aliased_import" {
                if let (Some(orig), Some(alias)) = (
                    name_node.child_by_field_name("name"),
                    name_node.child_by_field_name("alias"),
                ) {
                    let dotted = ts_text(orig, self.src).to_owned();
                    self.ns_aliases
                        .insert(ts_text(alias, self.src).to_owned(), dotted.clone());
                    push_unique(&mut candidates, dotted);
                }
            } else {
                let dotted = ts_text(name_node, self.src).to_owned();
                let top = dotted.split('.').next().unwrap_or(&dotted).to_owned();
                self.ns_aliases.insert(top.clone(), top);
                push_unique(&mut candidates, dotted);
            }
        }
        if !candidates.is_empty() {
            self.uses.push(SymbolUse {
                path: self.path.clone(),
                line: start,
                in_changed_construct: in_change,
                candidates,
            });
        }
    }

    fn record_import_from(&mut self, node: Node<'_>) {
        let (start, end) = ts_lines(node);
        let in_change = intersects(start, end, self.changed);
        let mod_name = node
            .child_by_field_name("module_name")
            .map(|m| ts_text(m, self.src).to_owned())
            .unwrap_or_default();
        let mut candidates = Vec::new();
        if !mod_name.is_empty() {
            push_unique(&mut candidates, mod_name.clone());
        }

        if named(node).iter().any(|n| n.kind() == "wildcard_import") && !mod_name.is_empty() {
            push_unique(&mut candidates, format!("{mod_name}.*"));
        }

        let mut cursor = node.walk();
        for name_node in node.children_by_field_name("name", &mut cursor) {
            let (imported, local) = if name_node.kind() == "aliased_import" {
                let orig = name_node
                    .child_by_field_name("name")
                    .map_or("", |n| ts_text(n, self.src));
                let alias = name_node
                    .child_by_field_name("alias")
                    .map_or(orig, |n| ts_text(n, self.src));
                (orig, alias)
            } else {
                let orig = ts_text(name_node, self.src);
                (orig, orig)
            };
            let full = if mod_name.is_empty() {
                imported.to_owned()
            } else {
                format!("{mod_name}.{imported}")
            };
            self.aliases.insert(local.to_owned(), full.clone());
            push_unique(&mut candidates, full);
        }
        if !candidates.is_empty() {
            self.uses.push(SymbolUse {
                path: self.path.clone(),
                line: start,
                in_changed_construct: in_change,
                candidates,
            });
        }
    }

    fn walk(&mut self, node: Node<'_>) {
        match node.kind() {
            "import_statement" => {
                self.record_import(node);
                return;
            }
            "import_from_statement" => {
                self.record_import_from(node);
                return;
            }
            "function_definition" | "class_definition" => {
                let span = ts_lines(node);
                self.enclosing.push(span);
                for child in named(node) {
                    self.walk(child);
                }
                self.enclosing.pop();
                return;
            }
            "call" => {
                if let Some(func) = node.child_by_field_name("function") {
                    let raw = ts_text(func, self.src).trim();
                    if !raw.contains('(') {
                        let (start, end) = ts_lines(func);
                        self.uses.push(SymbolUse {
                            path: self.path.clone(),
                            line: start,
                            in_changed_construct: self.in_changed(start, end),
                            candidates: self.resolve_callee(raw),
                        });
                    }
                }
            }
            "attribute" => {
                let raw = ts_text(node, self.src).trim();
                if !raw.contains('(') && !raw.contains('\n') {
                    let (start, end) = ts_lines(node);
                    self.uses.push(SymbolUse {
                        path: self.path.clone(),
                        line: start,
                        in_changed_construct: self.in_changed(start, end),
                        candidates: self.resolve_callee(raw),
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

pub(super) fn extract_python(
    path: &RepoPath,
    source: &str,
    changed: &[(u32, u32)],
) -> AstFileSymbols {
    let Ok(tree) = ts_parse(source, &tree_sitter_python::LANGUAGE.into()) else {
        return AstFileSymbols {
            parsed: false,
            parse_error: Some("Python file failed tree-sitter parse".into()),
            uses: Vec::new(),
        };
    };
    let mut visitor = PySymbols {
        path,
        src: source,
        changed,
        aliases: BTreeMap::new(),
        ns_aliases: BTreeMap::new(),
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
