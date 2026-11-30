//! SCIP symbol normalization, occurrence collection, and re-export link tracking across
//! Rust, Go, TypeScript/JavaScript, and Python.

use std::collections::HashMap;

use sych_core::Language;
use sych_core::architecture::{FileId, ItemId, Model, NodeId, NodeKind};

use super::modules::strip_ts_ext;
use super::{ScipOccurrence, Symbol, Unit};

fn push_unique(out: &mut Vec<String>, candidate: String) {
    if !candidate.is_empty() && !out.contains(&candidate) {
        out.push(candidate);
    }
}

fn push_rust_pkg_forms(
    out: &mut Vec<String>,
    pkg: &str,
    pkg_ident: &str,
    same_crate: bool,
    suffix: &str,
) {
    if suffix.is_empty() {
        if !pkg.is_empty() {
            push_unique(out, pkg.to_owned());
            if pkg_ident != pkg {
                push_unique(out, pkg_ident.to_owned());
            }
        }

        if same_crate {
            push_unique(out, "crate".to_owned());
        }

        return;
    }

    if !pkg.is_empty() {
        push_unique(out, format!("{pkg}::{suffix}"));
        if pkg_ident != pkg {
            push_unique(out, format!("{pkg_ident}::{suffix}"));
        }

        if pkg == "core" || pkg == "alloc" {
            push_unique(out, format!("std::{suffix}"));
        }
    }

    if same_crate {
        push_unique(out, format!("crate::{suffix}"));
    }

    push_unique(out, suffix.to_owned());
}

fn rust_symbol_candidates(
    ns: &[&str],
    item: &str,
    pkg: &str,
    same_crate: bool,
    out: &mut Vec<String>,
) {
    let mods: &[&str] = match ns {
        ["lib" | "crate", rest @ ..] | ["bin" | "test" | "bench" | "example", _, rest @ ..] => rest,
        other => other,
    };
    let pkg_ident = pkg.replace('-', "_");
    let mod_path = mods.join("::");
    if item.is_empty() {
        push_rust_pkg_forms(out, pkg, &pkg_ident, same_crate, &mod_path);
        return;
    }

    let with_mod = if mod_path.is_empty() {
        item.to_owned()
    } else {
        format!("{mod_path}::{item}")
    };
    push_rust_pkg_forms(out, pkg, &pkg_ident, same_crate, &with_mod);
    if let Some(bare_macro) = item.strip_suffix('!') {
        let with_mod_bare = with_mod.trim_end_matches('!');
        push_rust_pkg_forms(out, pkg, &pkg_ident, same_crate, with_mod_bare);
        if !mod_path.is_empty() {
            push_rust_pkg_forms(out, pkg, &pkg_ident, same_crate, item);
            push_rust_pkg_forms(out, pkg, &pkg_ident, same_crate, bare_macro);
        }
    }

    if let Some((enclosing_ty, _)) = item.split_once("::")
        && !enclosing_ty.starts_with('<')
    {
        let ty_with_mod = if mod_path.is_empty() {
            enclosing_ty.to_owned()
        } else {
            format!("{mod_path}::{enclosing_ty}")
        };
        push_rust_pkg_forms(out, pkg, &pkg_ident, same_crate, &ty_with_mod);
    }
}

fn ts_symbol_candidates(ns: &[&str], item: &str, pkg: &str, out: &mut Vec<String>) {
    let mut mods: Vec<&str> = ns.iter().map(|n| strip_ts_ext(n)).collect();
    if mods.last().copied() == Some("index") {
        mods.pop();
    }

    let ns_slash = mods.join("/");
    let bare_ns = ns_slash.strip_prefix("node:").unwrap_or(&ns_slash);
    let is_node = pkg == "@types/node" || ns_slash.starts_with("node:");
    let item_dot = item.replace("::", ".");
    if item_dot.is_empty() {
        push_unique(out, bare_ns.to_owned());
        if is_node && !bare_ns.is_empty() {
            push_unique(out, format!("node:{bare_ns}"));
        }

        return;
    }

    if bare_ns.is_empty()
        || bare_ns == "lib.es5"
        || bare_ns.starts_with("lib.")
        || item_dot.contains('.')
    {
        push_unique(out, item_dot.clone());
    }

    if !bare_ns.is_empty() {
        push_unique(out, format!("{bare_ns}.{item_dot}"));
        if is_node {
            push_unique(out, format!("node:{bare_ns}.{item_dot}"));
        }

        if let Some(short) = bare_ns.rsplit('/').next()
            && short != bare_ns
        {
            push_unique(out, format!("{short}.{item_dot}"));
        }
    }

    if !pkg.is_empty() && !pkg.starts_with("@types/") && pkg != "." {
        push_unique(out, format!("{pkg}.{item_dot}"));
    }
}

fn symbol_candidates(language: Language, symbol: &Symbol<'_>, same_crate: bool) -> Vec<String> {
    let mut out = Vec::new();
    let ns = symbol.namespaces();
    let item = symbol.item_name();
    let pkg = symbol.package.as_ref();

    match language {
        Language::Rust => rust_symbol_candidates(&ns, &item, pkg, same_crate, &mut out),
        Language::Go => {
            let pkg_path = ns.join("/");
            let item_dot = item.replace("::", ".");
            if item_dot.is_empty() {
                push_unique(&mut out, pkg_path);
            } else if pkg_path.is_empty() {
                push_unique(&mut out, item_dot);
            } else {
                push_unique(&mut out, format!("{pkg_path}.{item_dot}"));
                if let Some(short) = pkg_path.rsplit('/').next() {
                    push_unique(&mut out, format!("{short}.{item_dot}"));
                }

                if let Some((recv, _)) = item_dot.split_once('.') {
                    push_unique(&mut out, format!("{pkg_path}.{recv}"));
                }
            }
        }
        Language::Typescript => ts_symbol_candidates(&ns, &item, pkg, &mut out),
        Language::Python => {
            let ns_dot = ns.join(".");
            let item_dot = item.replace("::", ".");
            if item_dot.is_empty() {
                push_unique(&mut out, ns_dot);
            } else {
                if ns_dot.is_empty() || ns_dot == "builtins" || item_dot.contains('.') {
                    push_unique(&mut out, item_dot.clone());
                }

                if !ns_dot.is_empty() {
                    push_unique(&mut out, format!("{ns_dot}.{item_dot}"));
                    if let Some(stripped) = ns_dot
                        .strip_prefix(pkg)
                        .and_then(|rest| rest.strip_prefix('.'))
                    {
                        push_unique(&mut out, format!("{stripped}.{item_dot}"));
                    }
                }

                if let Some((cls, _)) = item_dot.split_once('.')
                    && !ns_dot.is_empty()
                {
                    push_unique(&mut out, format!("{ns_dot}.{cls}"));
                }
            }
        }
    }
    out
}

/// Normalized symbol spellings for a SCIP symbol string, covering both project and external
/// (stdlib/dependency) symbols across Rust, Go, TypeScript/JavaScript and Python.
pub fn scip_symbol_candidates(language: Language, raw_symbol: &str) -> Vec<String> {
    let Ok(Some(symbol)) = Symbol::parse(raw_symbol) else {
        return Vec::new();
    };
    symbol_candidates(language, &symbol, false)
}

fn collect_symbol_occurrences(
    language: Language,
    model: &Model,
    unit: &Unit<'_>,
    out: &mut Vec<ScipOccurrence>,
) {
    let file = &model.files[unit.file.index()];
    let caller_pkg = model
        .tree
        .package_of(file.module)
        .filter(|&p| model.tree.node(p).kind == NodeKind::Package)
        .map(|p| model.tree.node(p).name.as_str());
    for (occurrence, pos) in unit.document.occurrences.iter().zip(&unit.positions) {
        if occurrence.definition {
            continue;
        }

        let Ok(Some(symbol)) = Symbol::parse(occurrence.symbol) else {
            continue;
        };
        let same_crate = language == Language::Rust
            && caller_pkg.is_some_and(|cp| !cp.is_empty() && cp == symbol.package.as_ref());
        let candidates = symbol_candidates(language, &symbol, same_crate);
        if candidates.is_empty() {
            continue;
        }

        let in_import = unit.facts.imports.iter().any(|span| span.holds(*pos));
        let enclosing_lines = unit
            .facts
            .definitions
            .iter()
            .filter(|d| d.extent.holds(*pos))
            .min_by_key(|d| d.extent.end.line.saturating_sub(d.extent.start.line))
            .map(|d| (d.extent.start.line + 1, d.extent.end.line + 1));

        out.push(ScipOccurrence {
            path: file.path.clone(),
            line: pos.line + 1,
            enclosing_lines,
            in_import,
            candidates,
        });
    }
}

pub(super) fn populate_occurrences_and_reexports(
    language: Language,
    symbols: &HashMap<&str, ItemId>,
    units: &[Unit<'_>],
    model: &mut Model,
) -> Vec<ScipOccurrence> {
    let mut symbol_occurrences = Vec::new();
    for unit in units {
        collect_symbol_occurrences(language, model, unit, &mut symbol_occurrences);
    }

    let mut reexport_targets = HashMap::new();
    let mut module_reexports = Vec::new();
    let mut file_imported_modules: HashMap<FileId, Vec<NodeId>> = HashMap::new();

    for unit in units {
        let file_id = unit.file;
        let file_mod = model.files[file_id.index()].module;
        for (occurrence, pos) in unit.document.occurrences.iter().zip(&unit.positions) {
            if occurrence.definition {
                continue;
            }

            let Some(&target_id) = symbols.get(occurrence.symbol) else {
                continue;
            };
            let target_item = &model.items[target_id.index()];
            let mod_node = target_item.module.unwrap_or(target_item.owner);
            let imported = file_imported_modules.entry(file_id).or_default();
            if !imported.contains(&mod_node) {
                imported.push(mod_node);
            }

            let Some(import_span) = unit.facts.imports.iter().find(|span| span.holds(*pos)) else {
                continue;
            };
            let triple = (file_id, file_mod, target_id);
            if !module_reexports.contains(&triple) {
                module_reexports.push(triple);
            }

            for (def_occ, def_pos) in unit.document.occurrences.iter().zip(&unit.positions) {
                if !def_occ.definition || !import_span.holds(*def_pos) {
                    continue;
                }

                if let Some(&alias_id) = symbols.get(def_occ.symbol)
                    && alias_id != target_id
                    && model.items[alias_id.index()].name == target_item.name
                {
                    reexport_targets.insert(alias_id, target_id);
                }
            }
        }
    }

    model.reexport_targets = reexport_targets;
    model.module_reexports = module_reexports;
    model.file_imported_modules = file_imported_modules;
    symbol_occurrences
}
