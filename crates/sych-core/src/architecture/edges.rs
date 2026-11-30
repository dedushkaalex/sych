//! Deterministic `forbid_edge` evaluation over [`Model`] and [`Graph`].

use std::collections::BTreeSet;

use crate::glob_match;

use super::graph::Graph;
use super::model::{FileId, ItemId, ItemKind, Model};
use super::tree::{NodeId, NodeKind, Tree};

/// One resolved reference or wrapper-forwarded use crossing a forbidden `(from, to)` boundary.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct EdgeViolation {
    pub path: String,
    pub line: u32,
    pub from_module: String,
    pub to_module: String,
    pub item: String,
}

fn has_source_ext(pattern: &str) -> bool {
    pattern.rsplit_once('.').is_some_and(|(_, ext)| {
        matches!(
            ext,
            "rs" | "go"
                | "ts"
                | "tsx"
                | "mts"
                | "cts"
                | "js"
                | "jsx"
                | "mjs"
                | "cjs"
                | "py"
                | "pyi"
        )
    })
}

fn matches_module(tree: &Tree, node: NodeId, pattern: &str) -> bool {
    let pat_slash = pattern.replace("::", "/");
    let pat_dot = (!pattern.contains('/')
        && !pattern.contains("::")
        && pattern.contains('.')
        && !has_source_ext(pattern))
    .then(|| pattern.replace('.', "/"));

    for ancestor in tree.ancestors(node) {
        if tree.node(ancestor).kind == NodeKind::Workspace {
            break;
        }

        let display = tree.display(ancestor);
        let slash = display.replace("::", "/");
        if glob_match(&pat_slash, &slash) {
            return true;
        }

        if let Some(dot) = &pat_dot
            && glob_match(dot, &slash)
        {
            return true;
        }

        if let Some((_, rel)) = display.split_once("::") {
            let rel_slash = rel.replace("::", "/");
            if glob_match(&pat_slash, &rel_slash) {
                return true;
            }

            if let Some(dot) = &pat_dot
                && glob_match(dot, &rel_slash)
            {
                return true;
            }
        }
    }
    false
}

fn matches_endpoint(
    tree: &Tree,
    node: NodeId,
    file_path: Option<&str>,
    patterns: &[String],
) -> bool {
    patterns
        .iter()
        .any(|p| file_path.is_some_and(|fp| glob_match(p, fp)) || matches_module(tree, node, p))
}

/// Finds every forbidden edge from `from` to `to` in `model`, both direct references and uses
/// seen through trivial forwarder/accessor wrappers in [`Graph`].
pub fn forbidden_edges(model: &Model, from: &[String], to: &[String]) -> Vec<EdgeViolation> {
    let tree = &model.tree;
    let allow_test_from = from.iter().any(|p| p.to_ascii_lowercase().contains("test"));
    let mut found = BTreeSet::new();

    let mut check_pair =
        |from_file: FileId, line: u32, from_node: NodeId, ref_test: bool, target: ItemId| {
            let source_file = &model.files[from_file.index()];
            if !allow_test_from && (ref_test || source_file.test || tree.is_test(from_node)) {
                return;
            }

            let item = &model.items[target.index()];
            if item.kind == ItemKind::Impl {
                return;
            }

            let to_node = item.owner;
            let target_file = item.file.map(|f| model.files[f.index()].path.as_str());
            if !allow_test_from
                && (tree.is_test(to_node) || item.file.is_some_and(|f| model.files[f.index()].test))
            {
                return;
            }

            if from_node == to_node && item.file == Some(from_file) {
                return;
            }

            // Within the same module node, only distinct file-glob matches count as a boundary.
            if from_node == to_node {
                let file_from = from.iter().any(|p| glob_match(p, &source_file.path));
                let file_to = target_file.is_some_and(|tf| to.iter().any(|p| glob_match(p, tf)));
                if !(file_from && file_to && target_file != Some(source_file.path.as_str())) {
                    return;
                }
            } else if !matches_endpoint(tree, from_node, Some(&source_file.path), from)
                || !matches_endpoint(tree, to_node, target_file, to)
            {
                return;
            }

            found.insert(EdgeViolation {
                path: source_file.path.clone(),
                line,
                from_module: tree.display(from_node),
                to_module: tree.display(to_node),
                item: item.name.clone(),
            });
        };

    for r in &model.references {
        check_pair(r.file, r.line, r.from, r.test, r.item);
    }

    let graph = Graph::new(model);
    for usage in &graph.uses {
        let r = &model.references[usage.reference];
        check_pair(r.file, r.line, r.from, r.test, usage.item);
    }

    found.into_iter().collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::architecture::model::Wrapper;
    use crate::architecture::model::sample::Sample;

    #[test]
    fn catches_direct_and_wrapper_forwarded_edges_across_module_and_path_notations() {
        let mut sample = Sample::new();
        let domain = sample.module("domain::orders");
        let facade = sample.module("facade");
        let infra = sample.module("infra::postgres");

        let query = sample.item(infra, "exec_raw", ItemKind::Function);
        let forward = sample.item(facade, "run_db", ItemKind::Function);
        sample.model.wrappers.insert(
            forward,
            Wrapper::Forwarder {
                target: query,
                fields: Vec::new(),
            },
        );
        sample.refer(forward, query);

        let create = sample.item(domain, "create_order", ItemKind::Function);
        sample.refer(create, forward);

        let rust_style =
            forbidden_edges(&sample.model, &["p::domain".into()], &["p::infra".into()]);
        assert_eq!(rust_style.len(), 1, "{rust_style:?}");
        assert_eq!(rust_style[0].path, "src/domain/orders.rs");
        assert_eq!(rust_style[0].from_module, "p::domain::orders");
        assert_eq!(rust_style[0].to_module, "p::infra::postgres");
        assert_eq!(rust_style[0].item, "exec_raw");

        let dotted_style = forbidden_edges(
            &sample.model,
            &["domain.**".into()],
            &["infra.postgres".into()],
        );
        assert_eq!(dotted_style, rust_style);

        let path_style = forbidden_edges(
            &sample.model,
            &["src/domain/**".into()],
            &["src/infra/**".into()],
        );
        assert_eq!(path_style, rust_style);
    }
}
