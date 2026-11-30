//! Deterministic `forbid_edge` and `forbid_symbol` evaluation over SCIP, semantic and AST facts.

use crate::architecture::forbidden_edges;
use crate::{
    BackendStatus, Language, RepoPath, RunFacts, SnapshotReader, SourceSide, SyntaxKind,
    glob_match, source_language,
};

use super::{EvalOutcome, RuleCheckFacts, ScipProject, Scope, head_ref};

const UNSUPPORTED_EXTENSIONS: &[&str] = &[
    "java", "kt", "kts", "scala", "sc", "clj", "cljs", "cljc", "rb", "php", "cs", "swift", "c",
    "h", "cc", "cpp", "cxx", "hpp", "hh", "hxx", "ex", "exs", "gleam", "zig", "r", "R",
];

fn unsupported_code(path: &str) -> bool {
    path.rsplit_once('.')
        .is_some_and(|(_, ext)| UNSUPPORTED_EXTENSIONS.contains(&ext))
}

fn project_covers(project: &str, path: &str) -> bool {
    project.is_empty()
        || path == project
        || path
            .strip_prefix(project)
            .is_some_and(|rest| rest.starts_with('/'))
}

/// Picks the most specific `ScipProject` (longest `project` prefix) of `language` covering `path`.
fn covering_project<'a>(
    projects: &'a [ScipProject],
    language: Language,
    path: &str,
) -> Option<&'a ScipProject> {
    projects
        .iter()
        .filter(|p| p.language == language && project_covers(&p.project, path))
        .max_by_key(|p| p.project.len())
}

fn scip_completeness_gap(project: &ScipProject, path: &str) -> Option<(&'static str, String)> {
    if project.status != BackendStatus::Ready || project.model.is_none() {
        let detail = project
            .limitations
            .last()
            .cloned()
            .unwrap_or_else(|| format!("indexer status {:?}", project.status));
        return Some(("SCIP_INDEX_UNAVAILABLE", format!("{path}: {detail}")));
    }

    if !project.indexed_paths.contains(path) {
        return Some((
            "SCIP_INDEX_PARTIAL",
            format!("{path} is missing from the SCIP index"),
        ));
    }

    let mut reasons = Vec::new();
    if !project.unparsed.is_empty() {
        reasons.push(format!(
            "{} indexed files did not parse ({})",
            project.unparsed.len(),
            project
                .unparsed
                .iter()
                .take(3)
                .cloned()
                .collect::<Vec<_>>()
                .join(", ")
        ));
    }

    if project.unresolved > 0 {
        reasons.push(format!(
            "{} member references in the project are unresolved by SCIP",
            project.unresolved
        ));
    }

    if !project.unknowns.is_empty() {
        reasons.push(project.unknowns.join(", "));
    }

    (!reasons.is_empty()).then(|| {
        (
            "SCIP_INDEX_PARTIAL",
            format!("{path}: {}", reasons.join("; ")),
        )
    })
}

fn collect_scope_edge_violations(
    from: &[String],
    to: &[String],
    scope: &Scope<'_>,
    check_facts: &RuleCheckFacts,
    reader: &dyn SnapshotReader,
) -> Vec<(crate::CodeRef, String)> {
    let mut violations = Vec::new();
    for project in &check_facts.scip_projects {
        let Some(model) = &project.model else {
            continue;
        };
        if project.status != BackendStatus::Ready {
            continue;
        }

        for edge in forbidden_edges(model, from, to) {
            let Ok(edge_path) = edge.path.parse::<RepoPath>() else {
                continue;
            };
            let scope_involved = edge
                .involved_paths
                .iter()
                .filter_map(|p| p.parse::<RepoPath>().ok())
                .find(|p| scope.unit_paths.contains(p));
            if !scope.unit_paths.contains(&edge_path) && scope_involved.is_none() {
                continue;
            }

            let anchor = head_ref(reader, &edge_path, edge.line, edge.line).or_else(|| {
                scope_involved
                    .as_ref()
                    .and_then(|p| head_ref(reader, p, 1, 1))
            });
            if let Some(code_ref) = anchor {
                violations.push((
                    code_ref,
                    format!(
                        "`{}` references `{}` (`{}`) at {}:{}",
                        edge.from_module, edge.to_module, edge.item, edge.path, edge.line
                    ),
                ));
            }
        }
    }
    violations
}

pub(super) fn eval_forbid_edge(
    from: &[String],
    to: &[String],
    scope: &Scope<'_>,
    check_facts: &RuleCheckFacts,
    reader: &dyn SnapshotReader,
) -> EvalOutcome {
    let violations = collect_scope_edge_violations(from, to, scope, check_facts, reader);
    let mut partial_notes = Vec::new();

    let mut source_files = 0usize;
    let mut inspected = Vec::new();
    let mut unavailable = false;

    for file in &scope.head_files {
        let Some(side) = file.side(SourceSide::Head) else {
            continue;
        };
        let path_str = side.path.as_str();
        if let Some((language, _)) = source_language(path_str) {
            source_files += 1;
            if let Some(r) = head_ref(reader, &side.path, 1, 1) {
                inspected.push(r);
            }

            match covering_project(&check_facts.scip_projects, language, path_str) {
                None => {
                    unavailable = true;
                    partial_notes.push(format!("{path_str}: no SCIP index for {language:?}"));
                }
                Some(project) => {
                    if let Some((code, note)) = scip_completeness_gap(project, path_str) {
                        if code == "SCIP_INDEX_UNAVAILABLE" {
                            unavailable = true;
                        }

                        if !partial_notes.contains(&note) {
                            partial_notes.push(note);
                        }
                    }
                }
            }
        } else if unsupported_code(path_str) {
            unavailable = true;
            partial_notes.push(format!(
                "{path_str}: language has no SCIP dependency indexer"
            ));
        }
    }

    if !violations.is_empty() {
        return EvalOutcome::Violated {
            violations,
            limitations: partial_notes,
        };
    }

    if let Some((code, next, limits)) = scope.scope_gap() {
        return EvalOutcome::Unknown {
            reason_code: code,
            next_evidence_needed: next,
            limitations: limits,
        };
    }

    if !partial_notes.is_empty() {
        let code = if unavailable {
            "SCIP_INDEX_UNAVAILABLE"
        } else {
            "SCIP_INDEX_PARTIAL"
        };
        return EvalOutcome::Unknown {
            reason_code: code.into(),
            next_evidence_needed:
                "complete SCIP index without unresolved symbols or unexpanded code for every touched project".into(),
            limitations: partial_notes,
        };
    }

    if source_files == 0 {
        return EvalOutcome::NotApplicable {
            basis: "no source files on HEAD in the matched scope".into(),
        };
    }

    EvalOutcome::Supported {
        inspected_refs: inspected,
    }
}

fn path_matches_language(path: &str, selector: &str) -> bool {
    let Some(ext) = path.rsplit_once('.').map(|(_, ext)| ext) else {
        return false;
    };
    match selector {
        "rust" => ext == "rs",
        "go" => ext == "go",
        "typescript" => matches!(ext, "ts" | "tsx" | "mts" | "cts"),
        "javascript" => matches!(ext, "js" | "jsx" | "mjs" | "cjs"),
        "python" => matches!(ext, "py" | "pyi"),
        _ => false,
    }
}

fn normalize_symbol(raw: &str) -> String {
    raw.trim().replace("::", "/").replace('.', "/")
}

/// Exact or glob symbol match over canonical `/`-separated segments (e.g. `std::env::var`,
/// `os/exec.*`, `node:child_process.execSync`, `subprocess.**`).
pub fn symbol_matches(candidate: &str, patterns: &[String]) -> bool {
    let cand = normalize_symbol(candidate);
    let cand_bare = cand.strip_prefix("node:");
    patterns.iter().any(|p| {
        let pat = normalize_symbol(p);
        if glob_match(&pat, &cand) {
            return true;
        }

        if let Some((pkg, rest)) = p.trim().split_once("::") {
            let ident = pkg.replace('-', "_");
            if ident != pkg && glob_match(&normalize_symbol(&format!("{ident}::{rest}")), &cand) {
                return true;
            }
        }

        if let Some(bare) = cand_bare
            && glob_match(&pat, bare)
        {
            return true;
        }

        if let Some(pat_bare) = pat.strip_prefix("node:")
            && glob_match(pat_bare, &cand)
        {
            return true;
        }

        false
    })
}

fn intersects(start: u32, end: u32, ranges: &[(u32, u32)]) -> bool {
    ranges.iter().any(|&(s, e)| s <= end && start <= e)
}

fn unseen_syntax_gaps(path: &RepoPath, facts: &RunFacts) -> Vec<String> {
    let mut out = Vec::new();
    for doc in facts.syntax.iter().filter(|d| d.side == SourceSide::Head) {
        for lim in &doc.limitations {
            if lim
                .strip_prefix(path.as_str())
                .is_some_and(|rest| rest.starts_with(':'))
                && !out.contains(lim)
            {
                out.push(lim.clone());
            }
        }

        for fact in doc
            .facts
            .iter()
            .filter(|f| f.in_change && &f.code_ref.path == path)
        {
            let gap = match fact.kind {
                SyntaxKind::InactiveCfg => Some(format!(
                    "CFG_INACTIVE: {}:{} ({})",
                    path, fact.code_ref.start_line, fact.detail
                )),
                SyntaxKind::UnexpandedMacro => Some(format!(
                    "MACRO_UNEXPANDED: {}:{} ({})",
                    path, fact.code_ref.start_line, fact.detail
                )),
                SyntaxKind::DynamicDispatch
                | SyntaxKind::MonkeyPatch
                | SyntaxKind::RuntimeRegistration => Some(format!(
                    "DYNAMIC_UNRESOLVED: {}:{} ({})",
                    path, fact.code_ref.start_line, fact.detail
                )),
                _ => None,
            };
            if let Some(g) = gap
                && !out.contains(&g)
            {
                out.push(g);
            }
        }
    }
    out
}

fn check_semantic_symbols(
    path: &RepoPath,
    language: Language,
    changed_ranges: &[(u32, u32)],
    symbols: &[String],
    facts: &RunFacts,
    violations: &mut Vec<(crate::CodeRef, String)>,
) {
    for sem in facts
        .semantic
        .iter()
        .filter(|s| s.side == SourceSide::Head && s.language == language)
    {
        for sym in &sem.symbols {
            if &sym.definition.path == path
                && intersects(
                    sym.definition.start_line,
                    sym.definition.end_line,
                    changed_ranges,
                )
            {
                for ext in &sym.callees.external {
                    if symbol_matches(ext, symbols) {
                        violations.push((
                            sym.definition.clone(),
                            format!(
                                "forbidden symbol `{ext}` called in `{}` at {}:{}",
                                sym.name, path, sym.definition.start_line
                            ),
                        ));
                    }
                }
            }

            let mut sym_forms = vec![sym.name.clone()];
            if !sym.container.is_empty() {
                sym_forms.push(format!("{}::{}", sym.container.join("::"), sym.name));
                sym_forms.push(format!("{}.{}", sym.container.join("."), sym.name));
            }

            if sym_forms.iter().any(|f| symbol_matches(f, symbols)) {
                for r in sym.callers.refs.iter().chain(&sym.references.refs) {
                    if &r.path == path && intersects(r.start_line, r.end_line, changed_ranges) {
                        violations.push((
                            r.clone(),
                            format!(
                                "forbidden symbol `{}` referenced at {}:{}",
                                sym.name, r.path, r.start_line
                            ),
                        ));
                    }
                }
            }
        }
    }
}

fn check_file_scip_and_ast(
    path: &RepoPath,
    language: Language,
    symbols: &[String],
    check_facts: &RuleCheckFacts,
    reader: &dyn SnapshotReader,
    violations: &mut Vec<(crate::CodeRef, String)>,
    gap_notes: &mut Vec<String>,
) -> bool {
    let mut unavailable = false;
    let path_str = path.as_str();
    if let Some(project) = covering_project(&check_facts.scip_projects, language, path_str) {
        for u in project
            .symbol_uses
            .iter()
            .filter(|u| &u.path == path && u.in_changed_construct)
        {
            if let Some(hit) = u.candidates.iter().find(|c| symbol_matches(c, symbols))
                && let Some(code_ref) = head_ref(reader, path, u.line, u.line)
            {
                violations.push((
                    code_ref,
                    format!("forbidden symbol `{hit}` referenced at {path}:{}", u.line),
                ));
            }
        }

        if let Some((code, note)) = scip_completeness_gap(project, path_str) {
            if code == "SCIP_INDEX_UNAVAILABLE" {
                unavailable = true;
            }

            if !gap_notes.contains(&note) {
                gap_notes.push(note);
            }
        }
    } else {
        unavailable = true;
        gap_notes.push(format!("{path_str}: no SCIP index for {language:?}"));
    }

    if let Some(ast) = check_facts.ast_symbols.get(path) {
        if !ast.parsed {
            let err = ast.parse_error.as_deref().unwrap_or("file did not parse");
            gap_notes.push(format!("{path_str}: {err}"));
        }

        for u in ast.uses.iter().filter(|u| u.in_changed_construct) {
            if let Some(hit) = u.candidates.iter().find(|c| symbol_matches(c, symbols))
                && let Some(code_ref) = head_ref(reader, path, u.line, u.line)
            {
                violations.push((
                    code_ref,
                    format!("forbidden symbol `{hit}` referenced at {path}:{}", u.line),
                ));
            }
        }
    }

    unavailable
}

pub(super) fn eval_forbid_symbol(
    languages: &[String],
    symbols: &[String],
    scope: &Scope<'_>,
    facts: &RunFacts,
    check_facts: &RuleCheckFacts,
    reader: &dyn SnapshotReader,
) -> EvalOutcome {
    let mut violations = Vec::new();
    let mut gap_notes = Vec::new();
    let mut unavailable = false;
    let mut matched_files = 0usize;
    let mut inspected = Vec::new();

    for file in &scope.head_files {
        let Some(side) = file.side(SourceSide::Head) else {
            continue;
        };
        let path_str = side.path.as_str();
        if !languages.iter().any(|l| path_matches_language(path_str, l)) {
            continue;
        }

        matched_files += 1;
        if let Some(r) = head_ref(reader, &side.path, 1, 1) {
            inspected.push(r);
        }

        let Some((language, _)) = source_language(path_str) else {
            continue;
        };
        let changed_ranges = file.changed_lines(SourceSide::Head);
        unavailable |= check_file_scip_and_ast(
            &side.path,
            language,
            symbols,
            check_facts,
            reader,
            &mut violations,
            &mut gap_notes,
        );
        check_semantic_symbols(
            &side.path,
            language,
            &changed_ranges,
            symbols,
            facts,
            &mut violations,
        );
        for unseen in unseen_syntax_gaps(&side.path, facts) {
            if !gap_notes.contains(&unseen) {
                gap_notes.push(unseen);
            }
        }
    }

    if !violations.is_empty() {
        return EvalOutcome::Violated {
            violations,
            limitations: gap_notes,
        };
    }

    if let Some((code, next, limits)) = scope.scope_gap() {
        return EvalOutcome::Unknown {
            reason_code: code,
            next_evidence_needed: next,
            limitations: limits,
        };
    }

    if matched_files == 0 {
        return EvalOutcome::NotApplicable {
            basis: format!("no changed files on HEAD match languages {languages:?}"),
        };
    }

    if !gap_notes.is_empty() {
        let code = if unavailable {
            "SCIP_INDEX_UNAVAILABLE"
        } else {
            "SCIP_INDEX_PARTIAL"
        };
        return EvalOutcome::Unknown {
            reason_code: code.into(),
            next_evidence_needed:
                "complete SCIP semantic index without unresolved references or unexpanded code"
                    .into(),
            limitations: gap_notes,
        };
    }

    EvalOutcome::Supported {
        inspected_refs: inspected,
    }
}
