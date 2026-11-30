//! Deterministic `effect` checks over [`EffectLedger`] and [`SyntaxFacts`].

use std::slice;

use crate::broker::UNRESOLVED_IMPORT;
use crate::config::{EffectCheck, EffectKind};
use crate::effects::{BindingStatus, LEDGER_GAPS, LedgerEntry, RegistryBinding, Resolution};
use crate::{
    CodeRef, Language, RepoPath, RunFacts, SnapshotReader, SourceSide, SyntaxFact, SyntaxKind,
    glob_match, source_language,
};

use super::companion_checks::eval_require_companion;
use super::{EvalOutcome, Scope, head_ref};

#[derive(Clone, Copy)]
pub(super) enum EffectMode {
    RequireTransaction,
    ForbidDetached,
    RequireCompanion { ts_unextracted_shape: bool },
}

const UNSUPPORTED_EXTENSIONS: &[&str] = &[
    "java", "kt", "kts", "scala", "sc", "clj", "cljs", "cljc", "rb", "php", "cs", "swift", "c",
    "h", "cc", "cpp", "cxx", "hpp", "hh", "hxx", "ex", "exs", "gleam", "zig", "r", "R",
];

const fn effect_kind_str(kind: EffectKind) -> &'static str {
    match kind {
        EffectKind::DbWrite => "db_write",
        EffectKind::Event => "event",
        EffectKind::Network => "network",
        EffectKind::Cache => "cache",
        EffectKind::Filesystem => "filesystem",
        EffectKind::Subscription => "subscription",
        EffectKind::Ui => "ui",
        EffectKind::Other => "other",
    }
}

pub(super) fn matches_patterns(
    kind: EffectKind,
    target: &str,
    registry_id: Option<&str>,
    patterns: &[String],
) -> bool {
    let kind_str = effect_kind_str(kind);
    let kind_target = format!("{kind_str}:{target}");
    patterns.iter().any(|p| {
        registry_id.is_some_and(|id| glob_match(p, id))
            || glob_match(p, target)
            || glob_match(p, &kind_target)
            || p == kind_str
    })
}

fn matches_selector(
    kind: EffectKind,
    target: &str,
    registry_id: Option<&str>,
    effects: &[String],
    kinds: &[EffectKind],
) -> bool {
    kinds.contains(&kind) || matches_patterns(kind, target, registry_id, effects)
}

pub(super) fn entry_in_scope(entry: &LedgerEntry, scope: &Scope<'_>) -> bool {
    scope.unit_paths.contains(&entry.path)
        || entry
            .head
            .iter()
            .any(|o| scope.unit_paths.contains(&o.code_ref.path))
}

pub(super) fn ts_companion_unextracted(patterns: &[String], registry: &[RegistryBinding]) -> bool {
    const UNEXTRACTED_KINDS: [EffectKind; 4] = [
        EffectKind::DbWrite,
        EffectKind::Filesystem,
        EffectKind::Event,
        EffectKind::Other,
    ];
    patterns.iter().any(|p| {
        let one = slice::from_ref(p);
        if UNEXTRACTED_KINDS
            .into_iter()
            .any(|k| matches_patterns(k, "__probe__", None, one))
        {
            return true;
        }

        let prefixed = ["db_write:", "filesystem:", "event:", "other:"]
            .iter()
            .any(|pfx| p.starts_with(pfx));
        prefixed
            && !registry
                .iter()
                .any(|b| matches_patterns(b.kind, &b.symbol, Some(b.registry_id.as_str()), one))
    })
}

fn language_effect_gap(
    path_str: &str,
    lang: Language,
    mode: EffectMode,
) -> Option<(String, String)> {
    match (lang, mode) {
        (Language::Rust, _) => Some((
            LEDGER_GAPS[0].into(),
            format!("{path_str}: Rust has no effect ledger extractor"),
        )),
        (Language::Typescript, EffectMode::RequireTransaction) => Some((
            LEDGER_GAPS[0].into(),
            format!("{path_str}: TypeScript/JavaScript has no transaction-scope effect extractor"),
        )),
        (Language::Typescript, EffectMode::ForbidDetached) => Some((
            LEDGER_GAPS[0].into(),
            format!("{path_str}: TypeScript/JavaScript has no detached-spawn effect extractor"),
        )),
        (
            Language::Typescript,
            EffectMode::RequireCompanion {
                ts_unextracted_shape: true,
            },
        ) => Some((
            LEDGER_GAPS[0].into(),
            format!(
                "{path_str}: TypeScript/JavaScript has no built-in db_write or filesystem effect extractor"
            ),
        )),
        _ => None,
    }
}

fn fact_effect_gap(path_str: &str, f: &SyntaxFact) -> Option<(String, String)> {
    match f.kind {
        SyntaxKind::DynamicDispatch
        | SyntaxKind::MonkeyPatch
        | SyntaxKind::RuntimeRegistration
        | SyntaxKind::InterfaceCall => Some((
            LEDGER_GAPS[0].into(),
            format!(
                "{path_str}:{}: dynamic or interface construct `{}` may hide effects",
                f.code_ref.start_line, f.detail
            ),
        )),
        SyntaxKind::UnexpandedMacro | SyntaxKind::InactiveCfg => Some((
            LEDGER_GAPS[0].into(),
            format!(
                "{path_str}:{}: uninspected `{:?}` (`{}`)",
                f.code_ref.start_line, f.kind, f.detail
            ),
        )),
        SyntaxKind::Import if f.subject.as_deref() == Some(UNRESOLVED_IMPORT) => Some((
            LEDGER_GAPS[0].into(),
            format!(
                "{path_str}:{}: unresolved import `{}` may hide effects",
                f.code_ref.start_line, f.detail
            ),
        )),
        _ => None,
    }
}

pub(super) fn syntax_and_file_gaps(
    scope: &Scope<'_>,
    facts: &RunFacts,
    mode: EffectMode,
    inspected: &mut Vec<CodeRef>,
) -> Vec<(String, String)> {
    let mut gaps = Vec::new();
    for file in &scope.head_files {
        let Some(side) = file.side(SourceSide::Head) else {
            continue;
        };
        let path_str = side.path.as_str();
        if let Some((lang, _)) = source_language(path_str) {
            if let Some(r) = head_ref_from_facts(facts, &side.path) {
                inspected.push(r);
            }

            if let Some(gap) = language_effect_gap(path_str, lang, mode) {
                gaps.push(gap);
            }

            let doc = facts
                .syntax
                .iter()
                .find(|d| d.side == SourceSide::Head && d.language == lang);
            let Some(doc) = doc else {
                gaps.push((
                    LEDGER_GAPS[0].into(),
                    format!("{path_str}: syntax facts did not run for {lang:?}"),
                ));
                continue;
            };
            match doc.files.get(path_str) {
                None => gaps.push((
                    LEDGER_GAPS[0].into(),
                    format!("{path_str}: file is missing from syntax facts"),
                )),
                Some(status) if status != "ok" => gaps.push((
                    "SYNTAX_PARSE_FAILED".into(),
                    format!("{path_str}: {status}"),
                )),
                Some(_) => {}
            }

            for lim in &doc.limitations {
                if lim
                    .strip_prefix(path_str)
                    .is_some_and(|rest| rest.starts_with(':'))
                {
                    gaps.push((LEDGER_GAPS[0].into(), lim.clone()));
                }
            }

            for f in doc
                .facts
                .iter()
                .filter(|f| f.in_change && f.code_ref.path == side.path)
            {
                if let Some(gap) = fact_effect_gap(path_str, f) {
                    gaps.push(gap);
                }
            }
        } else if path_str
            .rsplit_once('.')
            .is_some_and(|(_, ext)| UNSUPPORTED_EXTENSIONS.contains(&ext))
        {
            gaps.push((
                LEDGER_GAPS[0].into(),
                format!("{path_str}: language has no effect ledger extractor"),
            ));
        }
    }
    gaps
}

fn head_ref_from_facts(facts: &RunFacts, path: &RepoPath) -> Option<CodeRef> {
    facts
        .ledger
        .entries
        .iter()
        .flat_map(|e| &e.head)
        .find(|o| &o.code_ref.path == path)
        .map(|o| o.code_ref.clone())
        .or_else(|| {
            facts
                .syntax
                .iter()
                .filter(|d| d.side == SourceSide::Head)
                .flat_map(|d| &d.facts)
                .find(|f| &f.code_ref.path == path)
                .map(|f| f.code_ref.clone())
        })
}

pub(super) fn registry_changed_gaps(
    facts: &RunFacts,
    scope: &Scope<'_>,
    effects: &[String],
    kinds: &[EffectKind],
) -> Vec<String> {
    facts
        .ledger
        .registry
        .iter()
        .filter(|b| b.status == BindingStatus::ImplementationChanged)
        .filter(|b| {
            matches_selector(
                b.kind,
                &b.symbol,
                Some(b.registry_id.as_str()),
                effects,
                kinds,
            ) && (b
                .implementation
                .iter()
                .any(|i| scope.unit_paths.contains(&i.path))
                || facts.ledger.entries.iter().any(|e| {
                    entry_in_scope(e, scope)
                        && e.registry_id.as_deref() == Some(b.registry_id.as_str())
                }))
        })
        .map(|b| {
            format!(
                "{}: registry `{}` ({}) implementation changed in this diff",
                LEDGER_GAPS[1], b.registry_id, b.symbol
            )
        })
        .collect()
}

pub(super) fn collect_inspected(
    scope: &Scope<'_>,
    reader: &dyn SnapshotReader,
    existing: &mut Vec<CodeRef>,
) {
    if !existing.is_empty() {
        return;
    }

    for file in &scope.head_files {
        if let Some(side) = file.side(SourceSide::Head)
            && let Some(r) = head_ref(reader, &side.path, 1, 1)
        {
            existing.push(r);
        }
    }
}

fn eval_require_transaction(
    effects: &[String],
    kinds: &[EffectKind],
    scope: &Scope<'_>,
    facts: &RunFacts,
    reader: &dyn SnapshotReader,
) -> EvalOutcome {
    let mut violations = Vec::new();
    let mut unknown_notes = Vec::new();
    let mut unknown_code: Option<String> = None;
    let mut inspected = Vec::new();

    for reg_gap in registry_changed_gaps(facts, scope, effects, kinds) {
        unknown_code.get_or_insert_with(|| LEDGER_GAPS[1].into());
        unknown_notes.push(reg_gap);
    }

    for entry in facts
        .ledger
        .entries
        .iter()
        .filter(|e| !e.head.is_empty() && entry_in_scope(e, scope))
        .filter(|e| matches_selector(e.kind, &e.target, e.registry_id.as_deref(), effects, kinds))
    {
        let binding_changed =
            entry.registry_id.as_deref().is_some_and(|id| {
                facts.ledger.registry.iter().any(|b| {
                    b.registry_id == id && b.status == BindingStatus::ImplementationChanged
                })
            });
        if binding_changed {
            unknown_code.get_or_insert_with(|| LEDGER_GAPS[1].into());
            let msg = format!(
                "{}: `{}` registry implementation changed",
                LEDGER_GAPS[1], entry.effect_id
            );
            if !unknown_notes.contains(&msg) {
                unknown_notes.push(msg);
            }
        }

        for occ in &entry.head {
            inspected.push(occ.code_ref.clone());
            if occ.transaction_scope.starts_with("none") {
                violations.push((
                    occ.code_ref.clone(),
                    format!(
                        "effect `{}` runs outside a transaction (`{}`) at {}:{}",
                        entry.target,
                        occ.transaction_scope,
                        occ.code_ref.path,
                        occ.code_ref.start_line
                    ),
                ));
            } else if !occ.transaction_scope.starts_with("transaction") {
                unknown_code.get_or_insert_with(|| LEDGER_GAPS[0].into());
                unknown_notes.push(format!(
                    "{}: `{}` transaction scope is `{}` at {}:{}",
                    LEDGER_GAPS[0],
                    entry.target,
                    occ.transaction_scope,
                    occ.code_ref.path,
                    occ.code_ref.start_line
                ));
            } else if entry.resolution != Resolution::Resolved {
                unknown_code.get_or_insert_with(|| LEDGER_GAPS[0].into());
                unknown_notes.push(format!(
                    "{}: `{}` resolution is {:?}, not Resolved",
                    LEDGER_GAPS[0], entry.effect_id, entry.resolution
                ));
            }
        }
    }

    for (code, note) in
        syntax_and_file_gaps(scope, facts, EffectMode::RequireTransaction, &mut inspected)
    {
        unknown_code.get_or_insert(code);
        if !unknown_notes.contains(&note) {
            unknown_notes.push(note);
        }
    }

    if !violations.is_empty() {
        return EvalOutcome::Violated {
            violations,
            limitations: unknown_notes,
        };
    }

    if let Some((code, next, limits)) = scope.scope_gap() {
        return EvalOutcome::Unknown {
            reason_code: code,
            next_evidence_needed: next,
            limitations: limits,
        };
    }

    if let Some(code) = unknown_code {
        return EvalOutcome::Unknown {
            reason_code: code,
            next_evidence_needed:
                "resolved transaction receiver and current registry bindings for every matched effect"
                    .into(),
            limitations: unknown_notes,
        };
    }

    collect_inspected(scope, reader, &mut inspected);
    EvalOutcome::Supported {
        inspected_refs: inspected,
    }
}

fn eval_forbid_detached(
    effects: &[String],
    kinds: &[EffectKind],
    scope: &Scope<'_>,
    facts: &RunFacts,
    reader: &dyn SnapshotReader,
) -> EvalOutcome {
    let mut violations = Vec::new();
    let mut unknown_notes = Vec::new();
    let mut unknown_code: Option<String> = None;
    let mut inspected = Vec::new();

    for reg_gap in registry_changed_gaps(facts, scope, effects, kinds) {
        unknown_code.get_or_insert_with(|| LEDGER_GAPS[1].into());
        unknown_notes.push(reg_gap);
    }

    for entry in facts
        .ledger
        .entries
        .iter()
        .filter(|e| !e.head.is_empty() && entry_in_scope(e, scope))
        .filter(|e| matches_selector(e.kind, &e.target, e.registry_id.as_deref(), effects, kinds))
    {
        for occ in &entry.head {
            inspected.push(occ.code_ref.clone());
            if occ.lifetime_scope.starts_with("detached:") {
                violations.push((
                    occ.code_ref.clone(),
                    format!(
                        "effect `{}` runs in `{}` lifetime scope at {}:{}",
                        entry.target,
                        occ.lifetime_scope,
                        occ.code_ref.path,
                        occ.code_ref.start_line
                    ),
                ));
            }
        }

        if entry.resolution == Resolution::DynamicUnknown {
            unknown_code.get_or_insert_with(|| LEDGER_GAPS[0].into());
            unknown_notes.push(format!(
                "{}: `{}` has DynamicUnknown resolution",
                LEDGER_GAPS[0], entry.effect_id
            ));
        }
    }

    for (code, note) in
        syntax_and_file_gaps(scope, facts, EffectMode::ForbidDetached, &mut inspected)
    {
        unknown_code.get_or_insert(code);
        if !unknown_notes.contains(&note) {
            unknown_notes.push(note);
        }
    }

    if !violations.is_empty() {
        return EvalOutcome::Violated {
            violations,
            limitations: unknown_notes,
        };
    }

    if let Some((code, next, limits)) = scope.scope_gap() {
        return EvalOutcome::Unknown {
            reason_code: code,
            next_evidence_needed: next,
            limitations: limits,
        };
    }

    if let Some(code) = unknown_code {
        return EvalOutcome::Unknown {
            reason_code: code,
            next_evidence_needed:
                "statically resolved lifetime scopes and current registry bindings for matched effects"
                    .into(),
            limitations: unknown_notes,
        };
    }

    collect_inspected(scope, reader, &mut inspected);
    EvalOutcome::Supported {
        inspected_refs: inspected,
    }
}

pub(super) fn eval_effect(
    rule: &EffectCheck,
    scope: &Scope<'_>,
    facts: &RunFacts,
    reader: &dyn SnapshotReader,
) -> EvalOutcome {
    match rule {
        EffectCheck::RequireTransaction { effects, kinds } => {
            eval_require_transaction(effects, kinds, scope, facts, reader)
        }
        EffectCheck::ForbidDetached { effects, kinds } => {
            eval_forbid_detached(effects, kinds, scope, facts, reader)
        }
        EffectCheck::RequireCompanion {
            trigger_effects,
            required_effects,
        } => eval_require_companion(trigger_effects, required_effects, scope, facts, reader),
    }
}
