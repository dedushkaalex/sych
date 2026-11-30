//! Companion effect checks (`EffectCheck::RequireCompanion`) over `EffectLedger` and `SyntaxFacts`.

use std::collections::{BTreeMap, BTreeSet};

use crate::broker::UNRESOLVED_IMPORT;
use crate::config::EffectKind;
use crate::effects::{LEDGER_GAPS, Resolution, effect_of};
use crate::{CodeRef, RepoPath, RunFacts, SnapshotReader, SourceSide, SyntaxKind};

use super::effect_checks::{
    EffectMode, collect_inspected, entry_in_scope, matches_patterns, registry_changed_gaps,
    syntax_and_file_gaps, ts_companion_unextracted,
};
use super::{EvalOutcome, Scope};

#[derive(Clone)]
struct HeadEffect {
    kind: EffectKind,
    target: String,
    registry_id: Option<String>,
    code_ref: CodeRef,
    dynamic_unknown: bool,
}

type ConstructKey = (RepoPath, Option<String>);

fn collect_head_effects(
    scope: &Scope<'_>,
    facts: &RunFacts,
    inspected: &mut Vec<CodeRef>,
) -> (
    BTreeMap<ConstructKey, Vec<HeadEffect>>,
    BTreeSet<ConstructKey>,
) {
    let mut by_construct: BTreeMap<ConstructKey, Vec<HeadEffect>> = BTreeMap::new();
    let mut dynamic_constructs: BTreeSet<ConstructKey> = BTreeSet::new();

    for entry in facts
        .ledger
        .entries
        .iter()
        .filter(|e| !e.head.is_empty() && entry_in_scope(e, scope))
    {
        let key = (entry.path.clone(), entry.symbol.clone());
        if entry.resolution == Resolution::DynamicUnknown {
            dynamic_constructs.insert(key.clone());
        }

        let Some(first) = entry.head.first() else {
            continue;
        };
        inspected.push(first.code_ref.clone());
        by_construct.entry(key).or_default().push(HeadEffect {
            kind: entry.kind,
            target: entry.target.clone(),
            registry_id: entry.registry_id.clone(),
            code_ref: first.code_ref.clone(),
            dynamic_unknown: entry.resolution == Resolution::DynamicUnknown,
        });
    }

    // Include `SyntaxFacts` on HEAD so unchanged `Preserved` companion/trigger effects pruned
    // from `EffectLedger` remain visible in the same `(path, symbol)`.
    for doc in facts.syntax.iter().filter(|d| d.side == SourceSide::Head) {
        for fact in doc
            .facts
            .iter()
            .filter(|f| scope.unit_paths.contains(&f.code_ref.path))
        {
            let key = (fact.code_ref.path.clone(), fact.symbol.clone());
            if matches!(
                fact.kind,
                SyntaxKind::DynamicDispatch
                    | SyntaxKind::MonkeyPatch
                    | SyntaxKind::RuntimeRegistration
                    | SyntaxKind::InterfaceCall
                    | SyntaxKind::UnexpandedMacro
                    | SyntaxKind::InactiveCfg
            ) || (fact.kind == SyntaxKind::Import
                && fact.subject.as_deref() == Some(UNRESOLVED_IMPORT)
                && fact.symbol.is_some())
            {
                dynamic_constructs.insert(key);
                continue;
            }

            let Some((kind, target)) = effect_of(fact, doc.language, &facts.ledger.registry) else {
                continue;
            };
            let registry_id = (fact.kind == SyntaxKind::RegisteredEffectCall)
                .then(|| {
                    facts
                        .ledger
                        .registry
                        .iter()
                        .find(|b| b.symbol == target)
                        .map(|b| b.registry_id.clone())
                })
                .flatten();
            let list = by_construct.entry(key).or_default();
            if !list.iter().any(|e| e.kind == kind && e.target == target) {
                list.push(HeadEffect {
                    kind,
                    target,
                    registry_id,
                    code_ref: fact.code_ref.clone(),
                    dynamic_unknown: false,
                });
            }
        }
    }

    (by_construct, dynamic_constructs)
}

fn check_construct_companion(
    key: &ConstructKey,
    effects_in_sym: &[HeadEffect],
    has_dynamic_construct: bool,
    trigger_effects: &[String],
    required_effects: &[String],
    violations: &mut Vec<(CodeRef, String)>,
    unknown_notes: &mut Vec<String>,
) -> bool {
    let triggers: Vec<&HeadEffect> = effects_in_sym
        .iter()
        .filter(|e| matches_patterns(e.kind, &e.target, e.registry_id.as_deref(), trigger_effects))
        .collect();
    if triggers.is_empty() {
        return false;
    }

    let (path, symbol) = key;
    let has_dynamic = has_dynamic_construct || effects_in_sym.iter().any(|e| e.dynamic_unknown);
    let Some(sym_name) = symbol.as_deref() else {
        unknown_notes.push(format!(
            "{}: trigger effect `{}` at {}:{} has no resolved enclosing symbol",
            LEDGER_GAPS[0], triggers[0].target, path, triggers[0].code_ref.start_line
        ));
        return true;
    };

    let has_companion = effects_in_sym.iter().any(|e| {
        matches_patterns(
            e.kind,
            &e.target,
            e.registry_id.as_deref(),
            required_effects,
        )
    });

    if has_companion {
        if has_dynamic {
            unknown_notes.push(format!(
                "{}: `{path}#{sym_name}` contains unresolved dynamic calls",
                LEDGER_GAPS[0]
            ));
            return true;
        }

        return false;
    }

    if has_dynamic {
        unknown_notes.push(format!(
            "{}: `{path}#{sym_name}` has trigger `{}` without static companion {:?}, \
             but contains `DynamicUnknown` / dynamic calls",
            LEDGER_GAPS[0], triggers[0].target, required_effects
        ));
        return true;
    }

    for trig in triggers {
        violations.push((
            trig.code_ref.clone(),
            format!(
                "effect `{}` in `{path}#{sym_name}` is missing required companion effect {:?} on HEAD",
                trig.target, required_effects
            ),
        ));
    }
    false
}

pub(super) fn eval_require_companion(
    trigger_effects: &[String],
    required_effects: &[String],
    scope: &Scope<'_>,
    facts: &RunFacts,
    reader: &dyn SnapshotReader,
) -> EvalOutcome {
    let mut violations = Vec::new();
    let mut unknown_notes = Vec::new();
    let mut unknown_code: Option<String> = None;
    let mut inspected = Vec::new();

    let all_patterns: Vec<String> = trigger_effects
        .iter()
        .chain(required_effects)
        .cloned()
        .collect();
    for reg_gap in registry_changed_gaps(facts, scope, &all_patterns, &[]) {
        unknown_code.get_or_insert_with(|| LEDGER_GAPS[1].into());
        unknown_notes.push(reg_gap);
    }

    let (by_construct, dynamic_constructs) = collect_head_effects(scope, facts, &mut inspected);

    for (key, effects_in_sym) in &by_construct {
        if check_construct_companion(
            key,
            effects_in_sym,
            dynamic_constructs.contains(key),
            trigger_effects,
            required_effects,
            &mut violations,
            &mut unknown_notes,
        ) {
            unknown_code.get_or_insert_with(|| LEDGER_GAPS[0].into());
        }
    }

    let mode = EffectMode::RequireCompanion {
        ts_unextracted_shape: ts_companion_unextracted(&all_patterns, &facts.ledger.registry),
    };
    for (code, note) in syntax_and_file_gaps(scope, facts, mode, &mut inspected) {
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
                "resolved enclosing symbols without DynamicUnknown or changed registry implementations"
                    .into(),
            limitations: unknown_notes,
        };
    }

    collect_inspected(scope, reader, &mut inspected);
    EvalOutcome::Supported {
        inspected_refs: inspected,
    }
}
