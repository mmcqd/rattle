// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What `ext` finds, as data and in words.

use super::*;

antt_elab::shaped! {
/// What `ext`'s own code finds.
pub enum Finding of a tactic {
    /// `ext`: the goal is not determined yet. The elaborator's own refusal says which unknown is open.
    GoalIsNotDetermined = "ext-goal-is-not-determined" in RewriteUndetermined, NotDeterminedYet { refusal: HeldMessage },
    /// `ext`: the goal does not end in a `Path` or `PathP`, and no custom extensionality lemma was listed.
    GoalIsNoPath = "ext-goal-is-no-path" in TacticRefused, CallIllFormed { goal: ShownTerm },
    /// `ext`: every part of the goal closed by extensionality, so no trailing proof term is needed.
    AlreadyClosed = "ext-already-closed" in TacticRefused, CallIllFormed,
    /// `ext`: no extensionality rule reduced the goal.
    NothingToReduce = "ext-nothing-to-reduce" in TacticRefused, NothingFound {
        goal: ShownTerm,
        /// set if a record could not be unpacked because one of its fields is private to another module
        shut: Option<Box<Shut>>,
    },
    /// `ext`: with no trailing term, the reduced goal does not hold by reflexivity.
    DoesNotClose = "ext-does-not-close" in NoProofFound, NothingFound {
        left: ShownTerm,
        /// set if an inner record could not be unpacked because one of its fields is private to another module
        shut: Option<Box<Shut>>,
    },
}
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::GoalIsNotDetermined { refusal } => {
                to.words("`ext`: ")
                    .held(refusal)
                    .words(". `ext` needs the goal fully determined before reducing it");
            }
            Finding::GoalIsNoPath { goal } => {
                to.words("`ext` reduces a `Path` or `PathP` goal (or a function into one), and `")
                    .term(goal)
                    .words("` is not one")
                    .advice()
                    .words("list a custom lemma with `ext by L t`, or prove the goal another way");
            }
            Finding::AlreadyClosed => {
                to.words("`ext` already closed every part of the goal")
                    .advice()
                    .words("drop the trailing term and write `ext` (or `ext by L`)");
            }
            Finding::NothingToReduce { goal, shut } => {
                to.words("`ext` found no extensionality rule for `")
                    .term(goal)
                    .words("`");
                if let Some(shut) = shut {
                    to.clause(&**shut);
                }
                to.advice().words(
                    "list a custom extensionality lemma with `ext by L t`, or prove it directly",
                );
            }
            Finding::DoesNotClose { left, shut } => {
                to.words("`ext` reduced the goal to `")
                    .term(left)
                    .words("`, which does not hold by reflexivity");
                if let Some(shut) = shut {
                    to.clause(&**shut);
                }
                to.advice()
                    .words("supply a proof term with `ext t` or `ext by L t` (`ext ?` shows it as a hole's goal)");
            }
        }
    }
}
