# The findings of `crates/antt-elab/src/elab/forms/ext.rs`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

What `ext`'s own code finds.
What the columns are: `README.md`.

| Code | Variant | Kind, class | What was found | Fields |
|---|---|---|---|---|
| `ext-already-closed` | `AlreadyClosed` | `TacticRefused`, `CallIllFormed` | `ext`: every part of the goal closed by extensionality, so no trailing proof term is needed. | none |
| `ext-does-not-close` | `DoesNotClose` | `NoProofFound`, `NothingFound` | `ext`: with no trailing term, the reduced goal does not hold by reflexivity. `shut`: set if an inner record could not be unpacked because one of its fields is private to another module. | `left: ShownTerm`; `shut: Option<Box<Shut>>` |
| `ext-goal-is-no-path` | `GoalIsNoPath` | `TacticRefused`, `CallIllFormed` | `ext`: the goal does not end in a `Path` or `PathP`, and no custom extensionality lemma was listed. | `goal: ShownTerm` |
| `ext-goal-is-not-determined` | `GoalIsNotDetermined` | `RewriteUndetermined`, `NotDeterminedYet` | `ext`: the goal is not determined yet. The elaborator's own refusal says which unknown is open. | `refusal: HeldMessage` |
| `ext-nothing-to-reduce` | `NothingToReduce` | `TacticRefused`, `NothingFound` | `ext`: no extensionality rule reduced the goal. `shut`: set if a record could not be unpacked because one of its fields is private to another module. | `goal: ShownTerm`; `shut: Option<Box<Shut>>` |
