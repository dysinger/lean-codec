# Proposal — `codec-manyupto-consumesbyte`

## Why

`codec-consumer-surface` §1 was authored on a premise that is **false**, and the
premise is written into that change's spec delta, its design (D1) and its task 1.2.

The premise: `ConsumesByte (manyUpTo n p)` is false at `n = 0` and **true for `1 ≤ n`**,
so the witness exists with a lower bound (`1 ≤ n`) and task 1.2 asks for exactly that
pair (`…_of_one_le` / `…_false_at_zero`).

**Measured 2026-11-29: it is false at every `n`.** `manyUpTo n p` is
`choice ((List.range (n + 1)).map (fun k => count k p))`; `List.range (n + 1)` starts at
`0` for **every** `n`, so `count 0 p` is a member of the `choice` at every `n`; and
`count 0 p` decodes `([], Suffix.id m s)` — `remaining = m`, not `< m`. So
`manyUpTo n p` has a non-consuming result for every `n`, and **no `ConsumesByte`
witness exists at any `n`**:

```lean
theorem not_manyUpTo_consumesByte {α : Type} (p : Codec α) (n : Nat) :
    ¬ ConsumesByte (manyUpTo n p)     -- `[propext, Quot.sound]`-only, proved
```

This is the repository's recurring defect class wearing a new hat: **a true theorem's
neighbour is a false sentence**, and the sentence sat in a spec delta, a design
decision and a task — three documents — with no check reading any of them. Every
reviewer of the batch accepted it; it was found by attempting the proof the plan asked
for.

### The consequence is larger than the task

`ConsumesByte` is the witness `decodeWhole` / `decodeWholeOne` / `decodeRepeat` take as a
parameter. So the finding is not "the bound is wrong" but:

> **`manyUpTo` is unreachable from every proved whole-input decoder, at every `n`.**

`codec-consumer-surface`'s own proposal measures the cost of the _reverse_ defect for
`choice` ("the path that requires a proof is the correct one, and the path that
requires none is wrong"). For `manyUpTo` both paths are closed: `decodeWhole*` needs a
witness that cannot exist, and the witness-free decoders (`decodeFullArray`,
`decodeOne`) are the traps. A consumer reaching for bounded repetition has to use
`count n p` (which **does** consume, for `1 ≤ n`, and already has
`countSuccConsumesByte`) or the run values (`relRepeat`/`decodeRepeat`).

`manyUpTo` itself is not wrong — its `Rel` denotation (`Rel_manyUpTo`) and its
documented shortest-first ordering are correct and stay. What is wrong is the claim
that a consumer can decode one **whole**.

## What Changes

- **The `codec` spec delta of `codec-consumer-surface` is corrected**, not this
  package's behaviour: the ADDED requirement _"`ConsumesByte` is derivable for every
  combinator a grammar composes"_ loses the false `1 ≤ n` scenario and gains a true one
  recording that `manyUpTo` has **no** witness at any `n`, with the reason. The
  declaration `manyUpTo`'s docstring gains the same fact, next to the ordering warning
  it already carries.
- **`codec-consumer-surface` task 1.2 is rewritten** from "add `manyUpTo_consumesByte_iff`
  (or the pair `…_of_one_le` / `…_false_at_zero`)" to "prove `¬ ConsumesByte (manyUpTo n p)`
  for all `n`", and its dependency in `tasks.md` §1's finding table (`UX-5`) is
  restated.
- **The `isBareProj` gate hole is closed** (found while implementing §1's
  `choiceConsumesByte`): a theorem written as a structural recursion at an explicit
  `List` elaborates to a body rooted at `List.brecOn`, which the gate classified as a
  **bare projection** — i.e. it would have been allowlisted and silently un-gated. The
  fix is measured-safe (0 of 14 real projections hidden, 260 bodies matched).
- **Nothing else.** No `Codec` constructor, no change to any existing theorem's
  statement, no new law beyond the three §1 facts that are true.

## Capabilities

### New Capabilities

None.

### Modified Capabilities

- `codec`: one requirement MODIFIED — "`ConsumesByte` is derivable for every combinator
  a grammar composes" — whose `manyUpTo` scenario is replaced by the true statement.
  The other three scenarios and the requirement's prose are carried forward unchanged.

## Impact

- **Code:** `Codec/Combinators.lean` (the `manyUpTo` docstring; `choiceConsumesByte`,
  `not_optionalConsumesByte`, `not_manyUpTo_consumesByte`), `Axioms.lean` (the
  `isBareProj` arm and the re-derived constants).
- **Gate:** the change **does** move the constants — new public theorems need their
  `#guard_msgs` block and `gatedNames` entry in the same commit.
- **Ordering:** this change must land **before** `codec-consumer-surface` §1, because
  §1's tasks and its spec delta are what it corrects. It MODIFIES a requirement
  `codec-consumer-surface` also modifies, so the archive order is recorded in
  `tasks.md` (this one first — see the archive hazard in `AGENTS.md`).
- **Two claims I made in the session that this change records as REFUTED**, so they are
  not re-derived: `omega` is not broken (it correctly refuses false goals; the "broken"
  reading came from authoring false goals), and `manyUpTo_consumesByte_of_pos` was
  reported as proved when it was never in the tree.
