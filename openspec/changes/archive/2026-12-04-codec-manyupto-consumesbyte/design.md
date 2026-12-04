# Design — `codec-manyupto-consumesbyte`

## Context

`codec-consumer-surface` §1 asserts, in three documents, that
`ConsumesByte (manyUpTo n p)` is false at `n = 0` and **true for `1 ≤ n`**. It is false
at every `n`. This change corrects the premise and lands the two facts that are true
plus the gate fix the correction surfaced.

## Goals / Non-Goals

**Goals:** record the true statement; make `manyUpTo`'s absence a theorem rather than a
trap; close the gate hole that a `brecOn`-shaped body falls into.

**Non-Goals:** no change to `manyUpTo` itself (its `Rel` denotation and ordering are
correct); no new decoder; no rename.

## Decisions

### D1 — `manyUpTo` has no `ConsumesByte` at any `n`, and that is a _different_ fact from `optional`'s

Both are absent, and the shapes are easy to conflate. `optional p` fails because of its
`pure none` branch, at every `p`. `manyUpTo n p` fails because its `k = 0` member is
`count 0 p`, which decodes `([], Suffix.id m s)` — the whole buffer in place — and that
member is in the `List.range (n + 1)` enumeration for **every** `n`.

The measured proof is four lines and needs no `n` case split:

```
countZero_decode : decode (count 0 p) s = [([], Suffix.id m s)]        -- `rfl`-derivable
not_manyUpTo_consumesByte :
  ¬ ConsumesByte (manyUpTo n p)   -- 0 ∈ List.range (n+1); count 0 decodes in place
```

**The `0 ∈ List.range (n+1)` step is the whole content, and it is where the false
premise came from.** Anyone reading `List.range (n + 1)` as `1 .. n` gets `1 ≤ n` and a
witness. It is `0 .. n`. That is the one-character difference that put a false scenario
into a spec.

### D2 — the fix is the `¬` theorem, not a weaker `iff`

An `iff` (`ConsumesByte (manyUpTo n p) ↔ False`) is true and is strictly worse: it
suggests a condition to satisfy. The `¬` form says "this does not hold", which is what a
consumer needs, and it carries no hypothesis to mistake for a repair.

### D3 — `isBareProj` must not treat a value-level recursion as a selection (`P1`)

Found while implementing §1's `choiceConsumesByte`. A theorem written as a structural
recursion at an explicit `List` argument elaborates to a body rooted at `List.brecOn`,
and `CodecAxioms.isBareProj` read `List.brecOn` as a projection constant. The gate's
**completeness** arm then demanded the theorem be allowlisted as a projection — i.e.
removed from the gated universe with no `#print axioms` check.

The arm firing is the arm working: it is the `codec-audit-round-seven` GC-04 mechanism
doing exactly what it exists for. The _classification_ was wrong.

The fix, `CodecAxioms.isValueRecursion`, is applied at the **root** of the body only:

- a body whose peeled head is `brecOn` / `recOn` / `rec` / `casesOn` / `fix` / `below`
  is a by-`cases` induction over a **value**, not a selection;
- applying it at the root (not inside `isProjOfHyp`) keeps the case where a value
  recursion is nested _inside_ a projection handoff — that is still the projection it is.

**Measured safety, both directions** (`scratch/q5-names.lean`):

| quantity                                         | value |
| ------------------------------------------------ | ----- |
| bodies whose head matches the six names          | 260   |
| bare projections in the `Codec`/`Iso` namespaces | 14    |
| **real projections the exclusion would hide**    | **0** |

**Mutation test:** removing the exclusion makes the completeness arm fire naming
`Codec.choiceConsumesByte`.

**Refuted in the same session, recorded so it is not retried:** dropping the
`bvar`/`fvar` leaves from `isProjOfHyp`. The **validity** arm refuted it in one build —
`Codec.CandAligned_fst`, `Codec.CandAligned_at`, `Codec.packedCands_mem`,
`Iso.apply_eq_some_of_unapply`, `Iso.unapply_eq_some_of_apply` all lost their
classification. A bare `fun x => x` is unreachable anyway: `isProjConst` requires the head
to have a `proj` body.

### D4 — the alternative "write the theorem differently" is worse, and why

A `by`-block `induction ps with` produces a body `isBareProj` does not flag, so §1 could
be implemented _around_ the gate rather than _through_ it. Rejected: it leaves the gate
misfiring for the next author, and a structural recursion written to the equation
compiler is the idiomatic spelling. Fix the check, not the spelling.

## Risks / Trade-offs

- **Gate load.** Three new public theorems, each needing its `#guard_msgs` block and
  `gatedNames` entry in the same commit. Constants move.
- **`Count`-shaped bodies.** `countZero_decode` is `simp only [...]; rfl` — a definitional
  identity. It is kept because it is the _antecedent_ of the `¬` theorem and is used by
  name, but AGENTS.md's "a `rfl` theorem is not a law" rule applies: it is a restatement
  and is gated as such. `countZero_trans` and `countOne_mem_fst` are **not** landed —
  they exist only to serve the false `iff` this change removes.

## Migration Plan

One commit per §. `codec`'s delta and `codec-consumer-surface`'s delta both name the
requirement, so this change archives **first** (see `tasks.md` §4 and `AGENTS.md`'s
archive hazard).

## Open Questions

None.
