# Design — `codec-decodeone-completeness`

## Context

The starting state, measured 2026-11-20 (`Codec/DecodeOne.lean` at `79c8ffb`):

```
decodeOne              : Codec α → Array UInt8 → Nat → Option (α × Nat)   -- committed choice
decodeOne_mem          : soundness, UNCONDITIONAL                          -- landed
decodeArray_unique     : at most one result under Functional ∧ RelAligned -- landed
decodeOne_not_complete_of_functional_aligned : the refutation             -- landed 2026-11-20
```

`decodeOne`'s shape is the whole design problem: it is a **recursive function** whose
`seq` case commits to the first `d₁` result, so its correctness cannot be a property
of the result _set_ of the composite. It has to be a property of the description that
**distributes**, because the recursion consumes it per constructor.

## D1 — The predicate is `head?`, not "succeeds when non-empty"

**Decision.** `Codec.FirstResult d := ∀ a i, decodeOne d a i = (decodeArray d a i).head?`

**Why not** the obvious "`decodeArray d a i ≠ [] → ∃ x c, decodeOne d a i = some (x, c)`":
it is **strictly weaker than the truth**, and weaker in a way that makes the
`seq` induction fall apart. The `seq` case must know _which_ result `decodeOne` picked
in order to know which cursor `d₂` runs at; "some result exists" does not identify it.
The `head?` form states the strong fact the recursion already enforces — `decodeOne`
returns exactly the head — and it does so **totally**: `head?` is `none` on `[]`,
and `decodeOne` is `none` on `[]` too (that is what soundness plus the empty case
gives), so no non-emptiness hypothesis is dragged through the induction.

**Non-vacuity** is then a corollary, not a separate worry: `decodeArray d a i ≠ []`
and `decodeOne d a i = (decodeArray d a i).head?` immediately give `some (x, c)` for
the head. The module proves that bridge rather than restating the weaker law.

**Rejected:** stating both forms as two theorems. One predicate with one law is the
tree's existing discipline (`[W3]`'s "one agreement theorem rather than a second
definition"), and two statements of the same fact is how they drift apart.

## D2 — It distributes, and `alt` needs **both** branches

**Decision.** One lemma per constructor, and for `alt` the hypothesis is
`FirstResult d₁ ∧ FirstResult d₂`, not `FirstResult d₁` alone.

**Why the second half matters, and why it is not obvious.** My first sketch claimed
`alt` needs only `d₁`, on the argument that `decodeOne` is `orElse`, so if `d₁` yields
`some` the answer is `d₁`'s head. Measured in `scratch/design2.lean`: the branch where
`decodeArray d₁ a i = []` **falls through to `decodeOne d₂`**, and there
`head? (d₁ ++ d₂)` is `d₂`'s head — which only `FirstResult d₂` pins. So the lemma
fails with `d₁`'s hypothesis alone, and the accepted statement carries both.

This is recorded because it is the same class of error the change exists to correct:
a hypothesis stated one level too coarse. The `alt` case is _not_ "only the first
branch matters"; it is "only the first branch matters **when it is non-empty**".

**`seq`:** needs `FirstResult d₁` (to know the cursor `c₁`) and `FirstResult d₂` at
that cursor. The proof obligation that is genuinely new is `head?` of the `flatMap`
in `decodeArray`'s `seq` case — a list lemma, not a `Codec` lemma, and the one real
`List` work in this change.

**Leaves.** `byte`, `satisfy`, `pure`, `empty` are each one `by_cases` on the cursor
bound (`empty` and `pure` close by `simp`).

## D3 — The law states completeness, and uniqueness follows by composition

**Decision.** The gated law is `decodeOne_eq_headOf_decodeArray : FirstResult d → decodeOne d a i =
(decodeArray d a i).head?` (**it is the definition's own content**, so it is stated as
the _use_ of the hypothesis, not as a separate theorem — see the tasks). What is
proved as a _consequence_ is the completeness corollary and the agreement with
`decodeArray_unique`.

**Why this is not circular.** `FirstResult` is a hypothesis a caller supplies, exactly
as `ConsumesByte` is for `decodeRepeat`; nothing here proves it for a composite
without its parts. The change's deliverable is: the predicate, its distribution (so a
caller _can_ build it for a composite from its leaves), and the laws it buys.

## D4 — The non-vacuity witness is the already-landed counterexample

**Decision.** `decodeOne_not_complete_of_functional_aligned` (landed 2026-11-20) is
reused as the proof that `FirstResult` is **not** implied by the whole-description
hypothesis. No new witness is built.

**Why.** The refutation and the non-vacuity proof are the same fact read two ways:
the witness satisfies `Functional ∧ RelAligned` (its uniqueness hypotheses) and
violates `FirstResult`. Building a second witness would duplicate the measurement and
risk the two drifting.

## D5 — No `openspec` requirement change beyond the new scenarios

The spec delta ADDs a requirement for the committed decoder's gate. It does not MODIFY
an existing requirement, so there is no archive-order hazard with any open or archived
change.
