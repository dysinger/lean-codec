# Proposal — `codec-decodeone-completeness`

## Why

`Codec.decodeOne` is the committed-choice decoder: `alt` returns the first non-`none`
branch, `seq` commits to the **first** `d₁` result. It is sound unconditionally
(`decodeOne_mem`), but it can return `none` where `decodeArray` has results.

Until 2026-11-20 that was recorded as **open** — "not proved, recorded as open rather
than advertised as done". It is not open: it is **false**, and
`decodeOne_not_complete_of_functional_aligned` proves it with a two-lemma `decide`
counterexample. So the gap cannot be closed by working harder on the same statement.

The same commit measured something sharper, and this change exists because of it:

> **`Functional d ∧ RelAligned (Rel d)` — the pair that closes _uniqueness_ — does
> not imply completeness.** At cursor 0 the counterexample `d` has **at most one**
> `decodeArray` result (so `decodeArray_unique`'s conclusion holds of it) while
> `decodeOne` returns `none`.

The cause is structural: **`decodeOne` commits inside the sub-descriptions**, so a
hypothesis stated on the whole `Codec` value cannot see a sub-description's
ambiguity. In the witness, `Functional p` is false (value `0` sits at both length 0
and length 1) while the composition has one result, because `d₂` kills the ambiguity
after the fact.

**So the correct gate must distribute over the constructors** — the shape of
`Productive`/`ConsumesByte`, which are recursive properties of a `Codec` value
consumed per-constructor. This change states that property, proves it distributes,
and proves the completeness law it gates.

## What changes

1. A new predicate `Codec.FirstResult` — "`decodeOne` returns the head of
   `decodeArray`", stated so it is total and needs no non-emptiness side condition:
   `∀ a i, decodeOne d a i = (decodeArray d a i).head?`
2. It is proved to **distribute over every constructor** (`alt` needs both branches;
   `seq` needs both, at the cursor `d₁`'s first result picks) — one lemma per
   constructor, in the shape the tree already uses for `Productive`.
3. The law it gates: under `FirstResult d`, `decodeOne` is **complete** —
   `decodeOne d a i = (decodeArray d a i).head?`, hence it succeeds whenever
   `decodeArray` is non-empty, and returns the unique result under the uniqueness
   hypotheses.
4. The counterexample is recorded as **showing the gate is not vacuous**: it satisfies
   the old (whole-description) hypothesis and refutes the new conclusion, so
   `FirstResult` is neither implied by `Functional ∧ RelAligned` nor true of every
   description — it is the extra structure the law actually needs.

## What does not change

`decode`/`decodeArray` remain the full backtracking union. `decodeOne` stays a
distinct surface with unconditional soundness. No semantics move; this adds a
hypothesis and the laws it buys. The counterexample theorem already landed is not
removed — it is what pins the new gate as non-vacuous.

## Success criterion

`FirstResult` is defined, distribution is proved for all seven constructors, the
completeness law is proved under it, and the counterexample is wired in as the
non-vacuity witness. Gate green, every new law `[propext, Quot.sound]`-only
(`build` enforces zero `sorry`; `#print axioms` per family).
