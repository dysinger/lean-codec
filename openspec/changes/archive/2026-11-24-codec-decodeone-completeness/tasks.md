# Tasks — `codec-decodeone-completeness`

**Direction.** §1 states the predicate and pins it against the already-landed refutation
**before** proving anything about it — a predicate that the known counterexample does not
violate would be the wrong gate, and finding that out after five distribution lemmas is a
wasted session. §2 proves distribution per constructor. §3 proves the laws. §4 gates and
records.

**Input.** `Codec/DecodeOne.lean` at `79c8ffb`, whose header and README row both say
completeness is **refuted**, not open. `decodeOne_not_complete_of_functional_aligned` is
the measurement this whole change answers.

**Starting state** (measured at `79c8ffb`, gate green at 428 = 346 + 82):

```
decodeOne                                       : Codec α → Array UInt8 → Nat → Option (α × Nat)
decodeOne_mem                                   : soundness, unconditional
decodeArray_unique                              : at most one result under Functional ∧ RelAligned
decodeOne_not_complete_of_functional_aligned    : one result + decodeOne = none  (the refutation)
grep -c 'FirstResult' Codec/DecodeOne.lean      -> 0
```

## 1. State the predicate, and pin it against the known counterexample (blocking)

- [x] 1.1 Add `Codec.FirstResult d := ∀ a i, decodeOne d a i = (decodeArray d a i).head?`
      to `Codec/DecodeOne.lean`, with `design.md` D1's reasoning in its docstring:
      total (no non-emptiness hypothesis), and **strictly stronger** than the obvious
      "succeeds when non-empty" form, which cannot identify _which_ result the `seq` case
      committed to and so makes the induction collapse.
- [x] 1.2 **Before** any distribution lemma: prove the predicate is **false** of the
      landed counterexample — `¬ FirstResult (seq (alt (pure 0) byte) (satisfy evalIsOne))`
      — reusing `decodeOne_not_complete_of_functional_aligned`'s two halves. If this does
      not close, the predicate is the wrong gate and §2 must not start.
- [x] 1.3 Prove the bridge that makes the predicate usable as completeness:
      `FirstResult d → decodeArray d a i ≠ [] → ∃ x c, decodeOne d a i = some (x, c)`.
      This is a corollary of 1.1's definition, not a second law (`design.md` D3).
- [x] 1.4 `#print axioms` on 1.2 and 1.3; both `[propext, Quot.sound]`-only.

## 2. Distribution over the constructors

- [x] 2.1 Leaves: `FirstResult Codec.byte`, `Codec.empty`, `Codec.pure x`,
      `Codec.satisfy p` — one `by_cases` on the cursor bound each; `empty`/`pure` by
      `simp`.
- [x] 2.2 `iso`: needs `FirstResult d` plus the `filterMap`-of-`apply` shape. The
      obligation is `head?` of a `filterMap` under a `some` on the head — decide whether
      `Iso`'s law is enough or whether `apply`'s partiality needs its own hypothesis, and
      **record which**.
- [x] 2.3 `alt`: **both** branches (`design.md` D2). Measured in `scratch/design2.lean`
      that `d₁` alone fails, because the empty branch falls through to `decodeOne d₂`
      while `head? (d₁ ++ d₂)` is `d₂`'s head.
- [x] 2.4 `seq`: `FirstResult d₁` gives the cursor `c₁`; `FirstResult d₂` gives the result
      at that cursor. The new obligation is `head?` of the `flatMap` in `decodeArray`'s
      `seq` case — a `List` lemma, and the one genuinely new list work here.
- [x] 2.5 `#print axioms` on every lemma in §2: `[propext, Quot.sound]`-only.

## 3. The laws the predicate buys

- [x] 3.1 Agreement: under `FirstResult d`, the committed decoder **equals** the
      backtracking decoder's head at every cursor — the equality is 1.1's definition
      restated as a use of the hypothesis, so land it as the corollary chain: `1.3` plus
      the uniqueness composition.
- [x] 3.2 Composition with uniqueness: under `FirstResult d` **and**
      `Functional d ∧ RelAligned (Rel d)`, `decodeOne` returns _the_ unique result
      whenever `decodeArray` is non-empty. State the hypotheses in `design.md` D3's order
      and say in the docstring that `FirstResult` is the half uniqueness does not supply —
      citing the landed refutation.
- [x] 3.3 A non-vacuity instance: build `FirstResult` for a small composite from its
      leaves (e.g. `seq byte byte`, or `alt byte byte`) so the distribution lemmas are
      demonstrably usable for a composite, not only for leaves.
- [x] 3.4 `#print axioms` on 3.1–3.3.

## 4. Gate, record, and re-derive

- [x] 4.1 Regenerate `Axioms.lean` (`scripts/gen-axioms.lean`); pin every new law; expect
      `expectedPub`/`expectedGated`/`expectedDefs`/`expectedMentioned` and the footprint
      counts to move, and re-derive each from the gate's own output — never from this file.
- [x] 4.2 Update `Codec/DecodeOne.lean`'s header: drop "the correct gate has to distribute
      … that is stated in the module, not built", replace with a pointer to the predicate
      and the distribution lemmas now that they exist. Keep the refutation's paragraph
      verbatim — it is the reason the gate has this shape.
- [x] 4.3 Update `README.md`'s `Codec/DecodeOne.lean` row: completeness stays **refuted**;
      add that the gated surface now has a law under `FirstResult`. Regenerate the quoted
      gate block with `scripts/gen-readme-gate.sh --write`.
- [x] 4.4 Mutation-test `FirstResult`: weaken one distribution lemma (e.g. drop `d₂`'s
      hypothesis from `alt`) and confirm the build fails **naming it**, then restore.
      A new gate that has not been mutated is not a gate.
- [x] 4.5 Full check set green: `lake build`; `checks.{formatting,gate-lines,values,
  reviews,weaknesses,openspec,mirror}`; `openspec validate --all`.

---

## Landed — 2026-11-21

All 18 tasks complete (`openspec list --json` agrees). Gate: **`447 = 365 + 82`** theorems, defs `143 = 118 + 25`.

**Two corrections to this plan, both found by the compiler, both recorded in the module:**

1. **`FirstResult` (this plan's §1 predicate) does not distribute over `seq`.** The proof
   of 2.4 got stuck, and the stuck goal was a true statement rather than a tactic problem:
   `alt (pure 0) byte` and `satisfy evalIsOne` each satisfy `FirstResult`, yet their `seq`
   fails it (the landed counterexample). `head?`-agreement never mentions `d₁`'s _other_
   results, which is exactly what decides whether the commitment is safe. The predicate
   that works is **`TotalFirst`** — at most one result per cursor **and** the commitment
   returns it. `FirstResult` stays in the tree as the weaker predicate `TotalFirst` implies,
   with `not_firstResult_counterexample` pinning the refutation, because that refutation is
   what forced the stronger form.
2. **`totalFirst_alt` needs a disjointness hypothesis** this plan did not anticipate: "one
   of the two lists is empty" at every cursor. Without it the union genuinely can have two
   results. Stated as an explicit argument rather than folded into the predicate.

**Mutation-tested (4.4):** weakening `totalFirst_seq`'s `h₁ : TotalFirst d₁` to `True`
fails the build naming `totalFirst_seq`. Restored.
