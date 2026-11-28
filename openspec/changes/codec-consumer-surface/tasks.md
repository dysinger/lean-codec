# Tasks — `codec-consumer-surface`

**This change adds proofs, so the gate discipline is complete:** every new public
declaration needs its `#guard_msgs` footprint block **and** its
`gatedNames`/`definitionSurfaceAllowlist` entry **in the same commit**. The constants
`expectedPub`/`expectedDefs` (codec) and `764`/`187` (basen) **will** move — that is
expected, and it is the opposite of `docs-truth-closure`'s invariant.

**Land `docs-truth-closure` first.** It makes each header arm read its own prose; this
change then moves the numbers with a check watching them.

**Every new law is `#print axioms`-checked and must be `[propext, Quot.sound]`-only.**
`choiceConsumesByte` was measured clean by the reviewer; re-measure, do not trust it.

Two repositories. Codec edits in `lean-codec`, basen edits in `../lean-basen`; the spec
delta and this change live in `lean-codec`. Commit per section.

---

## 1. `codec`: make the correct decoder reachable

- [ ] 1.1 Add `choiceConsumesByte` to `Codec/Combinators.lean` beside `Rel_choice`,
      as a structural recursion over `choice`'s own definition. Verify: it compiles,
      `#print axioms` is `[propext, Quot.sound]`-only, and `decodeWholeOne` applies to a
      `choice`-built codec that previously needed a hand-written witness.
- [ ] 1.2 Add `manyUpTo_consumesByte_iff` (or the pair `…_of_one_le` / `…_false_at_zero`)
      stating that the fact is false at `n = 0` and true for `1 ≤ n`. Verify: the
      `n = 0` arm is a theorem, not a comment.
- [ ] 1.3 Record at `optional`/`maybe` that no `ConsumesByte` holds, as a `¬` theorem or
      a docstring plus a `#guard_msgs`-checked absence. Verify: a consumer reading the
      declaration learns the bound without compiling.
- [ ] 1.4 Extend `README.md:1548`'s primary-combinator table with `choice` and the two
      negatives, and mutation-test the completeness claim if one is asserted. Verify: the
      table is exhaustive over the library's own combinators or says which are absent.
- [ ] 1.5 Pin 1.1–1.3 (blocks + `gatedNames`) and re-derive the gate constants. Verify:
      `lake build` green; delete one `gatedNames` entry and confirm it fails naming it.

## 2. `codec`: the roundtrip at the wired surface

- [ ] 2.1 Add `decodeWholeOne_encodeWhole` to `Codec/Packed.lean` — the law
      `Bench.lean:869` checks at run time, as a theorem. Verify: `#print axioms` clean;
      it is the composition of the three existing theorems, not a new argument.
- [ ] 2.2 Add its `Bytes` twin (`decodeWholeOneBytes_encodeWholeBytes` or the naming the
      module's conventions dictate). Verify: clean; the two share one proof body.
- [ ] 2.3 Add `decodeWholeOneBytes_spec` naming the `Bytes`↔`Array` link (`UX-16`), then
      **delete** the README paragraph that documents the gap rather than the theorem.
      Verify: the paragraph is gone; `grep` finds no remaining claim of a missing link.
- [ ] 2.4 Prove the reviewer's `UX-7` counterexample fails the new law: a `choice` whose
      `Iso` renders one of two arities must violate `decodeWholeOne_encodeWhole`. Verify:
      written as a probe in `scratch/`, it fails — recording that the law has teeth.
- [ ] 2.5 Pin 2.1–2.3 and re-derive the constants. Verify: green.

## 3. `codec`: two constructors and a docstring

- [ ] 3.1 Add `Iso.ofPartial` to `Codec/Iso.lean` (three lines, one law), for a forward
      function whose inverse exists only on the image. Verify: `[propext, Quot.sound]`-only;
      a leaf that needed `ofTotal`'s two round trips now needs one law.
- [ ] 3.2 Correct `README.md`'s claim that `ofTotal` covers the partial case
      (`UX-10`), and state `ofPartial` beside it. Verify: the claim matches the measured
      type.
- [ ] 3.3 Rewrite `Codec.lean`'s module docstring: name **one** entry point
      (`decodeWholeOneBytes`/`encodeWhole`) with a three-line example, before the module
      list. Verify: `import Codec` shows a startable path; the module list follows it.
- [ ] 3.4 Pin 3.1 and re-derive the constants. Verify: green.

## 4. `basen`: the numeral reader a grammar needs

- [ ] 4.1 Decide the home for the new reader (design's Open Question):
      `RadixCodec.lean` or a new `BaseN/Numeral/Reader.lean`. Record the decision and
      the line count that justified it.
- [ ] 4.2 Add `readNumeralDigits b hi ds` — 1..`hi` digits, alphabet-only, no
      canonicality rule — with the `some`-form contract. Verify: `readNumeralDigits 16 4
    "0007" = some 7`; `… 10 1 "0" = some 0`; `… 10 3 "256" = some 256` (no value bound).
- [ ] 4.3 Add `readNumeralNat b hi n ds` with an inclusive value bound, returning
      `Option (Fin (n+1))`. Verify: `"255"` yields `some`, `"256"` rejects on the bound,
      `"010"` rejects on canonicality.
- [ ] 4.4 Restate `numeralText` as `readNumeralDigits` filtered by `isReduced` (or the
      renamed predicate, §5), keeping its laws. Verify: all existing `numeralText` laws
      still hold under the restatement; the `some`-form contract is unchanged.
- [ ] 4.5 Document at `numeralText` that its canonicality is a **decimal** convention and
      not a property of numerals, naming `readNumeralDigits` as the wire reader. Verify:
      the docstring says so, and the spec scenario "The canonical reader's scope is stated
      at its declaration" is satisfied.
- [ ] 4.6 Pin 4.2–4.4 and re-derive the constants. Verify: green, with the gate's
      block count and def count both moving and both asserted (`docs-truth-closure` §3).

## 5. `basen`: the leaf-law theorems, and the names

- [ ] 5.1 Add `isDigitsOnly_ofNat` and `eq_ofNat_of_toNat` to `RadixCodec.lean` — the two
      theorems that make a numeral `Iso.law` provable. Verify: `[propext, Quot.sound]`-only;
      write the consumer's `Iso.law` in `scratch/` and confirm it closes **using only
      library theorems**.
- [ ] 5.2 Rename `isCanonical` → `isReduced`, `isDigitsOnly` → `isNumeralSpelling`,
      `numeralText` → `readNumeral`, each with the old name kept as a `def` alias. Verify:
      the alias resolves; no existing law changes statement; `#check @isCanonical` still
      works.
- [ ] 5.3 Record the aliases' removal condition in the docstring (the first `basen` rev no
      consumer pins). Verify: the condition is stated, not "eventually".
- [ ] 5.4 Pin 5.1 and re-derive. Verify: green; the def count moves and is asserted.

## 6. Integration

- [ ] 6.1 Full recipe in both repos. Verify: `lake build` green in each with the gate lines
      quoted; `openspec validate --all`; `nix build .#checks.aarch64-darwin.formatting`.
- [ ] 6.2 Re-write the `lean-ip` probes from `openspec/reviews/api-consumer-fit.md`'s
      appendix against the new surface and **count the glue again**. Verify: the glue is
      near zero, and the number is recorded here. If it is not, the change is not done.
- [ ] 6.3 Sync the delta, re-run the scenario diff, archive per the workflow.

---

## Findings this change closes

| id             | what                                                                               | task                                                     |
| -------------- | ---------------------------------------------------------------------------------- | -------------------------------------------------------- |
| `UX-5`         | `ConsumesByte (choice ps)` absent, so the correct decoder is unreachable           | 1.1–1.4                                                  |
| `UX-7`/`UX-16` | no roundtrip law at the wired surface; the gap is documented, not closed           | 2.1–2.4                                                  |
| `UX-4`         | the inverse of `toNat` is not exported; a numeral `Iso.law` is unprovable          | 5.1                                                      |
| `UX-3`         | `numeralText` imposes decimal canonicality on every radix; `"0007"` rejected at 16 | 4.2–4.5                                                  |
| `UX-10`        | `Iso.ofTotal` needs two round trips, so it does not cover the leaf it advertises   | 3.1–3.2                                                  |
| `UX-2`         | `isCanonical` means the opposite of what it reads like                             | 5.2–5.3                                                  |
| `UX-14`        | no entry point in `Codec.lean`'s docstring                                         | 3.3                                                      |
| `GC-S2`        | `RunThenTail.arity` constrained by no law                                          | deferred: `basen` instance-ties change                   |
| `GC-S3`        | `numeralText` has no consumer                                                      | 4.5, 6.2 — the consumer arrives with `readNumeralDigits` |
| `UX-15`        | `decodeFullArray`/`decodeOne` are live traps                                       | 3.3 (named), `UX-6`'s rename deferred with `UX-8`        |

## Explicitly deferred, with the reason

- **`UX-8` — failure is a bare `Option`, so no diagnostic can be built.** A new _shape_
  of API (`Except` with a cursor, plus an agreement law with the `Option` form). Deserves
  its own design; not a missing entry.
- **`UX-6` — two decoders both named `decode…`.** The rename is a breaking change to a
  public name and belongs with `UX-8`'s design, which will introduce the naming
  convention once rather than twice.
- **`UX-9` — the pre-pass's read side does not compose with its write side.** This needs
  a `Normalizer`-shaped design decision in `codec`, not a `basen` entry.
- **`UX-17` — three things on the wrong side of the two-repo split.** Moves files across
  the seam; a separate change with its own migration plan.
