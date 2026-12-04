# Proposal — `codec-consumer-surface`

## Why

Five reviewers audited both repositories on 2026-11-27. The `api-consumer-fit`
reviewer did the only thing that settles an interface question: **it sat down as
`lean-ip` and tried to write the codecs.** The result is the sharpest finding in the
audit:

> Of the ~250 lines `lean-ip` would need, **~190 are glue** for roughly **six
> definitions that are missing from the library**, not format-specific work.

Measured, one probe at a time:

| missing                                                          | cost to every consumer                                                                                                                                                                                       |
| ---------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| `choiceConsumesByte`                                             | **the correct whole-input decoder is unreachable for the most natural IP description** (`choice [d₁, d₂, d₃]`). The _wrong_ decoder needs no such proof, so the API makes the incorrect choice the easy one. |
| `decodeWholeOne_encodeWhole`                                     | **there is no roundtrip law at the surface a consumer actually runs**, so a broken codec fails silently. The reviewer's own bug was caught only by an `#eval` returning `none`.                              |
| `isDigitsOnly_ofNat`, `eq_ofNat_of_toNat`                        | every numeral `Iso.law` in `lean-ip`, `lean-text` and varint is unprovable from what the library states, though every ingredient exists.                                                                     |
| `readNumeralDigits` / `readNumeralNat`                           | `numeralText` **rejects `"0007"` at radix 16** — a legal IPv6 group — because it imposes a _decimal_ canonicality rule on every radix. The reader built for text parsers is unusable by the text parser.     |
| `Iso.ofPartial`                                                  | every consumer leaf carries a case split `Iso.ofTotal` does not remove, while the README's own table says it does.                                                                                           |
| `ConsumesByte` for `manyUpTo`/`optional` (a stated precondition) | the two combinators a grammar reaches for next have no productivity story at all.                                                                                                                            |

**Why the wrong decoder is the reachable one.** `decodeWholeOne` and `decodeWhole` are
the only decoders that are proved and do not take `head?` of a candidate list; both
require a `ConsumesByte` witness. `choice` has no witness theorem, `decodeFullArray`
and `decodeOne` need none — and both are traps (`decodeFullArray` commits to the head;
`decodeOne`'s completeness is refuted). **The path that requires a proof is the correct
one, and the path that requires none is wrong.** A consumer optimising for "what
compiles" picks wrong.

**Why now, and why not in `lean-ip`.** If this lands first, `lean-ip` is a grammar plus
a conformance proof. If it does not, `lean-ip` re-derives these in `Ipv4.lean`,
`Ipv6.lean` and `Port.lean` — each time by the same route the reviewer had to find by
compile cycles — and **none of it is in the axiom gate**, which is how the "a check is
only as good as what enters it" class gains a layer one level downstream of where nine
review rounds have been looking.

## What Changes

- **`choiceConsumesByte`** in `Codec/Combinators.lean` beside `Rel_choice` — twelve
  lines, a direct recursion over `choice`'s own definition. Plus the two _negative_
  facts as theorems: `ConsumesByte (manyUpTo 0 p)` is false and `ConsumesByte
(optional p)` is false, each with the precondition that makes the positive version
  true (`1 ≤ n` for `manyUpTo`).
- **`decodeWholeOne_encodeWhole`** and its `Bytes` twin in `Codec/Packed.lean` — the
  law `Bench.lean:869` already checks at run time, as a theorem.
- **`decodeWholeOneBytes_spec`** — names the `Bytes`↔`Array` link, which lets a README
  paragraph be deleted rather than documented.
- **`isDigitsOnly_ofNat`** and **`eq_ofNat_of_toNat`** in `BaseN/RadixCodec.lean` — the
  two theorems that make a numeral `Iso.law` provable, ~12 lines.
- **`readNumeralDigits` / `readNumeralNat`** — the arity-parameterised reader with no
  canonicality rule, which is what every wire grammar (`hexdig`, `dec-octet`, DNS
  labels, `\uXXXX`) actually wants. `numeralText` becomes `readNumeralDigits` filtered
  by `isReduced`, and its docstring states that its canonicality is a _decimal_ rule.
- **`Iso.ofPartial`** in `Codec/Iso.lean` — three lines and one law.
- **A "start here"** in `Codec.lean`'s module docstring: one entry point, not a list of
  seven modules.
- **A path for a case-insensitive sub-field** (`UX-9`, decided by measurement): the
  byte-wise `upperByte` normaliser moves into `codec`, `Iso.fieldNormal` gives a
  fixed-width field its own normal form, `Codec.mapInput` is offered beside it scoped
  honestly to a wholly case-insensitive language, and `Normal.lean` states the per-field
  use it already licenses. **The reviewer's proposed `Codec.mapInput` alone is refused as
  the fix**, and the three `decide`-closed reasons are in
  `openspec/reviews/UX-9-DECISION.md`: it is provable, but it widens the accepted _value_
  set and normalises every `seq` branch, so it is not case-insensitivity.

**Naming, decided here and not deferred:** `isCanonical` means the **opposite** of what
it reads like (`isCanonical 10 "007" = false` — a canonical form is a _fixed point_, so
`"007"` reaches it rather than being it). It is renamed to **`isReduced`**, with
`isCanonical` kept as a deprecated alias for one release. `numeralText` becomes
**`readNumeral`**, and a new **`isNumeralSpelling`** names the lax predicate. Aliases
mean no consumer breaks and no future session is misled.

**Not changed:** no `Codec` constructor, no existing law's statement, no `Base` enum,
no dispatcher on a radix index. Every addition is beside what exists.

## Capabilities

### New Capabilities

None.

### Modified Capabilities

- `codec`: three requirements MODIFIED — "Nondeterministic (backtracking) decoding"
  (a `choice` value must be decodable whole-input), "Invertibility by construction"
  (the roundtrip holds at the wired surface, not only at `decode`), and "Composition is
  inverse-preserving" — plus three ADDED (`ConsumesByte` is derivable for every
  combinator a grammar composes, `A leaf's law is provable from what the library
states`, and `A sub-field is normalised at the field, not at the buffer`).
- `basen`: two requirements MODIFIED ("A numeral denotes a number" gains the
  arity-parameterised reader; "A number is its canonical numeral…" is renamed on the
  predicate and separated from the wire reader) and one ADDED.

## Impact

- **Code:** `lean-codec` — `Codec/Combinators.lean`, `Codec/Packed.lean`,
  `Codec/Iso.lean`, `Codec.lean`, `Axioms.lean` (pins), `README.md` (the "three
  primitives" table gains a fourth). `lean-basen` — `BaseN/RadixCodec.lean`,
  `BaseN.lean`, `Axioms.lean`.
- **Gate:** every new declaration needs its `#guard_msgs` block **and** its
  `gatedNames`/`definitionSurfaceAllowlist` entry in the same commit. This change
  **does** move the constants — that is expected and is the opposite of
  `docs-truth-closure`'s invariant.
- **Aliases:** the two renames keep the old name exported, so the change is
  source-compatible and the alias is a `def`, not a second theorem.
- **Ordering:** this change and `docs-truth-closure` both edit `Axioms.lean` but touch
  disjoint arms. **Land `docs-truth-closure` first** — it makes the header arm read the
  prose, and this change then moves the numbers with a check watching.
