# Spec Delta — codec

## ADDED Requirements

### Requirement: `ConsumesByte` is derivable for every combinator a grammar composes

For every combinator whose result a caller may want to decode **whole-input**, the
library SHALL provide a theorem deriving `ConsumesByte` from the components'
witnesses, or SHALL state that no such witness exists and why.

`decodeWholeOne` and `decodeWhole` are the only whole-input decoders that are proved
and do not commit to one of several candidates. Both take a `ConsumesByte` witness.
`choice` had **no** such theorem, so the natural alternation description of an IPv4
octet, an IPv6 group or a UTF-8 lead class was **undecodable whole-input by the correct
decoder** — while `decodeFullArray`, which needs no witness, accepts it and commits to
the first candidate. The library therefore made the incorrect path the compilable one.

A combinator for which the positive fact is **false** SHALL state the counterexample and
the precondition that repairs it, so a caller learns the bound from the library rather
than from a failed proof.

#### Scenario: An alternation is decodable whole-input

- **WHEN** a consumer builds `choice [d₁, d₂, d₃]` from components that each consume a
  byte
- **THEN** `choiceConsumesByte` supplies `ConsumesByte (choice [d₁, d₂, d₃])`, so
  `decodeWholeOne` applies, and no hand-written witness is needed. The witness is a
  direct recursion over `choice`'s own definition, `[propext, Quot.sound]`-only.

#### Scenario: A bounded repetition's witness has a lower bound, stated

- **WHEN** a consumer asks for `ConsumesByte (manyUpTo n p)`
- **THEN** the library states that the fact is **false at `n = 0`** (the `count 0` arm
  consumes nothing) and true for `1 ≤ n`, as a theorem carrying that hypothesis. A
  caller who assumes the witness without the bound gets a false statement, not a
  missing library, and the library says so.

#### Scenario: A combinator with no witness says so

- **WHEN** a combinator's result may consume nothing (`optional`, `maybe`)
- **THEN** the library records, at the definition, that no `ConsumesByte` holds, so a
  consumer does not spend a session trying to prove one. An absence that is documented
  is a fact; an absence that is silent is a trap.

#### Scenario: The primitive table is complete

- **WHEN** the documentation lists the combinators that derive `ConsumesByte`
- **THEN** the list is exhaustive for the library's own combinators, or says which are
  deliberately absent and why. The table named `seqConsumesByte` and
  `isoConsumesByte` as if the set were complete while `choice` had none.

### Requirement: A leaf's law is provable from what the library states

The library SHALL state the laws a consumer needs to prove its **own** `Iso.law` from
the library's theorems alone — not merely supply the ingredients from which a
sufficiently patient consumer could derive them.

The measured case is the numeral: a consumer writing an `Iso` between a number and its
spelling needs "the spelling is a numeral and the fold reads `n`, therefore the spelling
is literally the canonical form of `n`". Every ingredient existed
(`trimFor_idem`, `fixed_eq_ofNat`, `natVal_inj_head`) and **the composed statement did
not**, so each consumer re-derived it — in a file that is not in the axiom gate.

#### Scenario: A numeral `Iso.law` closes from library theorems

- **WHEN** a consumer proves an `Iso.law` over `toNat`/`ofNat` at some radix
- **THEN** `isDigitsOnly_ofNat` and `eq_ofNat_of_toNat` are available and the law closes
  by rewriting with them, without the consumer proving anything about `trimFor`'s
  internals.

#### Scenario: `Iso.ofPartial` covers a leaf whose inverse exists on its image

- **WHEN** a consumer has `f : α → β` and an inverse defined only on `f`'s image
- **THEN** `Iso.ofPartial` constructs the `Iso` with one law, so the leaf does not carry
  a case split that `Iso.ofTotal` (which requires two round trips) does not remove.

## MODIFIED Requirements

### Requirement: Nondeterministic (backtracking) decoding

A `Codec` value SHALL denote **every** parse of an input, not one chosen parse:
`decode d s` returns a list, and a description that can succeed in several ways returns
all of them. A consumer that wants the single committed answer SHALL have a decoder for
that, and SHALL **not** get it by taking the head of the list.

**The library SHALL make the distinction reachable at the type level.** Two decoders
that both begin `decode` and disagree on the same input SHALL NOT both be presented as
the answer to "decode this whole input"; where one of them is a trap, the trap SHALL be
in its **name or its type**, not in a paragraph of a long README.

#### Scenario: Choice enumerates every branch

- **WHEN** `decode (d₁ | d₂) s` is evaluated
- **THEN** the result is the concatenation of `decode d₁ s` and `decode d₂ s` —
  every `(value, remainder)` pair from either branch, including duplicate values.

#### Scenario: The remaining buffer is length-indexed

- **WHEN** `decode c (s : Bytes n)` returns a `(value, remainder)` pair
- **THEN** `remainder : Bytes m` for a `m ≤ n` witnessed at the type, and the
  byte string is the single `Bytes` carrier — no separate `List` spec and no
  opaque run-model slab.

#### Scenario: A Layer-2 fast path does not displace the `Bytes n` substrate

- **WHEN** a distinct-named Layer-2 surface (e.g. `commitRemainder`, `decodeArrayFast`) carries data
  on `Array UInt8`/`ByteArray`
- **THEN** it is documented as proved (or definitionally) equal to `Bytes n`, never named
  `decode`/`encode`, and the `Bytes n` spec substrate remains the single denotation carrier; `decode`
  itself is unchanged.

#### Scenario: A description that can succeed twice yields both parses

- **WHEN** a description is `choice [count 1 byte, count 2 byte]` applied to a two-byte
  input
- **THEN** `decode` returns both parses, in `choice`'s order, and neither is silently
  discarded.

#### Scenario: The committed decoder and the list-taking decoder are distinguishable

- **WHEN** a consumer needs one answer for a whole input
- **THEN** `decodeWholeOne` is the proved one-answer decoder and requires a
  `ConsumesByte` witness; `decodeFullArray` is the head-committing one and is named so
  that its commitment is visible where it is chosen, not only in documentation.

#### Scenario: A trap is reachable only through a name that says so

- **WHEN** a consumer browses the decoder family
- **THEN** no name in it advertises the head-committing behaviour as the plain meaning
  of "decode", and the docstring states the commitment at the declaration.

### Requirement: Invertibility by construction

Every `Codec` SHALL be invertible, and the **roundtrip SHALL be stated at the surface a
consumer runs**, not only at the interpreter's internal pair.

`Codec.roundtrip` is stated over `decode`/`encode`; a consumer runs
`decodeWholeOneBytes`/`encodeWhole`. Composing the three existing theorems _should_
give the consumer's law, and there was **no** theorem stating it — the bench checked it
at run time, which is evidence and not a theorem, and lives outside `Codec/`.
A consumer's only feedback about a wrong codec was an `#eval` that returned `none`.

#### Scenario: An Iso carries its inverse law

- **WHEN** a value of type `Iso α β` is constructed
- **THEN** it MUST include a proof of the inverse law; there is no way to build
  an `Iso` without it.

#### Scenario: Encoding then decoding at the wired surface returns the value

- **WHEN** `encodeWhole d x = some a` for a `Codec d` with its `ConsumesByte` witness
- **THEN** `decodeWholeOne d h a = some x` follows from `decodeWholeOne_encodeWhole`,
  and the `Bytes n` twin states the same for `decodeWholeOneBytes`/the `Bytes` encoder.

#### Scenario: A broken codec fails a theorem, not just an eval

- **WHEN** a consumer's `Iso` renders only one of two arities in a `choice`
- **THEN** that codec violates `decodeWholeOne_encodeWhole`, so the failure is a proof
  obligation at the call site rather than a `none` discovered at run time.

#### Scenario: The `Bytes` link is named, not documented

- **WHEN** a consumer needs the relation between the `Array`-carrying and
  `Bytes`-carrying whole-input entry points
- **THEN** `decodeWholeOneBytes_spec` states it, so the relation is a theorem the
  consumer cites rather than a paragraph in the README.

### Requirement: Composition is inverse-preserving

Composition of invertible descriptions SHALL be invertible, and the derivation SHALL
extend to the combinators added since, including alternation and bounded repetition.

**Where a combinator's inverse-preserving status depends on a hypothesis, the library
SHALL state the hypothesis**, because a consumer that leaves it off has an unprovable
composition rather than a false one, and the difference is invisible without the
statement.

#### Scenario: Composition preserves the roundtrip

- **WHEN** two codecs `c₁`, `c₂` are composed with `*`
- **THEN** `encode (c₁ * c₂) (x₁, x₂)` roundtrips through `decode` to
  `((x₁, x₂), [])` whenever each component roundtrips.

#### Scenario: An alternation composes and remains invertible

- **WHEN** each branch of a `choice` is invertible
- **THEN** the composition is invertible and `choiceConsumesByte` supplies the witness
  its whole-input decoder needs, so composition and whole-input decoding agree.

#### Scenario: A bounded repetition states its lower bound

- **WHEN** a composition uses `manyUpTo n p`
- **THEN** the library's stated precondition (`1 ≤ n`) is available where the
  composition is assembled, so a consumer cannot assemble a composition whose witness
  does not exist.

#### Scenario: An existing law's statement is unchanged

- **WHEN** a consumer upgrades to this library version
- **THEN** no existing theorem's statement has changed; every addition is a new
  declaration beside the old ones, and the two renames keep their previous names as
  aliases.
