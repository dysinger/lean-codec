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

A combinator for which the positive fact is **false** SHALL state the counterexample, so
a caller learns the bound from the library rather than from a failed proof. Where **no**
`n` repairs it, the library SHALL say that too: a false statement with a missing
hypothesis and a false statement with no repair are different facts, and only the first
has a precondition to state.

#### Scenario: An alternation is decodable whole-input

- **WHEN** a consumer builds `choice [d₁, d₂, d₃]` from components that each consume a
  byte
- **THEN** `choiceConsumesByte` supplies `ConsumesByte (choice [d₁, d₂, d₃])`, so
  `decodeWholeOne` applies, and no hand-written witness is needed. The witness is a
  direct recursion over `choice`'s own definition, `[propext, Quot.sound]`-only.

#### Scenario: A bounded repetition has no witness at any bound

- **WHEN** a consumer asks for `ConsumesByte (manyUpTo n p)`
- **THEN** the library states that the fact is **false at every `n`**, as a theorem
  (`¬ ConsumesByte (manyUpTo n p)`, no hypothesis). `manyUpTo n p` is
  `choice ((List.range (n + 1)).map (fun k => count k p))`, and `List.range (n + 1)`
  starts at `0` for every `n`, so `count 0 p` — which decodes the empty list **in
  place** — is a member of the `choice` at every `n`. There is therefore **no** `1 ≤ n`
  boundary: the `count 0` arm is present at every bound, and a caller who assumes a
  witness without checking gets a false statement, not a missing library. A caller
  needing a whole-input bounded repetition uses `count n p` (which does consume, for
  `1 ≤ n`) or the run values.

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

### Requirement: A sub-field is normalised at the field, not at the buffer

Where a description parses a **mixed** grammar — a field whose case is information-free
beside a field whose case is data — the case-insensitive field SHALL be read through a
normal form **at its own type**, and the library SHALL supply the constructor for that.

The measured defect is that it supplied neither the constructor nor the statement.
`Codec.decodeNormal` takes a `Normalizer S norm` and an `Iso α (Normal S norm)` over the
**whole input** `S`, so it applies to a buffer and not to a suffix of one. A hex group
inside an address is exactly such a suffix, and the workaround a consumer had to write was
a hand-rolled byte map at the boundary — a `basen`-internal function with no `codec`
equivalent.

**A `Codec`-level input lift is not the answer, and that is measured rather than judged.**
Lifting a byte map inside a description is provable (its roundtrip holds for `satisfy`),
but it **widens the accepted value set**: the lifted codec yields the raw byte as a
_value_, which the strict codec cannot encode and which no law relates to it. Over a `seq`
it also normalises **every** branch, including the one where case is data. So an input
lift is a different codec, and is offered only for a wholly case-insensitive language,
with the distinction stated at the declaration.

#### Scenario: A case-insensitive field inside a mixed grammar

- **WHEN** a consumer builds an alternation or a sequence in which one field is a hex
  group and another is a case-sensitive literal
- **THEN** the hex field is an `Iso` over `Normal (Bytes k) upper` for its own fixed width
  `k`, the literal field is read with `satisfy` directly, and the consumer writes no
  byte-mapping helper.

#### Scenario: A fixed-width field preserves length by construction

- **WHEN** the field's carrier is `Bytes k`
- **THEN** the normaliser is `Bytes k → Bytes k`, so the quotient is well formed without a
  separate length obligation — the case the normal-form layer already calls sound.

#### Scenario: An input lift is scoped to a wholly case-insensitive language

- **WHEN** a consumer uses `Codec.mapInput`
- **THEN** its docstring states that it changes the accepted **value** set and names the
  field-level constructor as the tool for a sub-field, because the difference is measured:
  the lifted codec accepts a value the strict one cannot encode.

#### Scenario: The byte-wise normaliser is available in core

- **WHEN** a consumer needs an uppercase normaliser
- **THEN** `upperByte`/`upperBytes` are a `codec` value with their idempotence proved, not
  a `basen`-internal function, so a `codec` consumer can build the field-level `Iso` at all.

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
`encodeWhole`, and then one of the whole-input decoders. Composing the existing
theorems _should_ give the consumer's law, and there was **no** theorem stating it —
the bench checked it at run time, which is evidence and not a theorem, and lives
outside `Codec/`. A consumer's only feedback about a wrong codec was an `#eval` that
returned `none`.

**The law SHALL be stated in the paper's shape, not in a singleton shape.**
`PAPER.md`'s `parse` is `[x | (x, "") ← p s]` — the list of **all** full-consumption
results — and `decodeFullArrayRoot`'s own docstring records that it "searches, it does
not commit". So the committed single-value decoder is a _view_ of the specification,
not the specification; a law stated only at that view imports a uniqueness hypothesis
the paper never has.

**Corrected 2026-12-01 (measured, not argued).** An earlier revision of this
delta — and of `design.md` D2, and of task 2.1 — asked for
`decodeWholeOne_encodeWhole` **unconditionally**. That statement is not a composition
of existing theorems: `decodeWholeOne d h a = some x` reduces through
`decodeWholeOne_eq` to `decodeFull d h a.size (arrayToBytes a) = some [x]`, and
pinning `decodeFull`'s returned list to a _given_ full-consumption result **is**
`decodeFull_spec`'s second direction, which hypothesis-checks full-consumption
uniqueness (`Codec/Decode.lean`, the `decodeFull`/`decodeRepeat` section). The
hypothesis-free statement is the membership one, and it is the paper's.

#### Scenario: An Iso carries its inverse law

- **WHEN** a value of type `Iso α β` is constructed
- **THEN** it MUST include a proof of the inverse law; there is no way to build
  an `Iso` without it.

#### Scenario: Encoding then decoding at the wired surface returns the value

- **WHEN** `encodeWhole d x = some a`
- **THEN** `Rel d x (arrayToBytes a)` holds — the encoded value is among the results
  the specification decodes the encoded bytes to — and the theorem is
  `Rel_of_encodeWhole`, stated with **no** hypothesis beyond the equation.
- **AND** the `Bytes n` twin states the same for `encodeWholeBytes`'s output.

#### Scenario: The committing decoder's result, where it is used, is named with its cost

- **WHEN** a consumer runs `decodeWholeOne`/`decodeWhole`, the committed views of the
  specification rather than the specification
- **THEN** the singleton form of the roundtrip is stated with the uniqueness hypothesis
  that buys it, and that hypothesis is named in the statement rather than assumed, so
  a caller without it cannot get a false law by citing the theorem.
- **AND** the theorem is `decodeWholeOne_encodeWhole_of_huniq` (with
  `decodeWholeOneBytes_encodeWholeBytes_of_huniq` its `Bytes` twin), and the hypothesis
  is **full-consumption uniqueness over lists** (`huniq`), not `Unambiguous d`: the
  latter is _strictly weaker_ and does not buy the statement (a codec can relate one
  value to a string and still admit two full-consumption lists to it).

#### Scenario: A broken codec fails a theorem, not just an eval

- **WHEN** a consumer's `Iso` renders only one of two arities in a `choice`
- **THEN** that codec violates the **committing view** of the roundtrip — the encoded
  value is _a_ full-consumption result but is not the one `decodeWholeOne` commits to,
  so the singleton law (`decodeWholeOne_encodeWhole_of_huniq`, and any unconditional
  form of it) fails at the call site rather than being discovered as a `none` at run
  time — **and it does NOT violate `Rel_of_encodeWhole`**: measured
  (`scratch/s25-probe.lean`), the encoded value _is_ among the results the bytes decode
  to. The membership law cannot be violated by any codec, because it is `encode_rel`
  read through `encodeWhole_eq`.

That distinction is the point of stating the law twice: the hypothesis-free membership
law is what every codec satisfies and what the paper states; the committing view is
what a consumer runs and what a wrong `Iso` breaks, which is why it carries its
uniqueness cost at the declaration.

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

#### Scenario: A bounded repetition states that no witness exists

- **WHEN** a composition reaches for `manyUpTo n p`
- **THEN** the library states, at the definition and as a theorem, that **no** `n` gives
  a `ConsumesByte` witness — so a consumer learns at assembly time that a whole-input
  repetition needs `count n p` or a run value instead, rather than discovering it by
  attempting a proof that cannot close.

#### Scenario: An existing law's statement is unchanged

- **WHEN** a consumer upgrades to this library version
- **THEN** no existing theorem's statement has changed; every addition is a new
  declaration beside the old ones, and the two renames keep their previous names as
  aliases.
