# codec Specification

## Purpose

A verified, byte-exact, bidirectional description framework over bytes: one
description value gives both a decoder (bytes → value) and an encoder (value →
bytes) that are provably inverse.

## Requirements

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

### Requirement: Byte-exact roundtrip, unconditional

For every codec `c : Codec α` (with no `NoAlt` gate) and every value `x : α` in
`c`'s domain, encoding then decoding SHALL reproduce the value and consume
exactly the encoded bytes:

`encode c x = some ⟨n, s⟩ → (x, ⟨_, Bytes.empty⟩) ∈ decode c s`

(an empty remaining buffer `Bytes 0`, the length-indexed spelling of `[]`).
The laws SHALL hold **unconditionally** for every description (including `alt`),
in the presence of full backtracking; no prefix-disjointness or unambiguity
condition is required.

#### Scenario: Encode-then-decode returns the value

- **WHEN** `x` is in the codec's domain and `encode c x = some ⟨n, s⟩`
- **THEN** `(x, ⟨_, Bytes.empty⟩)` is among the results of `decode c s` — the
  value plus an empty remaining buffer.

#### Scenario: The laws hold over choice

- **WHEN** a description contains `alt` (backtracking union)
- **THEN** the bidirectional law `decode_spec` and the roundtrip `roundtrip`
  still hold for it; no prefix condition is imposed.

### Requirement: Lossless capture of allowable bytes

Any run of bytes a codec's predicate permits SHALL be captured as part of the
decoded value and re-emitted verbatim on encode; no byte SHALL be silently
discarded. Capture-and-re-emit SHALL be understood as the **identity normalizer**
(the degenerate case of the normal-form layer): the strict inverse law then holds
with no normalisation and no relaxation. A codec MAY instead model
**information-free variation** — presentation that carries no information, such as
the case of a hexadecimal digit — as a normal form, provided: the variation is
carried by a **total, idempotent, length-preserving** normalizer applied **outside**
the partial isomorphism; the encoder is proved to emit a **normal form** (so
decoding its own output still succeeds); and the encoder still emits exactly one
canonical spelling. Formatting is not semantic: an AST SHALL NOT be required to
carry presentation (whitespace-run length, leading zeros, case) in order to satisfy
this requirement.

#### Scenario: Optional bytes are preserved

- **WHEN** a description decodes a maximal run of bytes satisfying predicate `p`
  via repetition over a `subset p byte` step (denotation `relRepeat`, decoders
  `decodeRepeat`/`encodeRepeat`)
- **THEN** that exact run is part of the decoded value and is re-emitted byte-for-
  byte on encode.

#### Scenario: Capture-verbatim is the identity normalizer

- **WHEN** a codec captures a permitted run and re-emits it verbatim
- **THEN** its normalizer is the identity: no normalisation is applied and the
  strict inverse law holds with no relaxation, which is the degenerate case of the
  normal-form layer rather than an argument that no normal form can exist.

#### Scenario: A normalising decoder leaves the `Iso` strict

- **WHEN** a format accepts information-free variant spellings of the same value
  (e.g. case-insensitive hex digits)
- **THEN** the variants are absorbed by a total, idempotent, length-preserving
  `norm` composed before the `Iso`'s `unapply`; the `Iso` and its field-carried
  inverse law are unchanged; the encoder emits the one canonical spelling and is
  proved to emit a normal form; and no byte is discarded by the encoder.

#### Scenario: Presentation is not information

- **WHEN** a format's concrete syntax permits presentation choices that carry no
  information (case of a digit, amount of whitespace, number of leading zeros)
- **THEN** the specification does not require the decoded value to preserve them;
  preserving them is not a conformance obligation, and a codec that normalises them
  away satisfies this requirement provided the encoder's output is canonical and
  re-decodes to the same value.

### Requirement: Partial encoding

Encoding SHALL be partial: a codec returns no result for a value outside its
domain.

#### Scenario: Out-of-domain value

- **WHEN** `encode c x` is called with `x` outside `c`'s domain (e.g. `pure x₀`
  given `x ≠ x₀`, or `subset p` given `¬ p x`)
- **THEN** it returns `none`.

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

### Requirement: Unbounded repetition is a total denotation

Unbounded repetition (`many`, paper §3.4) SHALL be realized as a total
least-fixpoint denotation with three separate interpretations, **not** as a
finite description value:

- `relRepeat (Rel p)` — the denotational relation (total for every step `p`),
  now over the length-indexed `Bytes n`;
- `decodeRepeat p h` — the productive decoder, **structural on the input's
  length index `n`** (or on a cursor into it), taking `h : ConsumesByte p` (each
  step consumes ≥ 1 byte) as its totality witness, over `Bytes n`;
- `encodeRepeat p` — the total encoder, structural on the value list, returning
  a `Bytes n` whose length is the sum of the element encodes.

The same requirement SHALL hold for the full-consumption restriction
`decodeFull p h`, which SHALL also be structural on the length index (or a
cursor), not `WellFounded.fix` on a dependent `Sigma`.

**The recursion scheme is a specification obligation, not an implementation
detail.** A definition whose recursion descends through `WellFounded.fix` on a
`Sigma`/`InvImage.wf` measure does not compile to a loop, so the public decoder
SHALL NOT be defined that way when a structural formulation over the same carrier
exists. This is measured, not stylistic: `review.md` `R5.1` records a **588×**
gap at n=4096 between the shipped well-founded definition and a structural fold
over the same types, calling the same `decode`/`bdrop` and returning the same
`Option (List UInt8)`, with a bit-identical result. Any exception to the
structural requirement SHALL carry a recorded measurement justifying it.

**Decode and encode SHALL be made as close to hand-written C as is achievable, and their
measured cost SHALL be attributed to named causes.** Closeness to C is the **standing
goal of the work**: a codec earns its keep on a hot path, and "on a hot path" is judged
against C. **How close is close enough is a judgement call, not a threshold** — no ratio,
MiB/s figure, or "× off C" multiple SHALL be asserted as a gate, because a bar chosen by
the tooling is tuned to whatever is achievable and a bar chosen instead of a judgement is
the figure argued about in place of the work. A **named** cause is a priced trade or an
accepted decision, never a lost guarantee; a named-but-_unexplained_ cause is a
measurement question, not a failure.

A measured decode or encode cost SHALL name its dominant terms, at minimum
distinguishing (a) the memory access, (b) per-element allocation (a `List` result,
an `.attach`/`filterMap` candidate list), (c) the recursion/result shape, and
(d) scalar arithmetic — and SHALL state the measured floor of a hand-written
cursor loop over the same carrier, so the distance to what the language already
achieves is explicit rather than attributed to the language.

The reference for "C" SHALL be either a same-process `memcpy`-class bulk
operation **when the operation is itself bulk byte movement**, or a hand-written
C parser over the same bytes **when the operation is per-element**; the two SHALL
NOT be conflated, and a per-element codec's ratio to `memcpy` SHALL NOT be
presented as its distance from C, because `memcpy` copies bytes while a parser
does per-element work.

The literal-decoding result types SHALL NOT be the runtime carrier. A decode step
SHALL return its value and a consumed count (a cursor), not a `List` of results
and not a materialized remainder; materializing either SHALL be confined to a
specification-level surface with a proved refinement. Rationale, measured: with
the cursor shape a bulk decode runs ~8.5× the `memcpy` floor, while the shipped
`List`-returning per-step shape runs ~47× and the search-shaped repetition
decoder ~10^5× — i.e. the deficit is the result type, not the language.

Documented throughput SHALL be a **measured** figure with its cause attributed,
distinguishing at minimum (a) the algorithm (search vs single pass), (b) the
result shape, and (c) boxed scalar arithmetic. A single ratio SHALL NOT be
presented as "the" ceiling for the library without naming which of those it
reflects.

#### Scenario: Productive repetition decodes in bounded steps

- **WHEN** `decodeRepeat p h (s : Bytes n)` is evaluated for a productive `p`
  (`Productive p`, equivalently `ConsumesByte p`)
- **THEN** it is a total function returning a finite list of
  `(value-list, remaining-buffer)` pairs in `n + 1` well-founded steps, each step
  consuming ≥ 1 byte of `s`, enumerating exactly the `relRepeat (Rel p)` results.

#### Scenario: Empty-matching repetition is genuinely infinite

- **WHEN** `p` matches the empty byte string (e.g. `pure ()`)
- **THEN** no finite decoder can enumerate all results (the value lists are
  unbounded: `relRepeat_unbounded_of_empty`), so `decodeRepeat` is defined only
  for productive `p` and never faked with a finite result.

#### Scenario: Repetition is over the single carrier

- **WHEN** `encodeRepeat p xs` and `decodeRepeat p h s` are called
- **THEN** both operate on the single length-indexed `Bytes` carrier; there is
  no transfer between a `List` spec and a slab run-model, and no `Classical.choice`
  enters the repetition laws.

#### Scenario: The repetition decoders compile to a loop

- **WHEN** `decodeFull p h n s` or `decodeRepeat p h n s` is evaluated on an
  input of length `n`
- **THEN** the recursion is structural on `n` (or a cursor over it), so the
  emitted native code contains a loop for the per-element step rather than
  `Acc`-based well-founded recursion; and the measured throughput at a fixed `n`
  is within the margin recorded by the bench's throughput-floor lane.

#### Scenario: The re-based definition is provably the old one

- **WHEN** the recursion scheme changes from `WellFounded.fix`-on-`Sigma` to
  structural
- **THEN** a bridge theorem states the new definition equals the old on every
  input, every pre-existing repetition law (`decodeRepeat_eq`,
  `decodeRepeat_spec`, `decodeFull_zero`, `decodeFull_some`,
  `decodeFull_ne_none`, `decodeFull_spec`, the `relRepeat` family) still holds
  for its stated statement, and the axiom footprint is still
  `[propext, Quot.sound]`-only with zero `Classical.choice` and zero `sorry`.

#### Scenario: Decode and encode are measured and attributed

- **WHEN** a decode or encode path is measured
- **THEN** the reported figure comes from a lane that prints it, the figure is
  decomposed into the named cost terms of the requirement above, the measured
  floor of a hand-written cursor loop over the same carrier is stated alongside
  it, and — for a per-element codec — no ratio to `memcpy` is presented as its
  distance from C. An absolute "MiB/s" figure SHALL NOT be used as a threshold,
  because it is machine-dependent and is tuned down rather than investigated.

#### Scenario: A gap to C is a judgement, not a failed gate

- **WHEN** a decoder or encoder measures further from hand-written C than desired
- **THEN** the distance is reported with its named causes and the verdict is a
  judgement made on that decomposition — not a comparison of a ratio against a
  constant. A named-and-accepted cause SHALL be recorded as a priced trade rather
  than as a lost guarantee, and a named-but-unexplained cause SHALL be recorded as
  a measurement question rather than a failure. The goal being closeness to C does
  not make a remaining distance a defect.

#### Scenario: Two ports' figures are not interchangeable

- **WHEN** a figure is quoted from this package's port or from `../fstar-codec`'s
- **THEN** it is attributed to the artifact it measures — native Lean here,
  _extracted C_ there — because the two reach C by different mechanisms (making
  the Lean fast vs. fixing what the extractor emits). A parity figure from one
  SHALL NOT be presented as the other's, and each port's distance is judged on its
  own decomposition.

#### Scenario: A withdrawn figure does not reappear

- **WHEN** a documented performance claim is found to have no bench lane behind
  it that reproduces it
- **THEN** the claim is withdrawn in place (naming it as unreproducible) rather
  than quietly replaced, so a reader consulting the old number finds out why it
  went away; and no new figure is stated until a lane prints it.

#### Scenario: The decoder's result type is a cursor, not a list

- **WHEN** a decode step is checked for its runtime shape
- **THEN** it returns the decoded value together with a consumed count (so the
  caller can advance a cursor), rather than a `List` of candidates or a
  materialized remainder buffer; any `List`-returning spec form SHALL be tied to
  it by a proved refinement (`decodeArray_eq`-shaped) and SHALL NOT be the carrier
  the fast path runs on. Rationale is measured, not stylistic: the cursor shape
  runs ~8.5× the `memcpy` floor and the `List` per-step shape ~47×.

#### Scenario: A performance regression is visible

- **WHEN** a decoder's measured throughput at the bench's fixed `n` regresses
- **THEN** a lane reports the new figure alongside the `memcpy` reference taken
  in the same run, so the regression is observable in a default run rather than
  hidden behind a value-only assertion; and that lane SHALL be ordered so it is
  actually reached — either before any lane that can abort, or with its own
  failure named.

### Requirement: The byte-predicate primitive `satisfy`

The core `Codec` SHALL provide `satisfy : (UInt8 → Bool) → Codec UInt8`, the
byte-token-with-guard. `satisfy p` relates a byte `b` to `single b` exactly when
`p b = true`; `decode` consumes one byte iff `p b`, else returns the empty list;
`encode` succeeds iff `p b`. It is the single substrate-touching leaf beyond
`byte`; no BE/LE/fixed-width/`varint`/text/tagged-sum constructor is added.

#### Scenario: A predicate byte decodes and encodes

- **WHEN** `satisfy p` is decoded on a leading byte `b` and encoded on a byte `b`
- **THEN** decode yields `b` iff `p b` (else no result) and encode yields the
  single byte iff `p b` (else `none`); the roundtrip holds `[propext, Quot.sound]`.

#### Scenario: A single digit is a valid decode

- **WHEN** `satisfy isHexDigit` decodes a single hex nibble
- **THEN** it succeeds for that one byte — the primitive does not force an even
  number of digits (grouping into pairs is a `count`/`iso` above the primitive).

### Requirement: Runs are derived, not constructors

Variable-length tokens (alphabet runs, varint, UTF-8, JSON string bodies) SHALL
be a maximal run of `satisfy p`, realized by the existing repetition layer
(`relRepeat`/`decodeRepeat`/`encodeRepeat`, exposed as the derived `takeWhile p`
run combinator), **not** a new `Codec` constructor. `many` is a derived recursive
combinator (paper §3.4), never an AST node.

#### Scenario: A varint is a run with a terminator

- **WHEN** a varint-like token is decoded
- **THEN** it is `takeWhile highBitSet` + an `iso` folding the 7-bit groups — the
  terminator is the first byte with the high bit clear, expressed as a run, not
  a per-byte lookahead.

### Requirement: Unbounded repetition is a derived run, surfaced as a first-class value

Unbounded repetition SHALL remain a **derived** run over the three already-defined
interpretations (`relRepeat (Rel p)`, `decodeRepeat p h`, `encodeRepeat p`), and
a concrete format SHALL surface it as a **first-class run value** (a structure
bundling the element description, its productivity witness, and the three
interpretations) rather than a bespoke per-format function. There SHALL be no
`many` constructor and no `decodeB32Strict`/`encodeB64Strict`-style leaf.

#### Scenario: A base is one run value, not three functions

- **WHEN** a base (e.g. base16, base64) is defined
- **THEN** it is a single run value whose decode is `decodeRepeat <elem> <witness>`
  and encode is `encodeRepeat <elem>`, with the laws inherited from
  `decodeRepeat_spec`/`encodeRepeat_rel` — the caller holds one value, never names
  `decodeB32Strict`.

#### Scenario: Repetition is not a constructor

- **WHEN** unbounded repetition is needed
- **THEN** it is the existing `relRepeat`/`decodeRepeat`/`encodeRepeat` (the paper's
  `many`, F\*'s `satisfy_many0`), **not** a `Codec.many` constructor — a
  constructor carries a denotational productivity witness that is not definable in
  Lean (definition-order cycle; rejected mutual-inductive universe mismatch).

### Requirement: Concrete formats are `Codec`-surfaced values (uniform `decode`/`encode`)

A concrete format SHALL be a value decoded/encoded by the single uniform
`Codec.decode` / `Codec.encode` — the _same two operations_ every `Codec` value
enjoys — never a bespoke per-format `encode`/`decode`/`rel`. There is **no**
`Base` enum and no `encode (b : Base)` / `decode (b : Base)` dispatcher: a
runtime radix selector is a bespoke function by another name, it erases the
value type (`UInt8` vs the padded bases' full-block/tail split), and it has no
client. The radix lives _in the value the caller already
holds_ (`hexElem` vs `b32BlockElem`), never on a dispatch index.

#### Scenario: base32/64 are values, not run triples

- **WHEN** base32/base64 are defined
- **THEN** each is a **composition** of a full-block `Run` (derived `many`) + a
  finite terminal-tail `Codec`, with the result `iso`-ed to the terminal-tail
  value type `B32`/`B64`; there is no `decodeB32Strict`/`encodeB64Strict`/
  `relB64Strict` triple to call. (There is **no** single `Codec B32`/`Codec B64`
  value: the `Codec` AST has no repetition node, and `many` is derived — the
  unbounded full-block prefix is the `Run`'s `decodeRepeat`/`encodeRepeat`, not an
  AST description.)

#### Scenario: No radix-dispatching facade

- **WHEN** a consumer encodes/decodes a value of some base
- **THEN** it calls `Codec.decode`/`Codec.encode` (or `decodeRepeat`/`encodeRepeat`
  for the run) on the base's own `Codec`/`Run` value — `Codec.decodeFull hexElem …`,
  `encodeB32 bs`, `decodeFullB64 s` — and the value type is `List UInt8` (the whole
  byte list), with `B32`/`B64` as the canonical block/tail spine used only to
  specify the full-block/tail split. There is **no**
  `encode (b : Base)` / `decode (b : Base)` and no `Base` inductive.

### Requirement: The committed decoder is gated by a distributing predicate

Core MAY ship a second, explicitly gated surface that commits: a single-result decoder
whose choice returns the first non-`none` branch and whose sequencing commits to the
**first** left-hand result. It SHALL be **sound unconditionally**, and SHALL NOT be
presented as equal to the backtracking decoder without a hypothesis.

That hypothesis SHALL be a property of the **description** that **distributes over the
constructors**, not a property of the composite's result set. It SHALL be stated totally,
with no non-emptiness side condition, and SHALL be shown non-vacuous by a recorded
witness.

#### Scenario: The committed decoder returns the head of the backtracking result

- **WHEN** the committed decoder is evaluated at a cursor over a description that
  satisfies the distributing predicate
- **THEN** it returns exactly the first result the backtracking decoder returns at that
  cursor (`head?`), so it succeeds whenever the backtracking decoder is non-empty and it
  agrees with the unique result under the uniqueness hypotheses.

#### Scenario: A gap is refuted, not left open

- **WHEN** the committed decoder's completeness is found not to hold
- **THEN** the gap is closed as a **refutation** with a machine-checked counterexample —
  not recorded as open work — because a false statement cannot be closed by further proof
  of the same form, and an "open" label misleads the next session into attempting it.

#### Scenario: The whole-description hypothesis does not gate completeness

- **WHEN** a description has at most one backtracking result and therefore satisfies the
  uniqueness hypotheses (`Functional`, `RelAligned`)
- **THEN** that alone SHALL NOT be taken to imply the committed decoder is complete: it
  recurses into sub-descriptions and decides inside the `seq`, so the ambiguity may live
  in a sub-description the commitment resolves only after the fact. A genuine description
  SHALL exist with exactly one result and a failing committed decoder.

#### Scenario: The gate is not vacuous

- **WHEN** the distributing predicate is introduced
- **THEN** a description is recorded that satisfies the weaker whole-description
  hypotheses and violates the predicate, so the predicate is demonstrably extra structure
  rather than a restatement of a property already implied.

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

#### Scenario: A projection-shaped gate does not hide a structural recursion

- **WHEN** a theorem is written as a structural recursion at an explicit `List`
  argument, so Lean elaborates its body to `List.brecOn`
- **THEN** the axiom gate does **not** classify it as a bare structure-field projection.
  `CodecAxioms.isBareProj` decides projection-ness by the body's head constant, and
  `List.brecOn` was read as a projection constant — which would have allowlisted the
  theorem and removed it from the gated universe. A `brecOn`-rooted body is a
  by-`cases` induction over a **value**, not a selection from a hypothesis, and the gate
  says so at the root of the body.

#### Scenario: A removal that is measured is reported

- **WHEN** the gate gains an exclusion that can suppress a classification
- **THEN** the arm's docstring states the measured envelope in both directions — how
  many bodies the exclusion matches, how many bare projections exist, and how many real
  projections it hides — and names the command that produced each figure. An exclusion
  asserted only as a rule is a filter whose denominator nothing audits.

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
