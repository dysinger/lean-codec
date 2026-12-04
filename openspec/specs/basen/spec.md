# basen Specification

## Purpose

Express the `basen` bases as `Codec` values so decoding base64 and decoding JSON
are the same `Codec.decode` call — only the codec changes.

## Requirements

### Requirement: Format codecs are `Codec` values

Every concrete format (base16/32/64, and later JSON, HTTP, ASTs) SHALL be a
`Codec α` value decoded/encoded by the single `Codec.decode`/`Codec.encode` — the
only thing that differs between formats is the `Codec` value, not the operation
shape.

#### Scenario: Decoding base64 and JSON is the same call

- **WHEN** a consumer decodes base64 and JSON
- **THEN** both are `Codec.decode <codec> <bytes>` with `<codec>` a
  `Codec (List UInt8)` / `Codec JSON` value; there is no per-format
  `decode`/`encode` function.

### Requirement: The `basen` bases are `Codec` values

Each `BaseN` base SHALL be a `codec` `Codec` **element** plus a productive
repetition **run** — **not** a single `Codec (List UInt8)` value and **not** a
bespoke per-format decoder/encoder _triple_. The fixed-width bases (2/4/8/10/16)
have element `{x}Elem : Codec UInt8` (one byte per element); the padded bases
(32/64) are a composition of a full-block element `b32BlockElem`/`b64BlockElem :
Codec (List UInt8)` (a 5-byte / 3-byte block) run through the derived repetition
layer, followed by a terminal-tail element `b32TailElem`/`b64TailElem`, `iso`-ed
to the terminal-tail value type `B32`/`B64`. Each element is composed from
`satisfy`/`count`/`iso` (no `many` constructor exists; the repetition layer is
`relRepeat`/`decodeRepeat`/`encodeRepeat`). The whole-input decoder is
`Codec.decodeFull`/the base's own `decodeFullB{32,64}` over the composition, and
the encoder is `encode{X}`/`encodeB{X}` over the `Bytes n` substrate; `B32`/`B64`
is a proved total bijective relabeling of `List UInt8`.

The padded bases' shape makes illegal "data after `=`" unrepresentable **at the
canonical value type**, and this is a proved equivalence. `B32`/`B64` are block/tail
spines with **terminal** tails (`nil` / `full` / `tail1`…/`tail2`…) and no
constructor continuing after a tail, and they are a proved total bijection with
`List UInt8` (`b{64,32}BytesOf_ofBytes` / `b{64,32}OfBytes_bytesOf`). The
characterization law `decodeFullB{64,32}_char_via_type` shows the decoder's image is
**exactly** the image of `encodeB{64,32} ∘ b{64,32}BytesOf`: a byte string decodes
iff it is the encoding of some canonical `B32`/`B64`. A string carrying data after a
terminal `=` admits no such value, because the type has no inhabitant for the
tail-followed-by-block shape (`b{64,32}BytesOf_tail1_eq` makes terminality
definitional). The rejection laws state the same fact as an inequation over the
decoder composition; the two agree.

"No bespoke `encode`/`decode`" SHALL be read as **no per-format decoder/encoder
triple** (no `parseB64`/`encodeB64Strict`/`decodeB64Strict`): the whole-input
base32/64 composition is legitimately exposed as `decodeFullB{32,64}`/
`encodeB{32,64}` over the `Bytes n` substrate, and those are the value's own
entry points, not a parallel bespoke implementation.

**Every base SHALL expose its whole-input decoder as a named value, in one of
two shapes chosen by the base's own structure.** The five fixed-width bases
(2/4/8/10/16) SHALL each expose a `Run` value (`BaseN.Common.Run`, polymorphic in
its element type) bundling the element description with its productivity
witness; `Run.decodeFull` is their whole-input decoder and is one call for all
five. The two padded bases (32/64) SHALL each expose a `RunThenTail` value
carrying the full-block element, its witness, the terminal tail, its witness and
the tail's arity bound; its decoder is the block-run-plus-tail composition.

**The two shapes are not interchangeable and the distinction is a fact about the
types, not a preference.** A `Run` over a `List UInt8` element has whole-input
decoder type `Option (List (List UInt8))` — a list of blocks — whereas every base's
committed whole-input decoder returns `Option (List UInt8)`. Exposing the padded
pair as a `Run` would therefore either return the wrong type or require overriding
the inherited decoder, encoder and relation. The padded pair's `RunThenTail`
decoder SHALL be proved **equal as a function** to the committed
`decodeFullB32`/`decodeFullB64`.

#### Scenario: Base16/32/64 are Codec values

- **WHEN** a consumer uses base16/32/64
- **THEN** each is a `Codec`-based value decoded/encoded by `Codec.decode`/
  `Codec.encode` (base16 an element `Codec UInt8` + its `Run`; base32/64 the
  terminal-tail `B32`/`B64` value type reached via `iso` over the block-run +
  tail composition); there is no `BaseN.Base16.decode`-style per-format function.

#### Scenario: The bases compose from the codec primitives

- **WHEN** a base module is inspected
- **THEN** its element is `Codec.iso <blockIso> (count k (Codec.satisfy <digit>))`
  and its decoder/encoder are `decodeRepeat`/`encodeRepeat` — no hand-written
  per-format `decode`/`encode` triple.

#### Scenario: A decoder rejects malformed input (whole-input)

- **WHEN** `Codec.decodeFull {x}Elem {x}ConsumesByte` (or `decodeFullB{32,64}` over
  the padded composition) is applied to a `Bytes n` that is not a whole number of
  valid code words for that base
- **THEN** the result is `none`. (The full rejection contract — bad alphabet
  byte, illegal padding, wrong arity, trailing data after `=`, overflow — was
  landed by `basen-rfc-conformance-theorems` (archived 2026-10-27) and is already
  part of the live `basen` spec; the requirements below state it.)

#### Scenario: Trailing data after `=` is rejected by proof _and_ by the type

- **WHEN** the padded bases' decoder is applied to input carrying data after a
  terminal `=`
- **THEN** the result is `none`, established two ways that are proved to agree: by
  the rejection laws (an inequation over the composition), and by the type-level
  characterization `decodeFullB{64,32}_char_via_type`, whose right-hand side
  quantifies only over canonical `B32`/`B64` values — and the terminal-tail shape
  of those values has no constructor that can carry trailing data.

#### Scenario: The five fixed-width bases share one call

- **WHEN** a consumer holds any of `bitRun`, `quartetRun`, `octRun`, `digRun`,
  `hexRun`
- **THEN** `Run.decodeFull` applies to each at the same type and argument shape,
  with no per-base adapter, no hand-assembled `{ elem := …, step := … }` record,
  and no case analysis on which base is held. The result type is
  `Option (List UInt8)` in all five cases.

#### Scenario: The padded pair's entry names the base and nothing else

- **WHEN** a consumer holds `b32ThenTail` or `b64ThenTail`
- **THEN** one call that names the base and a `Bytes n` decodes it, passing
  neither the block element, nor the block's witness, nor the tail, nor the arity
  bound. The call is **not** `Run.decodeFull` — the two shapes are distinct types
  — and its decoder is **proved equal as a function** to the committed
  `decodeFullB32`/`decodeFullB64`, so a consumer cannot be reading a second
  implementation that drifts from the one the rejection laws are stated over.

### Requirement: A decoder rejects malformed input

Each `BaseN` decoder — the whole-input decoder
`Codec.decodeFull {x}Elem {x}ConsumesByte n s` over the base's element
`Codec UInt8` `{x}Elem` (for the fixed-width bases; the whole-input format is the
derived `Run` over that element) or, for base32/64, the
whole-input decoder over the base's **composition** (the full-block `Run` =
derived `many`, followed by the terminal-tail `Codec` `{x}TailElem`, with the
result `iso`-ed to the terminal-tail value type `B32`/`B64`; see the D7 note
— there is **no** single `Codec B32`/`Codec B64` value, because the `Codec` AST
has no repetition node) — SHALL return `none` for **every**
input `s` that is not a valid encoding for that base. There is no bespoke
`decodeB32Strict`/`decodeB64Strict` function: rejection is a theorem over the
uniform `Codec.decode`/`decodeFull` composition, not a per-format decoder. "Not valid" SHALL mean
_any one_ of: (a) a byte outside the base's alphabet (for base16, outside the
**hex alphabet** `0-9a-fA-F` — the `Codec` value is a strict **uppercase**
bijection, and RFC 4648 §8's requirement that a decoder accept both cases is
satisfied by the separate case-insensitive decoder `Base16.decodeHexFold`, which
applies the canonicality-preserving case fold **outside** that `Iso` via
`Codec.Normal`; see the §8 requirement below); (b) for the padded bases (base32/base64), a `=` in an illegal position
— including a `=` in the first/second/third data position of any block, a
lone/partial `=` group, or **any data after the terminal `=`**; (c) a wrong
arity (a whole-input byte count that is not a whole number of that base's code
words); and (d) a value that overflows the reconstructed byte (e.g. a base8/10
digit triple `> 255`). The rejection SHALL be proved (`… = none`),
`[propext, Quot.sound]`-only, as an **inequation over the composition** — the
whole-input decoder is `List.head? ((decodeRepeat {x}Elem …).filterMap (decodeFull
…

A rejection theorem's **scope SHALL match its name and its documentation**. A
theorem stated at one concrete input length SHALL be named and documented as a
witness, not as the general law; where a sibling base proves the general form
(for example an arity rejection quantified over every input whose length is not a
whole number of code words), each base SHALL either prove the general form or
record, at the witness, that the general form is unproved.

#### Scenario: A byte outside the alphabet is rejected

- **WHEN** `Codec.decodeFull {x}Elem {x}ConsumesByte` is applied to a `Bytes n`
  containing a byte that is not in the base's alphabet (e.g. `!` for base64, or
  a non-`0/1` byte for base2)
- **THEN** the result is `none`, and a theorem states exactly that.

#### Scenario: Illegal or non-terminal padding is rejected

- **WHEN** the uniform decoder over the padded-base composition (the full-block
  `Run` + terminal-tail `Codec`, `iso`-ed to `B64`/`B32`) is applied to a `Bytes n`
  where `=` appears in an illegal position — the first position of a block, a lone
  partial pad group, or followed by any non-`=` data (`"Zg==AAAA"`,
  `"MY======AAAAAAAA"` as the terminal-`=`-then-data two-block case)
- **THEN** the result is `none` (the `=` is terminal-only per RFC 4648 §3.2),
  proved as an **inequation** — the full-block run stops at the first `=` (no
  `b64BlockElem`/`b32BlockElem` value contains `=`), the leftover alphabet-only
  bytes cannot decode as a `b64TailElem`/`b32TailElem` (which must contain `=`),
  so `decodeFullB64`/`decodeFullB32 = none`.

#### Scenario: Wrong arity is rejected

- **WHEN** a whole-input decoder is applied to a `Bytes n` whose length is not a
  whole number of code words for that base (e.g. 2 base64 chars, 3 base32 chars)
- **THEN** the result is `none`.

#### Scenario: Rejection is the general law, not a vector set

The rejection requirement is quantified over **every** input, and the shipped
theorems are that quantifier — not a collection of named examples. For each of
`Base64` and `Base32`:

- **WHEN** a byte failing the base's alphabet-or-pad predicate (`b64OrPad`/
  `b32OrPad`) occurs at **any** index `i : Fin n` of a `Bytes n`
- **THEN** `decodeFullB{64,32} s = none`
  (`decodeFullB{64,32}_reject_invalid_at`) — generalising the index-0-only
  `reject_first_invalid` to every position.
- **WHEN** a `=` occurs at code-word slot `0` or `1` (i.e. `i % 4 ∈ {0,1}` for
  base64, `i % 8 ∈ {0,1}` for base32) — the non-terminal-padding class, of which
  `"Zg==Zg=="` / `"MY======MY======"` are instances
- **THEN** `decodeFullB{64,32} s = none`
  (`decodeFullB{64,32}_reject_pad_at_low_slot`). This holds for **all** `s`: the
  full-block region is alphabet-only and code-word aligned, and a terminal-tail
  block pads only at slots `≥ 2` (`Rel_b{64,32}TailElem_pad_pos`).
- **WHEN** the byte count is not a whole number of code words — `n % 4 ≠ 0` for
  base64, `n % 8 ≠ 0` for base32
- **THEN** `decodeFullB{64,32} s = none` (`decodeFullB{64,32}_reject_arity`),
  because a successful decode consumes exactly `4 · (|blocks| + |tails|)` bytes
  (resp. `8 · …`) — see `decodeFullB{64,32}_arity`.
- **AND** each of these is `[propext, Quot.sound]`-only, pinned by the `Axioms.lean`
  gate, with a concrete bench vector.

#### Scenario: An overflowing reconstructed byte is rejected

- **WHEN** a fixed-digit base (base8/base10) decoder is applied to a digit trio
  that exceeds `255` (e.g. octal `377` or decimal `255` is fine; `400`/`256` is
  not)
- **THEN** the result is `none`. (Base2/4/16 cannot overflow a byte by
  construction; no such theorem is needed for them.)

#### Scenario: A single-witness rejection is not presented as the general law

- **WHEN** a base's arity-rejection theorem is stated at one concrete input
- **THEN** its name and docstring present it as a witness, and the general
  quantified form is either proved for that base or recorded as unproved.

#### Scenario: A witness does not stand for a property it does not exercise

- **WHEN** a rejection theorem is named for a property (for example rejecting
  lowercase) but its input is rejected by an independent reason at that input
  (for example odd arity)
- **THEN** the theorem does not carry that name, and the named property is stated
  by a theorem whose input actually exercises it.

### Requirement: The encoder is canonical

For each base, the encoder (`Codec.encode {x}Elem`, equivalently `encode{X}`
over `List UInt8` for the fixed-width bases; `Codec.encode` over the base32/64
composition — full-block `Run` + terminal-tail `Codec`, `iso`-ed to `B32`/`B64`) SHALL
be the RFC 4648 (or this package's own spec) **canonical**
form: every output byte is in the base's alphabet, and for the padded bases the
`=` pad characters appear **only** in the terminal tail with exactly the RFC
§4.7/§6.7 pad count for the tail's length. Formally, for base32/base64, a
tail of byte length `k` encodes to exactly the RFC pad run (base32 byte length
→ pad count: 1→6, 2→4, 3→3, 4→1, 5→0; base64: 1→2, 2→1, 3→0) and `=` never
precedes a non-`=` byte in the whole output; for base16/2/4/8/10 (no padding)
every output byte is an alphabet character.

#### Scenario: Encoded output uses only the alphabet

- **WHEN** `encode{X}`/`Codec.encode <baseCodec>` is applied to a value
- **THEN** there is a theorem that every element byte of the result satisfies
  the base's digit predicate (the RFC §4/§6/§8 table, or the hand alphabet for
  base2/4/8/10), with `=` permitted only for the padded bases.

#### Scenario: Padding is terminal and arity-correct

- **WHEN** base32/base64 encode a terminal tail of a given byte length
- **THEN** the output's `=` characters occupy exactly the RFC tail for that
  byte length, stated as **byte length → pad count**: base32 1→6, 2→4, 3→3,
  4→1, 5→0; base64 1→2, 2→1, 3→0 — and appear only at the very end of the
  output, never followed by data — as a theorem, not an observation.

### Requirement: Decode is the unique canonical inverse

For each base, the whole-input decoder SHALL be the **unique** inverse of the
encoder: whenever the decoder (`Codec.decodeFull {x}Elem {x}ConsumesByte n s`
for the fixed-width bases; the whole-input form over the base32/64
composition — full-block `Run` + terminal-tail `Codec`, `iso`-ed to `B64`/`B32`) returns `some v`, the encoder `encode{X} v`/`Codec.encode <codec> v`
reproduces `s` byte-for-byte, and the encoder is injective on its value. Combined with the
existing roundtrip law (`decodeFull (encode bs) = some bs`), this makes the
encoder and decoder a partial isomorphism with a single canonical
representation per value.

#### Scenario: A successful decode re-encodes to the input

- **WHEN** the whole-input decoder (`Codec.decodeFull {x}Elem {x}ConsumesByte n s`,
  or the whole-input form over the base32/64 composition — full-block `Run` +
  terminal-tail `Codec`, `iso`-ed to `B64`/`B32`) returns
  `some v` for some `s, v`
- **THEN** `encode{X} v`/`Codec.encode <codec> v = some ⟨n, s⟩` (a theorem, proved
  `[propext, Quot.sound]`-only).

#### Scenario: Encoding is injective

- **WHEN** `encode{X} v = encode{X} v'` (or `Codec.encode <codec> v = Codec.encode
<codec> v'` for base32/64) for values `v, v'`
- **THEN** `v = v'` (each valid encoding identifies exactly one value).

### Requirement: The conformance laws are gated like the roundtrip laws

Every new canonical/ rejection/ converse/ injectivity theorem SHALL be provable
with only `propext` and `Quot.sound`, zero `sorry`, no `Classical.choice`, and
SHALL be covered by a bench-lane vector (an `example` or `#eval`) so the gate
exercises them, matching the F* reference's `decode_*_invalid` vector set.

The gate's coverage SHALL be a property of the mechanism, not of a list a
maintainer remembers to update. The package SHALL contain a build-time check over
the compiled environment that fails the build — printing the offending name — when
a public theorem is not gated, and when a pinned name has no matching theorem. A
gate whose population depends on remembering to add a line SHALL NOT be described
as covering the package's laws: it covers exactly the laws someone listed, and one
added theorem makes that claim false without any build failing.

The gate SHALL partition **definitions** as well as theorems: the package's gate
SHALL match the dependency's, so that a public definition named by no theorem is a
build failure unless listed with a reason. A gate that partitions theorems only
leaves a public definition invisible — neither gated nor computed — and a definition
that no theorem and no proof line consumes is then dead surface that the gate cannot
report.

The gate's **prose** SHALL be gated too. Where the gate's module documentation states
counts, those counts SHALL be asserted by a build-time check, or the prose SHALL be
deleted. A header table that is asserted while the paragraph beside it is remembered
is not gated: the paragraph can be falsified by a regeneration that updates the table
and leaves the prose stale, with every check green.

**A count stated in prose SHALL be asserted at the same granularity as the claim it
makes.** Where the gate's prose names two figures that stand in a stated relation — a
number of pinned blocks against a number of pinned names — both figures SHALL be
compared with the environment, not one against a constant that drifted with them. A
sentence that says "N against M" is two claims, and asserting only that `N = M + k`
leaves both free to move together while the sentence goes stale.

**A bench lane's documentation SHALL describe the mechanism that exists.** Where the
package's operating instructions, its derivation, or its module docs state that a
lane must be _run_ for its checks to happen, that statement SHALL match the lane's
entry point: a lane whose `main` performs no work and whose checks all fire at
elaboration SHALL be documented as failing at build time, and a lane that does
perform runtime work SHALL have its execution wired. A claim that marking the lane a
package "without running it would verify nothing" is a claim about the code and
SHALL be true of the code.

Where a bench lane's checks live in a module the gate cannot import, a stated count
of the sanctioned construct SHALL be compared against the source in a way that
accounts for the legal spellings of that construct, so that the count cannot be
evaded by formatting: a trailing comment, an inline `by` form, or two occurrences on
one line SHALL all be counted.

#### Scenario: The gate covers the new laws

- **WHEN** `lake build` and `#print axioms` run on the conformance laws
- **THEN** the build has zero `sorry`/warnings, `#print axioms` reports only
  `[propext, Quot.sound]` for each new theorem, and the bench lane value-checks
  each rejection/canonical vector byte-for-byte.

#### Scenario: A law added without a gate entry fails the build

- **WHEN** a public theorem is added to a `BaseN` module and no corresponding
  footprint check is added
- **THEN** `lake build` fails and prints that theorem's name, so the gate cannot go
  green while a law is unchecked.

#### Scenario: A stale gate entry fails the build

- **WHEN** a pinned name in the gate has no matching theorem in the environment
  (a rename, or a deletion)
- **THEN** `lake build` fails naming it, so the gate cannot rot into a snapshot of a
  past tree.

#### Scenario: A public definition with no law fails the build

- **WHEN** a public `BaseN` definition is named by no gated theorem's type and is
  absent from the definition-surface allowlist
- **THEN** `lake build` fails naming it, matching the behaviour the `codec`
  dependency already has.

#### Scenario: Gate prose stating counts is asserted, not remembered

- **WHEN** the gate's module documentation states how many theorems are pinned,
  allowlisted, or total
- **THEN** a build-time check compares those figures with the compiled environment,
  or the prose is removed, so a stale paragraph cannot survive a regeneration.

#### Scenario: Both figures in a two-number sentence are asserted

- **WHEN** the gate's prose states one count against another, such as a number of
  pinned blocks against a number of pinned names
- **THEN** both counts are compared with the environment, so the pair cannot drift
  together while the sentence naming them goes stale.

#### Scenario: A gate's consistency branch can actually fire

- **WHEN** a gate check computes a condition intended to catch an inconsistent
  count
- **THEN** the condition is true for at least one input — an identity that is false
  for every pair of counts, such as comparing a sum with itself after subtracting
  and re-adding the same quantity, is not a check and is replaced by the identity
  the table requires.

#### Scenario: The gate's error messages are arithmetically true

- **WHEN** a gate check reports counts in a message
- **THEN** any equation it prints holds of the sets it names, rather than combining
  figures from two different sets into one line.

The gate SHALL also be **reproducible against the tree it is run beside**. Where the
package depends on a sibling repository by pinned revision, the pinned revision SHALL
be the sibling's current default-branch commit at the time the gate is last known
green, or the lag SHALL be recorded in the package's operating instructions together
with its reason. A pin that has drifted silently is a stale dependency: the gate is
honest about this package, but a reader comparing it against the sibling tree will
believe a different revision was validated than the one that was, and no build can
report the difference.

Where a package's documentation states a count of a construct it sanctions but does
not gate — a tactic, a trusted operation, an escape from the axiom discipline — the
count SHALL be asserted by a build-time check on the same principle as the counts in
this requirement. A sanctioned exception whose stated size is remembered rather than
computed will drift as the exception grows, and the drift is invisible because the
gate it escapes is, by construction, not looking.

Where the package's history cites a revision by identifier, that identifier SHALL
resolve in the repository it names, or the entry SHALL describe the change without
the identifier. A historical citation that names no object cannot be checked by any
reader and is the same class of defect as a remembered count: it is prose standing in
for a measurement.

#### Scenario: A silently stale pin is corrected or explained

- **WHEN** the package pins a sibling repository and that pin is not the sibling's
  current default-branch commit
- **THEN** either the pin is bumped and the gate re-run, or the package's operating
  instructions record the revision and the reason for the lag, so a reader cannot
  mistake the validated revision for the sibling tree's current one.

#### Scenario: A sanctioned construct's stated count is asserted

- **WHEN** package documentation states how many uses of a banned-or-sanctioned
  construct exist outside the gate
- **THEN** a build-time check compares that figure with the source, or the prose is
  deleted, so the stated size cannot drift as the exception grows.

#### Scenario: A historical revision citation resolves

- **WHEN** the changelog or another historical entry cites a revision by identifier
- **THEN** that identifier resolves in the repository it names, so the entry records
  something a reader can check rather than a remembered string.

### Requirement: Base16 decoding accepts both cases (RFC 4648 §8)

The Base16 decoder SHALL accept hex digits in **either** case, as a **choice of this
package** rather than an obligation inherited from a standard, and SHALL return the same
value for a block and its case-pre-passed form. The canonical alphabet SHALL remain
uppercase and the encoder SHALL emit only it. Case-insensitivity SHALL be supplied by a
pre-pass applied **outside** the strict `Iso` — never by weakening `Iso.law` — so the
`Codec` value stays a strict uppercase bijection and the widening is confined to decoding.

**The strict uppercase-only decoder is conformant on its own.** RFC 4648 §8 says base 16
encoding "does not require case insensitivity; however, Base 16 decoders **MAY** accept
lowercase letters" — a permission, not a requirement. An earlier revision of this
requirement opened "as RFC 4648 §8 requires" and a 24-theorem folding tier existed to
discharge the obligation that phrase implied; `basen-uppercase-prepass` removed both. A
decoder that rejects `6f` is conformant, so nothing in this requirement makes case
tolerance a conformance duty.

**The tolerant decoder SHALL carry the roundtrip law that makes it a decoder of the
package's format, not merely a case-folding function.** It SHALL be proved that the
pre-pass is the identity on the encoder's output and that the tolerant decoder accepts it,
so that `decodeHexFold` is connected to `encodeHex` by a theorem. A wrapper whose
case-folding behaviour is tested but which no theorem ties to the encoder SHALL NOT be
described as a decoder of this package's format, because a reader comparing the RFC against
the library would find the tolerant reading and no law about it.

Where a package documents a profile as conforming to a specification and the package's
roundtrip, canonicality, injectivity and converse laws are all stated over a _different_,
stricter decoder, the documentation SHALL say which decoder owns which laws, so that no row
of the conformance table claims a theorem the corresponding declaration does not own.

#### Scenario: Both cases decode to the same value

- **WHEN** a byte string and its case-pre-passed form are decoded by the tolerant decoder
- **THEN** both produce the same value — `decodeHexFold_lowercase_eq` relates the two
  inputs `"6f"` and `"6F"`, and the relation holds because `upperBytes` maps the lowercase
  digit onto the uppercase one and fixes every other byte.

#### Scenario: The strict decoder still rejects lowercase

- **WHEN** lowercase input is fed to the strict `Codec`-value decoder
  `decodeFull hexElem hexConsumesByte`
- **THEN** it returns `none` at an input where case is the **only** reason for rejection
  (an even-length input asserting the arithmetic is even, so the arity gate cannot be the
  cause), and this is **not** a conformance divergence because the strict decoder is
  conformant without case tolerance — §8 says decoders _MAY_ accept lowercase, so a
  decoder that does not is within the standard. The earlier "a case-insensitive alphabet
  would break `Unambiguous`" rationale is withdrawn: the constraint is the canonicality of
  encode.

#### Scenario: The encoder emits a normal form (the layer's obligation)

- **WHEN** the encoder produces a block
- **THEN** that block is already a **fixed point** of the case pre-pass
  (`upperBytes_of_encodeHex`) — the per-instance hypothesis the tolerant decoder requires,
  without which the pre-pass applied before `unapply` could make decoding fail on the
  encoder's own output.

#### Scenario: The fold is upward, and idempotent

- **WHEN** the case pre-pass is applied
- **THEN** it maps `a`–`z` **up** to `A`–`Z` (so the canonical uppercase encoding is a
  fixed point) and is idempotent (`upperByte_idem`, `upperBytes_idem`), which is what
  makes it a `Codec.Normalizer` (`upperNormalizer`) — the mechanism the tolerant decoder
  composes, supplied from `codec`. There is **no quotient type in this base**: the case
  pre-pass is applied outside the strict `Iso` and never enters it, so no `Normal` object
  is constructed here.

#### Scenario: The conforming decoder inverts the encoder

- **WHEN** a byte list is encoded by `encodeHex` and the result decoded by `decodeHexFold`
- **THEN** the decoded value is that byte list — `encodeHex bs = some ⟨n, s⟩ →
decodeHexFold s = some bs` — so the tolerant reading is a decoder of this package's
  format and not only a case-folding function, and the roundtrip family is not owned
  exclusively by the stricter decoder.

### Requirement: One package covers all seven bases

The `basen` package SHALL provide base 2, 4, 8, 10, 16, 32, and 64 in a single
package, under one `BaseN` module namespace, each as a `codec` `Codec` value.
The four RFC 4648 encodings (base16, base32, base64) SHALL match RFC 4648,
base8 SHALL be three octal digits per byte, and base2/base4/base10 SHALL be
defined by this package's own spec (bit/quartet digit math, and decimal digit
math respectively).

The seven SHALL be enumerable from **one source**, so that a base without its
whole-input value is a build failure rather than a shorter list. Because the package
carries **two** run shapes (`Run` for the five fixed-width bases, `RunThenTail` for the
padded pair — see the requirement above), the enumeration is **two** `List`s, each with
an asserted length and asserted membership in the form `RadixTie.radixInstances` already
uses for the seven radix witnesses, **plus a cross-list assertion** that the two name
lists are disjoint and together name exactly the seven bases. A single list over both
shapes is not used: a sum type would let a `Run` value occupy a `RunThenTail` slot or
vice versa, and neither membership law would see it.

#### Scenario: All seven bases are present

- **WHEN** a consumer imports `BaseN`
- **THEN** the seven per-base modules are all available (not spread across
  multiple packages or absent), each exposing a `Codec` value and its run triple.

#### Scenario: The RFC 4648 bases match the RFC

- **WHEN** base16, base32, or base64 encode a byte string
- **THEN** the output uses the RFC 4648 alphabet (base16 `0-9A-F`; base32
  `A-Z2-7`; base64 `A-Za-z0-9+/`) with the RFC's padding rules.

#### Scenario: The run-value enumeration cannot silently shrink

- **WHEN** the package's run-value enumerations are read
- **THEN** the five fixed-width bases are named in one asserted list (length 5,
  membership by name and by value) and the padded pair in a second (length 2, likewise),
  and a **cross-list** assertion shows the two name lists are disjoint and together are
  exactly the seven bases. So deleting an entry from either list, adding a base without
  one, or listing a base in both fails the build instead of producing a shorter or a
  double-counted enumeration. The assertion is the same shape the seven radix witnesses
  already carry, plus the one cross-list law the two-list split needs.

### Requirement: Every base satisfies a roundtrip law

For each of the seven bases, the whole-input decoder SHALL invert the encoder:
for every value `bs`, `Codec.decodeFull {x}Elem {x}ConsumesByte` applied to the
substrate produced by `encode{X} bs`/`encodeB{X} bs` returns `some bs`. The
proof SHALL be the inherited `roundtrip` law, `[propext, Quot.sound]`-only.

#### Scenario: Roundtrip holds for every base

- **WHEN** the roundtrip theorem for base `N` is checked (e.g.
  `BaseN.Base8.roundtrip`)
- **THEN** `#print axioms` reports only `[propext, Quot.sound]`, and the
  theorem is the inherited `decodeFull (encode bs) = some bs` for all `bs`.

#### Scenario: Known vectors are byte-exact

- **WHEN** a base's block encoder is `#eval`'d on a known vector (RFC 4648 §10,
  or a hand vector for base2/4/8/10)
- **THEN** the output matches the known-good bytes exactly (byte-for-byte, not
  length-only).

### Requirement: The axioms discipline is inherited from codec

Every law in `basen` SHALL be provable with only `propext` and `Quot.sound`, and
SHALL NOT introduce `Classical.choice` or any `sorry`. No `@[extern]`/Layer-2 C
seam is introduced: this package is pure Lean.

#### Scenario: No C seam and no extra axioms

- **WHEN** `basen` is built and `#print axioms` is run on its laws
- **THEN** the build has zero `sorry`/warnings and the axioms are exactly
  `[propext, Quot.sound]`; there is no per-format C and no Layer-2 trust seam.

### Requirement: A numeral denotes a number

`basen` SHALL provide, per radix, a digit-value function and a fold from digit bytes to
`Nat`, the fold SHALL agree with the per-base block isomorphism on the block's own
alphabet, and the package SHALL also provide a reader parameterised by the grammar's
arity rather than by the radix's canonicality.

`digitVal b c` SHALL be the single digit-value function for every radix — not a family of
per-base lookups — and `toNat b ds` SHALL be its fold.

#### Scenario: A numeral converts to its value

- **WHEN** a numeral's digit bytes are folded by `toNat` at its radix
- **THEN** the result is its numeric value: `toNat 10 "255" = some 255`.

#### Scenario: One digit-value function serves every radix

- **WHEN** the digit-value function is inspected across the seven radices
- **THEN** it is one function, `digitVal`, applied at different radices — not seven
  per-base lookups.

#### Scenario: An out-of-alphabet digit is rejected

- **WHEN** `digitVal` meets a byte outside the radix's alphabet
- **THEN** it yields `none` and the fold rejects the numeral.

#### Scenario: A terminator-delimited radix is served but not positional

- **WHEN** base64's alphabet is used with `digitVal`
- **THEN** the digits are recognised (`ServesDigits`) while the radix is not positional
  (`IsRadix` is false at 128), and the two facts are kept distinct rather than coerced.

#### Scenario: A wire grammar's arity is the reader's parameter

- **WHEN** a consumer reads a 1-to-4-digit hex group or a bounded decimal run
- **THEN** `readNumeralDigits`/`readNumeralNat` apply, with the arity and (where the
  grammar has one) the value bound as the parameters, and **no** canonicality rule is
  imposed. Before this requirement the only reader available rejected `"0007"`, so a
  consumer of any non-decimal grammar had to bypass the library.

### Requirement: A number is its canonical numeral modulo information-free variation

`basen` SHALL provide, for each radix, a total bijection between `Nat` and the **quotient**
of the radix's numeral syntax by the information-free variation — leading zeros and leading
whitespace. This SHALL be an ordinary `Iso` whose inverse law holds **unconditionally on the quotient**;
the equivalence SHALL live in the codomain (the quotient type), never as a weakened law.
The passage from a lax spelling to the quotient is the normaliser's job, and its totality and
idempotence are a **separate** obligation from the `Iso`'s law, not a hypothesis on it.

This is a **strengthening** of the reference paper, recorded as `[S7]` in `lean-codec`'s
`README.md`. The paper licenses a quotient by parameterising the constructor over an `Eq`
instance (`element :: Eq α ⇒ α → Iso () α`, `PAPER.md:789`) — an equivalence threaded as an
argument. `Codec.Iso.law` has no such parameter (`Codec/Iso.lean:27-33`), so this requirement
reifies a **canonical representative** instead, and the law is therefore stricter than the
paper's softened reading rather than merely equal to it. The requirement is deliberately
scoped by that: the quotient absorbs only variation that denotes the **same** value, so a
trailing blank, a trailing non-digit and an out-of-alphabet digit remain **rejected**.

The normaliser SHALL be one total, idempotent function, and every lax spelling of a number
SHALL reach the same canonical form through it. A spelling that names no number SHALL be rejected rather than normalised: the empty input,
a **trailing blank** (`"7 "`, which is not part of a numeral), a trailing non-digit, and a
digit outside the alphabet. Leading blanks (`"  7"`) and leading zeros (`"007"`) are accepted;
trailing ones are not.

The canonical digits SHALL be minimal: no leading zeros, and zero itself spelled by the
radix's own single zero digit rather than by the empty sequence or by a padded form.

**The layer SHALL also expose the rejecting reading as a first-class object.** A consumer
whose input is a **strict** numeral — one where a leading zero is not information-free
variation but a distinct, forbidden spelling (RFC 3986 forbids a leading zero in an IPv4
octet) — SHALL have an entry point that rejects the non-canonical spelling rather than
absorbing it. The object's contract is a biconditional **stated over an explicit `some`**: it
yields `some n` exactly when the input is a strict numeral — already the canonical form and
spelled from the alphabet only — **and** the lax fold yields `n`; and `none` otherwise. An
`isSome`-shaped statement does not satisfy this, because both sides being `none` would
satisfy it without saying which number is produced. The lax fold and the quotient law are
unchanged; the strict reader is added beside them, because folding the two into one
operation would make the lax path reject input it must accept.

**The predicate names SHALL describe what they test, because the current names do not.**
`isCanonical` holds of a **fixed point** of `trimFor` — the quotient's representative — so
`isCanonical 10 "007"` is `false`: `"007"` _reaches_ the canonical form rather than being
it. A name that reads as "is this an acceptable numeral" and means "is this the reduced
form" misled this project's own implementation session twice. The reduced-form predicate
SHALL be named `isReduced`, the lax spelling predicate `isNumeralSpelling`, and the
canonicality rule SHALL be documented as a **decimal** convention rather than a property
of numerals.

#### Scenario: Three spellings are one value

- **WHEN** the same number is presented as its canonical numeral (`"7"`), with leading zeros
  (`"007"`), and with leading whitespace (`"  7"`)
- **THEN** all three normalise to the same canonical form and decode through the iso to the
  same `Nat`, because the law is a bijection on the quotient and not a relaxed relation on
  the raw syntax.

#### Scenario: A spelling that names nothing is rejected

- **WHEN** input contains a character that is not in the radix's alphabet, or carries
  trailing data after a valid numeral
- **THEN** normalisation rejects it and no `Nat` is produced — a trimmer is not "accepts
  anything".

#### Scenario: Encoding a number yields minimal digits

- **WHEN** a `Nat` is encoded to digits in a given radix
- **THEN** the result has no leading zeros, and zero encodes to that radix's single zero
  digit.

#### Scenario: Three spellings reach one quotient element

- **WHEN** `"7"`, `"007"` and `"  7"` are each pushed through the normaliser
- **THEN** the three resulting quotient elements are equal — a theorem, not a comment — so
  the law's `iff` has one image to work with rather than three. Stated as the effect because
  a sentence forbidding the raw-syntax form would be a rule about how to write the code,
  which is not observable behaviour.

#### Scenario: The strict reader and the quotient are two different predicates

- **WHEN** the strict reader is applied to `"7"`, `"007"` and `" 7"` at radix 10
- **THEN** it returns `some 7` only for `"7"`. `"007"` is rejected because the quotient
  **collapses** it to `"7"` — leading zeros are information-free variation, so `"007"`
  reaches the canonical form rather than being it — and `" 7"` is rejected because its
  spelling contains a blank. The normaliser `trimFor` accepts both `"007"` and `" 7"`
  (it maps each to `some "7"`); the strict reader accepts neither.

  The relation between the two predicates SHALL be a **proved one-directional
  implication** (`isDigitsOnly → isCanonical`), **not an equivalence** — a converse would
  be false, because the predicates answer different questions: `isCanonical` asks "is
  this the quotient's representative?", `isDigitsOnly` asks "is it the representative,
  spelled from the alphabet only?". Neither is stricter than the other. The reader's
  contract SHALL be stated over an explicit `some`: it yields `some n` exactly when
  `isDigitsOnly` holds **and** the lax fold yields `n`.

#### Scenario: A predicate's name matches what it tests

- **WHEN** a consumer reads the name `isReduced` at radix 10 applied to `"007"` and `"7"`
- **THEN** it is `false` for `"007"` and `true` for `"7"`, and a reader who expected
  "is this a legal numeral" is not misled, because `isNumeralSpelling` is the name for
  that question and both are documented side by side. The old names remain exported as
  aliases so no consumer breaks.

#### Scenario: The decimal convention is not applied to a hex grammar

- **WHEN** a consumer reads a hex group with `readNumeralDigits 16`
- **THEN** `"0007"` is accepted, while `numeralText 16` on the same bytes rejects it, and
  both behaviours are documented as intended: the canonicality rule is `dec-octet`'s, not
  `hexdig`'s.

### Requirement: The block isomorphisms are tied to the generic fold

Each existing per-base block isomorphism — which maps a fixed-size group of digit bytes to one
byte or block — SHALL be tied to the generic radix fold by a proved theorem. The block
isomorphisms SHALL be retained as fast paths rather than deleted.

The theorem SHALL be a **canonicity-filtered restriction**, not an equality: each block
`apply` accepts only canonical blocks, and two of them also reject a block whose value does
not fit their codomain. So the statement is the implication pair — a fold that yields `n` on
an accepted input agrees with the block's value, and a block result agrees with the fold —
and the proof obligation SHALL include each guard's effect.

**Both directions SHALL be stated at the block's own arity** — its literal digit vector — and
not over an arbitrary `List UInt8`. At the literal arity the arity condition is not
hypotheses to discharge but part of the statement, and an implementation that states it over
an arbitrary list SHALL add the length condition explicitly.

**A block whose digits can exceed its codomain SHALL carry the domain condition as an
explicit hypothesis** on the fold-to-block direction, and its rejection SHALL be stated as a
**separate** law rather than as a disjunct of the agreement theorem. The reason is the
paper's law: `PAPER.md` defines `apply : α → Maybe β` as a **function**, so a statement of the
form `apply = some … ∨ apply = none` is a case analysis on a result, not the law
`Just b → g b = Just a`. A partial isomorphism's domain is what the `Maybe` arrow models, so
the condition belongs in the hypothesis.

**Measured, the bases split two ways and the split is arithmetic, not a judgement call:**
base 2's eight bits, base 4's four quartets and base 16's two nibbles each reach exactly
`255`, so `n ≤ 255` follows from the digit bounds and the strong form holds with no
hypothesis. Base 8's three octal digits reach `511` and base 10's three decimal digits reach
`999`, so `"777"` and `"999"` are numerals the fold accepts (`some 511`, `some 999`) and the
blocks reject (`none`). For those two the domain condition is a hypothesis and the rejection
gets its own law.

The rejection law SHALL state the **complete** characterisation, not merely a sufficient
condition: for bases 8 and 10 a block succeeds **exactly when** its value is at most `255`,
which makes the rejection law an iff about the block's domain rather than one half of it.

**All seven** block isomorphisms SHALL be covered, base 10's included; excluding it from the
power-of-two grouping is a classification, not an omission.

**For bases 32 and 64 the tie SHALL be stated over the block's pad-free form, and the
restriction SHALL be described as a canonicity divergence rather than an arity formality.**
The pad byte `=` is outside the fold's alphabet, so a short-tail block is accepted by the
block isomorphism and unreadable by the fold — measured, `b64BlockApply [90,103,61,61]`
(`"Zg=="`) is `some [102]` while `toNat 64` on the same bytes is `none`. The tie therefore
holds on the block's **image**, not on every input it accepts, and both directions SHALL say
so rather than implying the functions agree everywhere.

The generic fold SHALL NOT be applied across the padded bases' terminal-tail layer: base 32
and base 64 encode a length class there, and a minimal-width numeral has none. The theorems
covered by this requirement are over the block layer only.

#### Scenario: A block iso agrees with the fold

- **WHEN** a block of `k` digits is converted by a base's block isomorphism and by the
  generic fold restricted to those `k` digits
- **THEN** the two agree on inputs the block iso accepts, by a proved theorem, so a change to
  either is a build failure rather than a silent divergence.

#### Scenario: A canonicity guard is not silently dropped

- **WHEN** a digit string is accepted by the generic fold but rejected by the block
  isomorphism (base 64's re-encode guard, or an octal block denoting `511`)
- **THEN** the theorem states the implication in the direction that holds and does not claim
  the two functions agree on that input — a bare equality would be false here.

#### Scenario: An overflow block is rejected by a named law

- **WHEN** a block's digits denote a value above `255`
- **THEN** the block isomorphism returns `none`, stated as its own theorem, so the rejection
  is proved rather than left as an observed behaviour.

#### Scenario: The tie is stated at the block's arity

- **WHEN** the agreement theorem is written for a base
- **THEN** it names the block's literal digits, so the arity cannot be wrong — and a reader
  porting it to an arbitrary list must supply the length condition themselves.

#### Scenario: The tie is mutation-tested

- **WHEN** a block isomorphism's digit order is perturbed
- **THEN** the proved theorem fails, demonstrating that it constrains the block iso and is not
  satisfied vacuously.

#### Scenario: Padding is not read as a numeral

- **WHEN** a padded base-32 or base-64 encoding is converted to a number
- **THEN** that composition is out of scope for this requirement; the block-only theorem does
  not license folding a terminal-tail spine, and no theorem claims it does.

#### Scenario: A padded short-tail block is outside the tie

- **WHEN** the block isomorphism is applied to a short-tail block such as base-64 `"Zg=="`
- **THEN** the block accepts it and the fold does not, and the tie's statement is over the
  block's image so it claims nothing about that input — the divergence being the pad byte,
  which is outside the fold's alphabet, not a difference in arity

### Requirement: Case-insensitivity is a pre-pass, not a second isomorphism

Where a base's alphabet contains no lowercase symbols and a decoder is expected to
accept lowercase input, the package SHALL supply case-insensitivity as a **total
idempotent pre-pass** on the input bytes, applied before the existing strict decoder.
The isomorphism SHALL run from normalised text to the value; the pre-pass SHALL NOT be
folded into the isomorphism and the strict inverse law SHALL NOT be relaxed.

The pre-pass SHALL be a single `UInt8 → UInt8` map lifted pointwise to the byte string,
proved idempotent, and composed with the existing decoder via the core package's
`Normal`/`Normalizer` mechanism rather than re-derived per base.

A base SHALL NOT gain a bespoke case-folding tier of its own where the core already
supplies the general mechanism: a decoder of the form
`decodeNormal normalizer strictIso` requires only the normaliser's idempotence proof
and the encoder-emits-a-normal-form obligation.

#### Scenario: Lowercase hex decodes through the pre-pass

- **WHEN** a base16 decoder is given a lowercase numeral (`6f`) and its uppercase form
  (`6F`)
- **THEN** both return the same value, because the lowercase form is uppercased before
  the strict decoder runs.

#### Scenario: The pre-pass is idempotent

- **WHEN** the case pre-pass is applied twice
- **THEN** the second application changes nothing, so the pre-pass is a normaliser in
  the core package's sense and can be used with `decodeNormal`.

#### Scenario: The strict decoder is unchanged

- **WHEN** the strict decoder is given lowercase input
- **THEN** it still rejects it, because the widening lives in the layer above; no
  existing law (`roundtrip`, `decodeFull_canonical`, `decode_encode_inverse`,
  `encode_injective`, the `_char` family) is restated or weakened.

### Requirement: A pre-pass is applied only where case is not data

A case pre-pass SHALL be applied to a base only when that base's alphabet contains no
lowercase symbols. Where lowercase letters are alphabet members in their own right —
each denoting a distinct value — uppercasing SHALL NOT be applied, because it maps a
valid input to a **different valid value** rather than to the same one.

The distinction SHALL be recorded per base with the measurement that settles it, so a
later reader cannot add the pre-pass to a base where it corrupts data.

For Base64 specifically: the alphabet uses all 64 symbols, including 26 lowercase
letters, so a base64 payload's case carries value information. Base64 SHALL retain its
exact alphabet and SHALL NOT gain a case-insensitive decoder.

#### Scenario: Base64 is excluded because its case is data

- **WHEN** the case pre-pass is considered for base64
- **THEN** it is rejected, and the exclusion is backed by a measurement showing that
  uppercasing a base64 payload changes the decoded value (for example `TWFu` decodes
  as `Man` while `twfu`, whose letters are all valid base64 symbols, decodes to a
  different value).

#### Scenario: Bases without letters need no pre-pass

- **WHEN** a base whose alphabet is digits only (2, 4, 8, 10) is considered
- **THEN** no case pre-pass is added, because there is no case to fold.

### Requirement: A stated conformance obligation cites the specification's own wording

Where the package justifies an implemented behaviour by an external specification, the
justification SHALL quote that specification's actual normative wording, and SHALL
distinguish a requirement (`MUST`) from a permission (`MAY`). A behaviour the
specification permits rather than requires SHALL be described as an optional
convenience, not as conformance the package owes.

A conformance claim SHALL NOT rest on an unsourced paraphrase: the package's
documentation of an external standard SHALL be traceable to the standard's text.

#### Scenario: A MAY is not presented as a MUST

- **WHEN** the package documents case-insensitive Base16 decoding
- **THEN** it cites RFC 4648 §8's own wording — that base 16 encoding does not require
  case insensitivity and that decoders may accept lowercase — and describes lowercase
  acceptance as an optional convenience rather than a requirement it is obliged to
  meet.

#### Scenario: The decoder is conformant without the convenience

- **WHEN** the strict uppercase-only decoder is considered against RFC 4648 §8
- **THEN** it is conformant, so removing the case pre-pass would not make the package
  non-conforming; the pre-pass is a feature choice with a stated cost.

### Requirement: A terminator-delimited numeral is served as a run

Where a format's numeral has its width determined by a **byte property** rather than by
position, the package SHALL serve it as a run with a terminator, not as a positional radix.

The run's **shape** SHALL be a maximal high-bit-set prefix followed by its terminator,
and the package SHALL state that no `Run`-then-terminator composition is available in the
repetition layer, so the run is not expressed through it. `codec`'s derived run is a
`takeWhile` with no terminator and no composition of the two exists; asserting the shape
while claiming a composition the layer cannot express would be a `SHALL` the code cannot
meet, and this requirement records the measurement rather than the aspiration.

The fold's domain SHALL be the numeral's **members followed by its terminator**, high bits
masked — not the members alone. The package SHALL NOT claim such a numeral's value is its
positional fold at any radix.

Where the package also offers a path that computes the numeral in a **single pass**, that
path SHALL be proved to agree with the run decomposition on every input the package
accepts, and the agreement SHALL be stated as a theorem rather than recorded in prose. A
faster path that is not tied to the proved decomposition SHALL NOT be shipped, because a
second definition of the format is a second thing that can be wrong. The run decomposition
SHALL remain available; the faster path SHALL be an addition beside it, not a replacement,
so that the laws stated over the decomposition stay stated over it.

#### Scenario: A continuation run terminates on a clear high bit

- **WHEN** a sequence of bytes each with the high bit set is followed by a byte with the
  high bit clear
- **THEN** the run's members are exactly the high-bit-set prefix and the terminator is the
  first clear-high-bit byte, so the numeral's width is a property of the bytes rather than
  of a radix parameter.

#### Scenario: A single-pass decode agrees with the run decomposition

- **WHEN** a consumer calls the single-pass decode on any input the package accepts
- **THEN** it returns the same value and the same consumed length as the run
  decomposition, and that agreement is a theorem in the axiom gate — so a divergence on any
  input is a build failure rather than a difference a consumer discovers.

#### Scenario: The single pass takes the library's own substrate

- **WHEN** a caller holds a length-indexed byte string rather than a list of bytes
- **THEN** the package decodes it without requiring the caller to materialise an
  intermediate list first, so the entry point is the same shape as every other decode path
  in the package rather than the one exception.

#### Scenario: A measured path is measured, not asserted

- **WHEN** the package makes a statement about the faster path's cost
- **THEN** the statement comes from a benchmark lane that also value-checks the path
  against the proved one and asserts that its measurement varies with its input — so a
  hoisted or eliminated call fails the lane instead of producing a favourable number.

### Requirement: A terminated numeral's fold is pinned before it is proved

The package SHALL state, as **theorems**, both the format's boundary vectors at which the
shift-fold and the positional fold agree and a vector at which they **disagree**, so that
a definition that happens to agree with the positional fold on a given vector cannot be
mistaken for the same function.

The package SHALL NOT rely on their agreement at any vector. The disagreement SHALL be
stated as a theorem rather than recorded in prose, because a prose record of a measurement
is not a check.

The package SHALL state its **width contract** as a theorem rather than leaving an
unbounded result unremarked: the value of a numeral whose run has `k` members SHALL be
proved below `128 ^ (k + 1)`, so a consumer with a fixed-width wire format can join that
bound to its own limit. The package SHALL NOT itself impose a width — it has one layer,
and a limit imposed here would be a limit the package cannot enforce. It SHALL state that
it has none, so a consumer cannot mistake silence for a bound.

The package SHALL return the **consumed length** of a numeral, or prove it, so that a
numeral is a cursor advance rather than a fact about a prefix: a consumer SHALL be able to
determine how many bytes a decode consumed without re-deriving the split. The consumed
length SHALL be proved positive, so a stream loop built on it terminates.

#### Scenario: The width is stated, not assumed

- **WHEN** a consumer needs the value of a numeral in a fixed-width format
- **THEN** the package provides a theorem bounding the value by the run's member count
  (`varintValue_lt`: a run with `k` members decodes below `128 ^ (k + 1)`), and states that
  it imposes no width of its own — so a caller must join the bound to its own limit rather
  than inheriting one. An unbounded result with no stated bound SHALL NOT be the package's
  position.

#### Scenario: A decode consumes a positive, computable number of bytes

- **WHEN** a numeral is decoded
- **THEN** the number of bytes consumed is determined by the run (`ms.length + 1` for
  members `ms`), is **positive** (`varintRun_consumed_pos`), and the remainder is available
  (`varintRun_consumed`), so a consumer can advance a cursor without re-deriving the split.

#### Scenario: The value is a shifting fold, not a positional one

- **WHEN** the numeral's seven-bit groups — the members **and** the terminator, high bits
  masked — are folded to a number
- **THEN** each group is shifted by seven times its position from the **least** significant
  end, so that the byte list `[0x81, 0x01]` gives the group list `[1, 1]` (a `List Nat`,
  `group` of each byte) and the value `129`; the value is stated by a dedicated fold, not by
  the positional `toNat` at any radix.

#### Scenario: The terminator's bits are part of the value

- **WHEN** the fold's domain is stated
- **THEN** it includes the terminator, so that `[0x81, 0x01]` and `[0x81, 0x00]` — which
  share their members — take different values, `129` and `1`; folding the members alone
  would lose the final group and make both `1`.

#### Scenario: The folds are shown to differ where they differ

- **WHEN** the record of agreement is stated
- **THEN** it names a vector where the two **definitions** give different numbers. The
  byte list and its group list are different objects and SHALL be labelled as such: the
  canonical encoding of `16384` is the byte list `[0x80, 0x80, 0x01]`, whose **group**
  list is `[0, 0, 1]`; `toNat 128` applied to those **bytes** gives `1` and the shift-fold
  gives `16384`. The simplest non-palindromic witness is `[0x81, 0x00]` (groups `[1, 0]`),
  where the same two give `128` and `1`. The two folds agree whenever the group list is
  palindromic, so an all-equal-group witness would prove the opposite of the claim — and a
  row that labels a byte list with another byte list's group list would prove nothing.

### Requirement: A base's whole-input decoder is reachable without assembling its witness

A `basen` base SHALL be decodable whole-input by a call that names the base and nothing
else. The consumer SHALL NOT be required to pass an element description, a productivity
witness, a block/tail split, or the terminal-tail `Codec` — those are properties of the base
and SHALL live in the base's own value.

This is an **interface** requirement, not a mathematical one: the underlying decoder is the
same function either way. The requirement SHALL NOT be satisfied by a dispatcher on a
runtime radix index — there remains no `Base` inductive and no `encode (b : Base)` /
`decode (b : Base)`.

#### Scenario: A consumer holds a base, not its parts

- **WHEN** a consumer decodes a byte string with base64
- **THEN** it applies the decoder to a single base64 value and a `Bytes n`, and passes
  neither the block element nor the tail element nor the block's productivity witness. The
  padded bases' block/tail composition and its `≤ 1` tail commitment stay inside that value.

#### Scenario: The padded entry is the committed decoder, not a twin

- **WHEN** the padded entry's decoder is compared with the committed whole-input decoder
- **THEN** they are **equal as functions**, established by a proved equation, so a consumer
  cannot be reading a second implementation that drifts from the one the rejection laws are
  stated over.

#### Scenario: No radix index appears

- **WHEN** the entry points are enumerated
- **THEN** each takes the base's own value as an argument; none takes a `Nat` radix, a
  `Base` constructor, or any other runtime index. A consumer selects a base by holding a
  different value, exactly as it does today.

### Requirement: A numeral reader is parameterised by the grammar's arity, not by the radix's canonicality

`basen` SHALL provide a numeral reader whose contract is **the digits and the arity**,
with no canonicality rule, because the wire grammars a text parser meets are not
positional-decimal and do not forbid a leading zero.

`numeralText` imposes `trimFor`'s canonicality at **every** radix, so
`numeralText 16 "0007"` is `none` — while `"0007"` is a legal IPv6 group, and RFC 3986's
`hexdig` production has no leading-zero rule at all. The strict reader built for text
parsers therefore could not be used by the parser for the internet's second-commonest
numeral, and the workaround a consumer must write bypasses the library entirely.

The canonicality rule SHALL remain available, and its scope SHALL be stated at the
declaration: it is a **decimal** convention (`dec-octet` forbids a leading zero), not a
property of numerals.

#### Scenario: A hex group with leading zeros reads

- **WHEN** `readNumeralDigits 16 4` is applied to the bytes of `"0007"`
- **THEN** the result is `some 7`. The arity is checked (1 to 4 digits) and the
  alphabet is checked, and no canonicality rule is applied.

#### Scenario: A decimal octet is bounded by the caller, not the library

- **WHEN** `readNumeralNat 10 3 255` is applied to the bytes of `"010"`
- **THEN** it is rejected — because `"010"` is not the canonical decimal spelling — and
  the same call on `"255"` yields `some ⟨255, _⟩` and on `"256"` rejects on the **value
  bound**. The reader is the grammar's, and `dec-octet`'s own rules are stated where a
  consumer meets them.

#### Scenario: The canonical reader's scope is stated at its declaration

- **WHEN** a consumer reads `numeralText`'s docstring
- **THEN** it says that its canonicality rule is a positional-decimal convention, that
  it is therefore **not** the reader for `hexdig` or for any non-decimal wire
  production, and it names `readNumeralDigits` as the alternative. The reader is not
  removed; its domain is made explicit.
