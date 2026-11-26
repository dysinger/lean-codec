# Spec Delta — basen

## MODIFIED Requirements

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

## ADDED Requirements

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
