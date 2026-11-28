# Spec Delta — basen

## ADDED Requirements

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

## MODIFIED Requirements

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
