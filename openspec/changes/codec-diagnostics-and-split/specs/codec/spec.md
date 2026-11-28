# Spec Delta — codec

## ADDED Requirements

### Requirement: A failure says where it failed

Every whole-input entry point SHALL have a diagnostic face returning the **position** of
the failure, proved to agree with the `Option`-shaped function it accompanies.

A bare `Option` is not an incomplete _proof_ — the partiality is the domain, and the domain
is a theorem. It is an incomplete _parser_: a consumer that hits `none` on a sixteen-byte
payload cannot say which field failed without re-walking the buffer by hand, which means
writing the decoder twice. Six distinct causes collapse to `none` today — wrong alphabet,
overflow, wrong arity, a non-canonical numeral, a blank, a truncated run — and the
foundation cannot distinguish them.

The diagnostic face SHALL be **beside** the `Option` function, never a replacement: the
`Option` surface is proved and is what the laws are stated over, and a diagnostic that
disagreed with it would be worse than none. Which is why the agreement is a **theorem**.

#### Scenario: A failure carries its cursor

- **WHEN** a byte string fails to decode whole-input
- **THEN** the diagnostic face returns an error carrying the offset at which no candidate
  could continue, so a consumer can name the field rather than re-walk the input.

#### Scenario: The diagnostic face agrees with the proved face

- **WHEN** the diagnostic decoder returns success
- **THEN** the `Option`-shaped decoder returns exactly that value, and when it returns an
  error the `Option`-shaped decoder returns `none` — both directions proved, so the
  diagnostic is not a second implementation.

#### Scenario: The cursor is the furthest reach, not the first failure

- **WHEN** several candidates fail at different offsets
- **THEN** the reported cursor is the furthest any candidate reached, because a parser
  reports how far it got, and the first failure is a property of the search order.

#### Scenario: A rejection reason is a value, not a proposition

- **WHEN** a numeral is rejected
- **THEN** the reason is an enumerated constructor (`notInAlphabet`, `leadingZero`, `blank`,
  `tooLong`, `overflow`) rather than a `Prop`, and a theorem states that the enumerating
  reader's `.toOption` is the existing reader — so a consumer can report _which_ rule bit.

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

**And the one-answer decoder SHALL have a diagnostic face**, so that "which parse did you
mean" and "why did you fail" are both answerable at the surface a consumer calls.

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
  of "decode", and the docstring states the commitment at the declaration. The
  naming convention SHALL be applied once, across the family, rather than to the
  members that happen to be noticed.

#### Scenario: Both faces are gated

- **WHEN** a diagnostic entry point is added
- **THEN** it carries its footprint block and its gate entry exactly as the `Option`
  function does; a diagnostic that is not gated is a second implementation by definition.
