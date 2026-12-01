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
