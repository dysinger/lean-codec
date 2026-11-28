# Spec Delta — codec/docs-conformance

## ADDED Requirements

### Requirement: A claim about the paper quotes it, or does not attribute

A document that states what an external reference — `PAPER.md`, a specification, an RFC —
says SHALL either quote the passage it rests on, in a form a build can locate in that
reference, or SHALL not attribute the claim to the reference at all.

An attribution is a checked-looking claim about a document no build compiles. A false
attribution is therefore **worse than a missing theorem**, because a theorem's absence is
discoverable and a wrong attribution is cited as settled. This project measured one:
`README.md`'s `[W3]` said "the paper conjectured `huniq` derivable and Lean refutes it",
and `grep -c huniq PAPER.md` is `0`. The refutation was real; the conjecture was invented,
in the sentence a porter would cite as _the paper's_ error.

An impossibility claim is the sharpest case, because "the escape fails the universe
check" tells a portered reader not to attempt it. `[S6]` made exactly that claim and ten
lines of the escape **elaborate clean**; the real obstruction was elsewhere.

#### Scenario: A quoted claim is located in the reference

- **WHEN** a document states that the paper conjectures, defines, or requires some
  property
- **THEN** either the quoted passage occurs in `PAPER.md` and a check asserts its
  presence, or the sentence is rewritten to describe this implementation's own finding.
  `[W3]`'s refutation is kept as `codec`'s result and the paper is no longer credited
  with a conjecture it never makes.

#### Scenario: A cited declaration carries the claim it is cited for

- **WHEN** a document cites a theorem as the evidence for a statement
- **THEN** that theorem's own docstring states the same thing. `[W3]` cited
  `huniq_not_derivable` for a claim that theorem's docstring says it does not carry.

#### Scenario: An impossibility claim is attempted and recorded

- **WHEN** a document states that some construction cannot be done, or fails a check
- **THEN** the attempt SHALL exist — as a probe cited in place, or as the theorem that
  rules it out — so a reader can see which obstruction bit. `[S6]`'s "fails the universe
  check" was falsified by ten lines; the true obstruction is termination, which `[D7]`
  then states.

#### Scenario: The attribution arm fails when it cannot find its quote

- **WHEN** the check looks for a passage a claim quotes and does not find it
- **THEN** the build fails naming the claim. A check that skips a citation it cannot
  locate is the `blind` vocabulary hole of `codec-audit-round-nine` wearing a new hat,
  and it reads as green.

## MODIFIED Requirements

### Requirement: A statement of a check's method matches the check

A sentence that describes _how_ a check works — its scope, its ordering, its comparison —
SHALL correspond to what the code does, and SHALL be either generated from the code or
backed by an assertion of the property it names.

**A sentence that describes what a declaration or a document _is_, where that description
is the only place the claim lives, is the same class of claim** and SHALL be held to the
same standard: it is either asserted, or it does not attribute.

Prose that names a method the code does not implement is the same defect as a false
theorem: the reader is told a guarantee exists. This SHALL NOT be closed by adding an arm
alone; the sentence and the code SHALL be made to agree, in one place.

A record whose stated scope is narrower than its contents is the same defect in the other
direction: `codec`'s `[Dn]` list calls itself "every place `codec` departs" while carrying
two entries that belong to `lean-basen` (`grep -rn 'numeralIso' Codec/` → 0 hits). A
scope word is a claim, and a claim whose stated path excludes what falsifies it is
indistinguishable, to a reader, from a true one.

#### Scenario: An ordering sentence is asserted by its effect

- **WHEN** documentation states that a matching list is consulted in a particular order
- **THEN** an assertion demonstrates that each entry in that list still produces its own
  result, so a reordering that changes the outcome is a build failure rather than a
  silently mis-labelled input.

#### Scenario: A scope word is checked against the environment

- **WHEN** documentation scopes a claim by a path, a namespace or a predicate ("every
  `Codec`/`Iso` theorem", "a `grep` of `Codec/`", "every place `codec` departs")
- **THEN** the claim's scope is either asserted from the environment the check actually
  walks, or the scope word is removed — because a scope whose stated path excludes the
  file that falsifies it is indistinguishable, to a reader, from a true claim.

#### Scenario: A record's contents match its stated scope

- **WHEN** a document calls itself the complete record of one package's departures
- **THEN** every entry belongs to that package, or the entry names the package that owns
  it and the record points there. Two entries in `codec`'s departures list are
  `lean-basen`'s (`ServesDigits`, `numeralIso`), while `[S3]` says core ships no format.

#### Scenario: The stated reason is the reason

- **WHEN** a document gives a reason for a design decision or for an omission
- **THEN** the reason given is the one that decides the question. `[D7]`'s stated reason
  for omitting `iterate` is a lesser one; the decisive obstruction is that the paper's
  `driver` does not terminate, which the termination checker rejects before any law is
  involved.
