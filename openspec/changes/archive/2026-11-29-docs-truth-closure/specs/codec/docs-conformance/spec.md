# Spec Delta — codec/docs-conformance

## ADDED Requirements

### Requirement: A number the build can read is read by the build

A number stated in a repository document and derivable from the tree SHALL be **read
from the source and compared with the environment on every build**, not merely
_derivable_ by a reader who thinks to run a command.

"Derivable" and "derived" are different guarantees, and this project has measured the
difference: `codec`'s `headerNumbers` asserted constants while reading no document at
all, so its "Current state" table said `427 = 345 + 82` against an environment of
`447 = 365` behind a green gate; `basen`'s read its own prose but asserted no
block count, so "698 blocks against 691 `gatedNames`" survived at `711 / 704` because
`698 − 691 = 7` was arithmetically self-consistent. **A number that is internally
consistent reads as measured, and nobody checks it.**

A number that a build **cannot** read SHALL be deleted in favour of a pointer to the
command that produces it. A remembered number is a liability, not documentation.

#### Scenario: A stale table in a gate's own header

- **WHEN** a count in an `Axioms.lean` header disagrees with the environment
- **THEN** the build fails naming the figure and both values, in the repository that
  owns that header. This SHALL hold for the theorem partition, the definition
  partition, the block count against `gatedNames`, and the `ConstantInfo` census.

#### Scenario: A document's scope claim contradicts the tree

- **WHEN** a README states what the package does or does not contain
- **THEN** a build check reads that statement and compares it with the exported surface,
  or the statement is phrased as a pointer rather than as a claim. `lean-basen`'s
  README said "there is no `Nat`/`Int`-valued codec anywhere in this tree" while
  `numeralIso` and `numeralText` both return `Nat`.

#### Scenario: The reading arm is mutation-tested

- **WHEN** the reading arm is exercised by editing one digit of a bound number
- **THEN** the build fails naming that figure. An arm that has not been mutated is not
  a check; this project's own rule, applied here because the defect it closes was
  produced by arms that were never mutated in this direction.

#### Scenario: Prose that names a figure by rule, not by value

- **WHEN** a paragraph describes a decomposition ("46 suffix-dropped + 14 hand-reviewed")
- **THEN** each part is asserted separately, not only the total. `basen`'s allowlist
  decomposition summed correctly to `60` while its parts were `49 + 11`; a total-only
  assertion cannot see that, which is why the parts are asserted.

## MODIFIED Requirements

### Requirement: A count in documentation is derivable by a command

A count stated in documentation — how many theorems, how many laws a family has, how many
projects of a kind — SHALL be either generated from the tree or accompanied by the command
that produces it, **and where the count sits in a document a build can read, it SHALL be
compared with the environment at build time rather than left derivable**.

A short list presented as an enumeration is a completeness claim, and a completeness claim
that no command produces fails silently: it is not wrong-looking, it is merely short.

#### Scenario: An enumeration is short by one

- **WHEN** documentation enumerates a set the tree also exposes ("the six law families",
  "the eight combinators")
- **THEN** either the count is derived from the tree at build time, or a command in the
  document reproduces it, so a missing member is visible to the reader who checks.

#### Scenario: A count is derived but not compared

- **WHEN** a count in a repository document can be computed from the environment
- **THEN** the build computes it and fails on disagreement. Deriving it _without_
  comparing it is the state that produced a table twenty theorems stale behind a green
  build, and it SHALL NOT be treated as satisfying this requirement.

#### Scenario: A document count with no command behind it

- **WHEN** a count in documentation is neither generated nor reproducible by a command
- **THEN** it is removed and replaced by a pointer. `AGENTS.md`'s "26 more `codec`
  changes" reproduced under no reading of the history, and a number nobody can
  re-derive reads as measured and is not — which is worse than an absent number.
