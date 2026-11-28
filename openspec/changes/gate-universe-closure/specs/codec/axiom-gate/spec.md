# Spec Delta — codec/axiom-gate

## ADDED Requirements

### Requirement: A name filter reports what it removes, by pattern

A gate SHALL NOT remove declarations from its universe by matching their **names**
without reporting, per pattern, how many it removed and why the pattern is sound.

A name-based removal fails silently by construction: a declaration the filter drops is
indistinguishable, to every arm downstream, from a declaration that was never written.
This project has measured the class repeatedly (`isDerivedDefName` dropping `Iso.prod`
from a green gate), and its remedy has always been the same — make the removal a count,
decompose it by cause, and assert the count.

**A filter that removes more than the gated set contains is the largest step in the gate
and SHALL be treated as such.** `isInternalDetail` removed **1025** theorems and **165**
definitions from `basen`'s universe while `gatedNames` held 704; its docstring called the
removal "not a declination", which is a claim, not a fact, until an arm reports it.

The audit that checks such a filter SHALL itself read the **unfiltered** walk. A filter
whose audit is applied to its own filtered output is a check that answers to itself.

#### Scenario: A name filter's removal is a reported count

- **WHEN** the gate's universe is narrowed by a name predicate
- **THEN** the gate prints the number removed, per pattern, on both the theorem and the
  definition side, and asserts each against an `expected*` constant, so a widened pattern
  is a smaller number in a log that has become a build failure.

#### Scenario: The filter census includes patterns that match nothing

- **WHEN** a name pattern in the filter matches no declaration
- **THEN** that is reported and asserted too, because a dead pattern is how a filter
  silently stops removing what it was written to remove. `basen`'s pattern list omitted
  `"go"` — the very name the `brecOn.go` correction was about.

#### Scenario: The audit of a filter reads the unfiltered walk

- **WHEN** an arm audits the soundness of a name-based removal
- **THEN** its own input is the full walk, not the filtered remainder. An audit defined
  over what the filter left behind cannot see the filter.

#### Scenario: A removal more than the gated set contains is explained

- **WHEN** a filter removes a number of declarations larger than the gated set
- **THEN** the documentation says what those declarations are and why they are not laws,
  because a reader comparing `1025` removed against `704` gated will otherwise assume the
  gate covers a tenth of the library.

## MODIFIED Requirements

### Requirement: A completeness claim over the gate's universe is checked, not grepped

Where documentation states that a list of declarations is **complete** — "the full
list", "every value in the tree is one of these", "exactly two others" — that
enumeration SHALL be produced by walking the compiled environment, and the stated
count SHALL match the walk. A claim of completeness SHALL NOT rest on a textual search
of definition headers, because a search for a leading `def` misses declarations whose
signatures span lines and cannot see through a type alias.

The documentation SHALL distinguish a list of values a porting reader must reproduce
from an enumeration of every value the tree contains. Where the two differ, the
difference SHALL be stated rather than resolved by calling the shorter list complete:
values that exist only as counterexample witnesses are part of the environment and are
not part of the reproduction surface.

**A completeness claim about the code SHALL be distinguished from a completeness claim
about the specification**, and where the two disagree the specification is the one that
is wrong. A specification scenario that promises a theorem is a claim with no reader: no
arm walks the spec, so a scenario describing a law that was never proved is green in
every build. `basen`'s spec stated `encodeHex bs = some ⟨n, s⟩ → decodeHexFold s = some
bs`; the statement elaborates and no such theorem existed.

#### Scenario: A "complete inventory" is falsified by the environment

- **WHEN** documentation calls a table of definitions the complete inventory for a
  type, and walking the environment finds a public definition of that type in no row
- **THEN** the claim is a defect, and the table is restated to name the list's actual
  scope (what a porter must reproduce) or extended to cover every value.

#### Scenario: An enumeration claim states how it was obtained

- **WHEN** documentation asserts a count of declarations of some shape
- **THEN** the count comes from an environment walk and the text says so, rather than
  citing a pattern search that a multi-line signature or an alias defeats.

#### Scenario: A spec scenario promises a law that was never proved

- **WHEN** a specification scenario states that a named composition holds
- **THEN** the named theorem exists, or the scenario is corrected. A spec is read by
  consumers as a statement of what the library guarantees, and no build check currently
  compares it with the environment — so an unproved scenario is a promise nothing keeps.

#### Scenario: A credited law does not carry the property credited to it

- **WHEN** a specification attribute a behaviour to a named law or family
- **THEN** that law family actually sees the behaviour. `basen`'s spec credited the
  `_members` laws with catching a base listed in both enumerated lists; no `_members`
  law can see it, and the design note says only the cross-list law does.
