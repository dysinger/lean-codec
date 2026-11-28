# Spec Delta — codec/axiom-gate

## MODIFIED Requirements

### Requirement: Every constant kind in the gate's namespace is either gated or counted

The gate SHALL define what it means by its universe for **every** `ConstantInfo`
constructor, not for the two it happens to walk. Where a constant kind is deliberately
excluded from the gated set — `opaque` and `axiom` declarations have no proof body to
footprint-check — the gate SHALL count the excluded constants and **assert** the count
against a named constant, so "zero" is a check rather than a measurement a reader has to
notice.

A constant kind that is in neither the gated set nor a printed count SHALL be treated
as a hole in the gate, because an authored `opaque` is a law-shaped claim and is
invisible to every arm. The exclusion list SHALL NOT be the mechanism that hides such
a constant: an exclusion is for a measured departure from the axiom discipline, not for
a constant the universe never enumerated.

**Printing is not asserting, and this project has measured the gap.** The census arm
was deliberately left as a `logInfo`, on the reasoning that a researcher wants to see
the numbers move. The cost of that choice is now on the record: the figures it printed
(`thmInfo 771`, `defnInfo 348`) were transcribed into the module header and there
drifted to `771`/`348` against an environment of `793`/`353`, because **the only
consumer of the printed value was a human who had already stopped reading the log.**
The kind census therefore prints **and** asserts. The `induct`/`ctor`/`rec`/`quot`
split is asserted as well, since a split that is correct today and unasserted is the
latent version of the same defect.

#### Scenario: An unexamined constant kind is reported

- **WHEN** a constant in the gated namespaces has a kind the gate does not walk
  (`opaque`, `axiom`)
- **THEN** the build asserts the count against `expectedOpaque`/`expectedAxiom`, so a
  non-zero count fails the build rather than being a line in a log nobody reads, and
  the header's statement that the universe is "every constant in the namespace" is
  either true or explicitly qualified.

#### Scenario: A deliberate exclusion is a count, not a silence

- **WHEN** a constant kind is excluded from footprint checking by design
- **THEN** the gate states that decision and asserts the number of constants affected,
  rather than omitting the kind from the walk and leaving it unreported.

#### Scenario: A printed figure that a document transcribes

- **WHEN** the gate prints a number with no assertion behind it
- **THEN** either the number gains an `expected*` constant, or no document may restate
  it. The `thmInfo`/`defnInfo` census is the measured instance: printed, transcribed
  into the header, and stale by 22 and 5 with every arm green.

#### Scenario: An asserted split, not only an asserted total

- **WHEN** the census reports both a total and its decomposition by kind
- **THEN** both are asserted. A total that closes over parts nobody asserts is exactly
  the shape `basen`'s theorem-allowlist decomposition had (`46 + 14` stated, `49 + 11`
  measured, gravity of the error concealed by a correct total).
