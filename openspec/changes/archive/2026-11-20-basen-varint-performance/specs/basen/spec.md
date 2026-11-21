# Spec Delta — `basen`

## MODIFIED Requirements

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
