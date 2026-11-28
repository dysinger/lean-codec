# Spec Delta — basen

## ADDED Requirements

### Requirement: A padding block is either part of the language or rejected by the whole-input decoder

Where a base's block layer accepts a padded block shape, the **whole-input decoder** SHALL
either reject it or accept it as part of the language, and the specification SHALL state
which. A shape that the block layer reads as data while the whole-input decoder accepts it
in one position and rejects it in another SHALL NOT stand undocumented, because a consumer
reading the decoder's type has no way to discover the asymmetry.

This is not a style rule. Measured, before this requirement:

| input                               | `decodeFullB32`       |
| ----------------------------------- | --------------------- |
| `"MZTA===="` (one `=`-padded block) | **`some [102, 102]`** |
| `"MZTA====MZTA===="` (two of them)  | `none`                |

The asymmetry's cause is real and is worth stating: `decodeRepeat b32BlockElem` returns one
decomposition whose block list is **empty** — the run consumed nothing — so the entire
eight-byte input is handled by the **tail**, which accepts a 4-byte `=`-padded shape. Two
such blocks cannot be one tail, so they are rejected. **The acceptance is a property of
where the input lands, not of a rule.**

#### Scenario: One padded block does not decode silently

- **WHEN** `decodeFullB32` is applied to exactly one `=`-padded block
- **THEN** the result is the one the specification states — `none` if the language
  excludes the shape, or a documented value with a law saying so. What it SHALL NOT be is
  an accepted value that no scenario mentions.

#### Scenario: The two-block case and the one-block case agree

- **WHEN** a shape is accepted for one block and rejected for two
- **THEN** the specification states the rule that produces the difference, so a consumer
  can predict it. "It depends which part of the composition the bytes reach" is a fact
  about the implementation; the language the decoder accepts is a fact about the base.

#### Scenario: A rejection law is not claimed to cover an accepted shape

- **WHEN** a scenario says the rejection laws are stated over a decoder
- **THEN** every shape the decoder accepts is either within the encoder's image or is
  named as an accepted extension. A reader told the rejection laws are stated over a
  function will assume its accepted set is the encoder's.

## MODIFIED Requirements

### Requirement: A base's whole-input decoder is reachable without assembling its witness

A `basen` base SHALL be decodable whole-input by a call that names the base and nothing
else. The consumer SHALL NOT be required to pass an element description, a productivity
witness, a block/tail split, or the terminal-tail `Codec` — those are properties of the base
and SHALL live in the base's own value.

This is an **interface** requirement, not a mathematical one: the underlying decoder is the
same function either way. The requirement SHALL NOT be satisfied by a dispatcher on a
runtime radix index — there remains no `Base` inductive and no `encode (b : Base)` /
`decode (b : Base)`.

**A field the value carries SHALL be constrained by a law, or it is a parameter with no
specification.** `RunThenTail` carries an `arity` bound on its terminal tail. Both of its
"equality laws" are green under **any** value of that field, so the field is part of the
value's type and no part of its meaning. Flipping it `1`→`2` breaks _a proof_ — which shows
the proof uses it and shows that no law states what it is for.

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

#### Scenario: A carried field is constrained by a law

- **WHEN** a base's value carries a bound (`RunThenTail.arity`)
- **THEN** a law states what the field means — a decoded tail's length is within it — so a
  value with a different bound is distinguishable by a theorem rather than only by whether
  a proof happens to use it.

### Requirement: The run-value enumeration cannot silently shrink

The package SHALL enumerate its run values from **one source**, so that a base without its
whole-input value is a build failure rather than a shorter list.

Because the package carries **two** run shapes (`Run` for the five fixed-width bases,
`RunThenTail` for the padded pair), the enumeration is **two** `List`s, each with an asserted
length and asserted membership in the form `RadixTie.radixInstances` already uses for the
seven radix witnesses, **plus a cross-list assertion** that the two name lists are disjoint
and together name exactly the seven bases. A single list over both shapes is not used: a sum
type would let a `Run` value occupy a `RunThenTail` slot or vice versa, and neither
membership law would see it.

**The cross-list law SHALL be credited with what it catches, and the membership laws with
what they catch.** A membership law reads one list; it cannot see a base present in both.
The scenario below states which law refuses which mutation, because attributing the
double-listing to `_members` tells a reader the wrong law is protecting them.

#### Scenario: All seven bases are present

- **WHEN** a consumer imports `BaseN`
- **THEN** the seven per-base modules are all available (not spread across multiple
  packages or absent), each exposing a `Codec` value and its run triple.

#### Scenario: The RFC 4648 bases match the RFC

- **WHEN** base16, base32, or base64 encode a byte string
- **THEN** the output uses the RFC 4648 alphabet (base16 `0-9A-F`; base32 `A-Z2-7`;
  base64 `A-Za-z0-9+/`) with the RFC's padding rules.

#### Scenario: The run-value enumeration cannot silently shrink

- **WHEN** the package's run-value enumerations are read
- **THEN** the five fixed-width bases are named in one asserted list (length 5, membership by
  name and by value) and the padded pair in a second (length 2, likewise). So deleting an
  entry from either list, or adding a base without one, fails the build instead of producing
  a shorter enumeration — and each of those mutations is caught by `_names`, `_length` and
  `_members` together.

#### Scenario: A base listed in both lists is caught by the cross-list law

- **WHEN** a base appears in the fixed-width list **and** the padded list
- **THEN** `allInstances_cover` — the cross-list equality against the literal seven names —
  refuses, and the `_length` literal refuses if the duplication changed a length. A
  `_members` law does **not** refuse: it reads one list and the duplicate is true of both.
  Stating this is the point, because the specification previously credited `_members` with it.

#### Scenario: The cross-list law is the one a single list could not replace

- **WHEN** the two lists are read as one concatenation
- **THEN** the coverage equality pins the concatenation's order as well as its set, and it
  is stated as an equality rather than a permutation because a permutation over a list
  leaks `Classical.choice` under `decide`.
