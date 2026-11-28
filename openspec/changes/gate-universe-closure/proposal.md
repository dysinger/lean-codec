# Proposal — `gate-universe-closure`

## Why

The `gate-and-coverage` reviewer audited whether the axiom gate would notice a regression
tomorrow. Its verdict:

> The partition, the staleness checks and the both-direction arms are in good shape — every
> other removal step is recorded. **Two things escape, and both are spec-versus-code:**

1. **`isInternalDetail` is a name filter that removes 1025 `basen` theorems and 165
   `basen` defs from the universe, and no arm reports it.** Its own docstring calls it
   "not a declination", which is the claim to test: a filter that removes 1025 items is
   the largest removal step in either gate, it is name-based (so it fails silently by
   construction, exactly like `isDerivedDefName` dropping `Iso.prod`), and it removes
   more than the gated set contains. This is instance sixteen of the class.

2. **`basen`'s live spec promises a theorem that does not exist.**
   `spec.md:515-519` states: "a byte list encoded by `encodeHex` and decoded by
   `decodeHexFold` gives that byte list back — `encodeHex bs = some ⟨n, s⟩ →
decodeHexFold s = some bs`". The composition **does not exist**; the only two
   `decodeHexFold` laws are `_of_fixed` (identity on uppercase input) and `_lowercase_eq`
   (two equal cases). The statement **elaborates** — it is well-posed, provable, and
   absent.

Three further spec-versus-code defects, each verified:

3. **A single `=`-padded base32 block is accepted as a data block.** Measured:
   `decodeFullB32 "MZTA===="` → `some [102, 102]`, while two of them → `none`. The block
   layer accepts a shape the encoder never emits, **and no scenario or law states it** —
   while the just-synced scenario says "the rejection laws are stated over" that function.

4. **`basen/spec.md:553-562` credits the `_members` laws with a property no `_members` law
   can see** ("listing a base in both [lists] fails the build"). The design note says the
   opposite: only the cross-list law sees it, and that was measured.

5. **`RunThenTail.arity` is constrained by no law.** Both "equality laws" are green under
   **any** `arity`, so the field is a parameter with no specification. The repo's own
   `§3` record says flipping it `1`→`2` breaks the proof — which means the **proof** uses
   it and no **law** states it.

**Why this is a changeset and not a bug list.** The gate is the thing that is supposed to
catch everything else in this batch. Two of these five are "the gate cannot see it", and
three are "the spec says something the code does not do". Both are the same failure: a
statement with no reader.

## What Changes

- **`isInternalDetail` becomes a reported removal step.** The gate SHALL print and
  **assert** the count it removes, per name-pattern, on both sides (theorems and defs),
  and each pattern SHALL have a recorded reason. A name filter with 1025 removals and no
  census is the largest unaudited step in the gate.
- **The gate audits its own filter.** `isInternalDetail` is used by
  `derivedPatternAudit`, so the audit's _own_ input is filtered by the thing it audits
  (`GC-N7`). The audit reads the unfiltered walk.
- **`decodeHexFold ∘ encodeHex` is proved** — the spec's scenario becomes true, in two
  lemmas, `[propext, Quot.sound]`-only.
- **The padded-block shape is decided and stated**: either the single `=`-padded block is
  rejected by the whole-input decoder, or the spec states that it is accepted and why. It
  is **not** left as an undocumented accepted shape.
- **The `_members`/cross-list attribution is corrected**, and the `arity` field gains the
  law it lacks.

**Not changed:** no surviving theorem's statement. This change **adds** laws and **fixes
the spec where the spec is false**; where the code is the thing that should change (the
padded block), the decision is recorded in `design.md` before the code moves.

## Capabilities

### New Capabilities

None.

### Modified Capabilities

- `codec/axiom-gate`: one requirement MODIFIED ("A completeness claim over the gate's
  universe is checked, not grepped") and one ADDED (`A name filter reports what it
removes, by pattern`).
- `basen`: two requirements MODIFIED ("A base's whole-input decoder is reachable without
  assembling its witness" — gains the `arity` law — and "The run-value enumeration cannot
  silently shrink" — attribution corrected), one ADDED (the padded-block decision).

## Impact

- **Code:** `lean-codec/Axioms.lean` (the filter census and the audit fix),
  `lean-basen/Axioms.lean` (the same, plus pins), `BaseN/Base16.lean` (the composition),
  `BaseN/Base32.lean` and `BaseN/Common.lean` (the padded-block decision),
  `BaseN/RunInstances.lean` (the `arity` law).
- **Gate:** this change **moves the constants** — new laws and new assertions. Expected.
- **Ordering:** after `docs-truth-closure` (which installs the prose-reading arm) and
  independent of the rest. If the padded-block decision changes base32's accepted
  language, it is a **behaviour** change and must not share a commit with a count change.
