# Proposal — `performance-honesty`

## Why

The `performance` reviewer audited every committed figure against its lane, re-ran what it
could, and priced the C reference itself. **The host was at load ~51 throughout**, so it
quoted no absolute number as evidence and said so — which is the only honest way to do
this audit, and it is also the point.

Its finding is not "the code is slow". It is the sharper one:

> **The implementation's gap to C is structural and real; several of the numbers that
> describe it are not measurable by the lanes that print them.**

Four independent defects, each traced to code:

1. **A row is measured on a buffer that is not the buffer its comment describes.**
   `BaseN/Bench.lean:975` times a **five**-byte numeral; the comment above it
   (`:946-950`) describes a **nine**-byte one and claims the lane prints "both ways"
   (`ns/op` **and** per-step). `grep "ns/op\|per-step"` finds **one** unit printed. Three
   documents then transcribed the quantity the comment says exists and the lane never
   computes.

2. **The C reference allocates inside the timed window and the Lean lanes do not.** For
   the varint lane, `CRefVarint.c:98-108` allocates three `lean_object`s per call inside
   the measured region. So "Lean beats C" there compares a Lean decode against a C decode
   _plus_ an allocation the Lean side defers — a 39 ns difference inside a ~**190 ns**
   harness floor the lane never subtracts, against a C median whose own six-run spread is
   **1.6×**.

3. **A headline ratio compares one decode against eight passes of a different loop.**
   `10.22–11.31×` divides a whole decode of an `n/8`‑byte window by `idealCursor`'s cost
   over the whole `n`‑byte buffer. Per byte of buffer the two lanes are **1.3–1.4×**
   apart. The arithmetic is in the table; the _quantity_ is not one a reader would infer
   from the sentence.

4. **`Bench.lean` is 19 days behind the tree, on the pages it measures.** Committed cells
   still quote a program that two later commits changed (the `benchDecodeShapes` tail went
   from all-`1` to `i.val % 251`), and no check knows the vintage. `checks.bench` proves
   the binary links and its assertions pass — it cannot tell a current table from a stale
   one, which is exactly the "an unbuilt module is indistinguishable from one with no
   laws" shape one layer out.

**Why it matters now.** Every downstream library will be measured against these tables,
and the tables will be used to decide whether to optimise. A number nobody can reproduce,
compared against a term that includes the other side's allocation, is worse than no number:
it directs the next session's effort at the wrong cause.

## What Changes

- **Every figure is either reproducible by a named lane in this checkout, or deleted in
  favour of a pointer.** The `AGENTS.md` per-step triple (`137/117/91`) goes: no lane
  computes it, and the lane that exists prints `ns/op`.
- **The varint comparison is re-laned before any conclusion is drawn from it**: the C
  reference's output allocation moves outside the timed window (or the Lean side's is
  brought inside), the harness floor is measured and **printed**, and the comparison is
  stated as a ratio of like with like — or it is withdrawn.
- **The `10.22–11.31×` headline is restated as the per-byte quantity**, with the table
  that computes it, and the steps-to-steps form is labelled as what it is.
- **The bench's vintage becomes a checked fact**, not a claim: a `checks.storey`-style
  build check fails when a stamped table's vintage sha is not the last change to the
  modules it measures.
- **The three named causes of the gap are re-priced**, per the reviewer's measurement: the
  per-step `List`, the `attach.map` proof-term rebuild, and the accumulator. Where a cause
  was asserted and not priced, it is either priced or demoted to a hypothesis.

**Not changed:** no optimisation is attempted here. This change makes the measurements
honest; an optimisation change is worth writing only **after** the numbers can be trusted,
and it should cite this one's re-laned table.

## Capabilities

### New Capabilities

None.

### Modified Capabilities

- `codec/axiom-gate`: two requirements MODIFIED — "A stated measurement is a measurement,
  or it is a classification" (a figure that no lane prints SHALL NOT be stated) and "A
  figure is committed only with the run that produced it" (a committed figure SHALL carry a
  vintage the build checks).

## Impact

- **Code:** `lean-codec/Bench.lean`, `Codec/CRef.c` (read-only analysis),
  `lean-codec/README.md`, `lean-codec/AGENTS.md`, `lean-codec/flake.nix`;
  `lean-basen/Bench.lean`, `BaseN/CRefVarint.c`, `lean-basen/CHANGELOG.md`.
  **No file under `Codec/` or `BaseN/` is touched** except `Bench.lean`/the C reference,
  which are bench-only.
- **Two repositories.** As always.
- **The single hard constraint:** the reviewer's own numbers are **not** usable as the new
  stamped values, because the host was loaded. This change re-runs on an idle host or it
  states the vintage and says under load. **Silently restamping from a loaded run is the
  defect the change exists to close**, and it has happened in this repo before.
- **Risk:** medium. Bench edits are cheap to make and easy to get wrong (the repo records
  a `sink` that was a constant, making a guard vacuous). Every measurement change is
  mutation-tested for non-invariance.
