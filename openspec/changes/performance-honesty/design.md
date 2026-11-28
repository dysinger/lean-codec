# Design — `performance-honesty`

## Context

The `performance` reviewer priced the C reference itself and re-ran what it could, with
`uptime` recorded before and after. **The host sat at load 32–51**, so it quoted no
absolute cell as evidence; it used only **ratios across runs**, which is the one thing
stable at that load. Its full report is `openspec/reviews/performance.md`.

Its central finding, which this change acts on:

> The gap to C is **structural** — the per-step `List` from `decodeArray`, the
> `attach.map` proof-term rebuild, the accumulator — and **the yardstick prices a
> different structure**. `CRef.c`'s own header says so honestly ("the minimum a conforming
> implementation must do"); what the README never says is that the `3.2×` is therefore
> Lean-vs-**a decode-to-list**, not Lean-vs-a-slice-decoder, and that a slice decoder is
> what every downstream consumer actually calls.

**A note on what this design does not claim.** The reviewer's absolute numbers are **not**
usable as replacement stamps — its own report says so three times. This change re-runs on
an idle host, or it states the vintage and says it was taken under load. **Restamping from
a loaded run is the exact defect this change exists to close.**

## Goals / Non-Goals

**Goals:** every figure either reproducible by a named lane here or deleted; the varint
comparison re-laned before any conclusion; the `10.22–11.31×` restated as what it
computes; the bench's vintage a checked fact.

**Non-Goals:** no optimisation. Optimisation without a trustworthy number is guesswork,
and the reviewer's three named causes can only be attacked once each is priced. **A
follow-on optimisation change is the point of doing this one first.**

## Decisions

### D1 — `AGENTS.md`'s `137/117/91` goes, because no lane computes it

Measured: the varint lane prints **one** unit (`ns/op`), at `BaseN/Bench.lean:838`.
`137/5 = 27.4` is per-step; nothing divides by 5. So the host document's triple is a
quantity transcribed by hand from a division the lane never performs, and
`CHANGELOG.md`'s committed table (`217/190/146`) is not its source either.

**The fix is not to add the print and keep the number** — it is to quote the lane. A
per-step figure is a derived quantity and belongs in the prose that derives it, next to
the row it derives from, not in a document that will drift.

### D2 — The varint comparison is re-laned, not requalified

**Measured:** `CRefVarint.c:98-108` allocates three `lean_object`s per call **inside the
timed window**; the Lean lanes do not. The difference the lane reports (Lean faster by
~39 ns) is smaller than the ~190 ns harness floor the reviewer measured directly
(`burstLane` with `fun _ => 7`), and the C median's own six-run spread is **1.6×**.

Three options:

1. **Hoist the C allocation out of the window** (a reusable output buffer, one allocation
   per burst). Chosen: it makes the comparison like for like without weakening the
   reference.
2. Bring the Lean side's allocation in. Refused: the Lean side genuinely does not
   allocate there, and forcing it to would measure a program nobody runs.
3. Keep it and add a caveat. **Refused, and the reason is the project's own record**: a
   padded or qualified number reads as measured. `AGENTS.md` says "a range must contain
   its own derivation's endpoints" — the same rule for a _result_ is that a conclusion
   below the floor is not a result.

**And the floor gets printed.** A harness floor that only a reviewer measures is a fact
that exists in a report and not in the artifact.

### D3 — `10.22–11.31×` is restated as the per-byte quantity, with its derivation

**Measured:** `idealCursor`'s median is `10674 / 4096 = 2.61 ns/step`; `decodeFullArray`'s
is `14113 / 512 = 27.56 ns/step`. The two medians are divided by **different
denominators** — 4096 and 512 — so the headline compares one decode of an `n/8`-byte
window against eight passes of a loop over all `n` bytes. Per byte of buffer: `2.61` against
`27.56 / 8 = 3.44`, i.e. **1.3–1.4×**.

**No cell is wrong.** The defect is that the sentence's quantity is not the tables'
quantity. The fix restates it per byte, shows the two divisions, and labels the
steps-to-steps form as one decode against eight passes.

This is `[D2]`/`[D3]`'s own lesson — the decoder returns a _list_, and comparing a
list-producing decode against a byte-summing loop compares two different jobs — arriving
in the performance section.

### D4 — The vintage is a checked fact, and the cheapest check is a date, not a sha

The reviewer proposed either a `runCommand` in `flake.nix` or a `#guard_msgs` arm. **It
cannot be an arm**: `Axioms.lean` reads a Lean environment, not a clock, and a date in a
`run_cmd` would make the build non-reproducible (two builds of one tree disagree).

So: a `checks.storey`-style derivation whose inputs are the table's stamped vintage and
`git log -1 --format=%ci` restricted to the measured modules. **It reads the git tree**,
like `checks.gate-lines`, so it is reproducible per commit rather than per wall clock —
the constraint is "the table's vintage is at least as new as the last change to what it
measures", which is a property of the tree.

**And the honest fallback, recorded:** if the flake cannot see git history in the sandbox
(possible — `src = ./.` snapshots tracked files, not `.git`), the check **fails closed**
by requiring the vintage to be stated in a committed file the sandbox can read, rather
than silently passing. An unpassable check is a defect; a silently-passable one is worse.

### D5 — The three named causes are re-priced or demoted to hypotheses

The README names the per-step `List`, `packedCands`' `attach.map`, and the accumulator.
The reviewer measured the **third as not the problem** (the indexed `Array` read is cheap)
and found the first two **asserted, not priced**.

Each cause is either priced by a lane (a row that isolates it) or **demoted in the prose
to a hypothesis with its test named**. A cause list is a diagnosis; an unpriced diagnosis
in the section that exists to attribute a gap is the same defect as an unasserted number.

## Risks / Trade-offs

- **Restamping from a loaded host.** The single catastrophic failure. Mitigated by: the
  change states the load in every stamped table, and a table taken under load cites this
  report and says so.
- **`checks.storey` cannot read `.git`.** Handled by D4's fail-closed fallback.
- **Bench edits breaking a guard.** The repo records a `sink` that was a constant, making a
  guard vacuous. Every measurement change is mutation-tested for **non-invariance**, not
  non-zero-ness.
- **Cost:** medium. Mostly bench restructuring and prose, one new flake check.

## Migration Plan

`codec` §1–§3, `basen` §4, the flake check §5, integration §6. Both repos in one session.
Sync and archive after green.

## Open Questions

- **Whether a slice-decoder lane should be built.** The reviewer's sharpest point is that
  the honest yardstick for a consumer is a slice decoder, and this bench has none. That is
  **new measurement infrastructure**, not a number correction, so it is recorded as a
  follow-on (`PF-09`'s SHOULD) rather than smuggled into this change. If the owner wants
  it here, §2 should grow a lane; the design leaves the hook.
