# Tasks — `basen-varint-performance`

**Direction.** §1 establishes what the current cost actually is before anything is built.
§2 builds the yardstick (C reference + lane) — **before** §3, because a faster path that
nothing measures is the defect this repo has recorded four times. §3 adds the single pass
and proves it. §4 gates, §5 records.

**Input.** The archived `basen-varint-radix` §11.4–11.6 — this change is their successor,
and the archived ledger is history, not a task list.

**Starting state** (`../lean-basen` at the archive commit, gates green):

```
varintValue : List UInt8 → Option Nat          -- four traversals, ≈22 objects for 5 bytes (archived §11.5)
varintRun   : List UInt8 → Option (List UInt8 × UInt8)
bench lane   grep -ic varint BaseN/Bench.lean  ->  0
C object     grep -c moreLinkObjs lakefile.lean ->  0
             ls BaseN/*.c                        -> (none)
```

## 1. Measure before building (blocking, before §2)

- [ ] 1.1 **Establish the baseline the change is judged against.** Every claim in the
      archived §11.5 is a _cause_ with no number: "four traversals", "≈22 heap objects".
      Turn each into something a command produces — the traversals by reading `varintValue`
      and counting the list-producing operators (`varintRun`'s recursion, `ms ++ [t]`,
      `.map group`, `shiftFold`), and the allocation by a lane, not by arithmetic in prose.
      **The `≈22` must not survive into this change as a number**; either a lane prints an
      allocation figure or §11.5 is quoted as the prior session's estimate and nothing here
      restates it.
- [ ] 1.2 **Read `varintValue`'s four traversals off the code, one per line**, so a later
      step that removes one can name which. `ms ++ [t]` is a `++` on a list whose length is
      the run's — state why it is a second allocation and not a pointer swap.
- [ ] 1.3 **Confirm the substrate claim of archived §11.4 rather than inheriting it.**
      `varintValue : List UInt8 → …` and `Run.decodeFull : Bytes n → Option (List α)` —
      show both signatures, and show that no `Bytes n` entry point exists for varint
      (`grep -n 'Bytes' BaseN/Varint.lean`).

## 2. The yardstick — C reference, then the lane

- [ ] 2.1 **Land D1's rule amendment in `lean-codec/AGENTS.md` in the same commit as
      2.2's file.** Restate "Do not add a second such file" as one bench-only reference
      parser **per package**, naming both (`Codec/CRef.c`, `BaseN/CRefVarint.c`), and carry
      the four invariants verbatim: bench-only, no `@[extern]` in the library, not in the
      axiom gate, not reachable from any `BaseN` module. **This cannot be left half-done** —
      a file without the amendment, or an amendment without the file, is the divergence the
      rule exists to prevent.
- [ ] 2.2 **`BaseN/CRefVarint.c`** — a hand-written LEB128 decoder over a byte buffer and a
      cursor, with its own header saying what it is (following `Codec/CRef.c`'s own header
      by reading it first). **Same function as the spec on every input the lane feeds it**:
      D2 means it does not reject at `2^32`, so the yardstick and the spec agree on the
      measured domain.
- [ ] 2.3 **Wire the object:** a `cRefVarintO` target in `../lean-basen`'s `lakefile.lean`,
      `moreLinkObjs` on `lean_exe bench`, and the `.c` path in `default.nix`. `basen` has
      none of these today, so this is new wiring — model it on `lean-codec`'s
      `lakefile.lean:58-83` and `default.nix:119-121`, which are the reference
      implementation of the same four pieces.
- [ ] 2.4 **Write the timing harness in `basen/Bench.lean`, because `basen` has none and
      cannot import `codec`'s — a finding from readiness, measured before the session
      started.** `benchBurst` and its non-invariance assertion live in `lean-codec`'s
      `Bench.lean`, and that file is an **exe root**, not a library module: it is built as
      `lean_exe bench` and exported as `packages.bench`. `basen` consumes `codec` as a
      **source directory** (`codecSrc = codec.outPath`, rewritten into a
      `require codec from "./codec-src"` path dependency), so it builds `codec`'s library
      and never sees `Bench.lean`. **Bench is local project benchmarking and is not
      redistributed** — there is no `Bench` library to depend on, and there is not meant to
      be one. So this is not "port or share": the harness is written again in `basen`, and
      the shared-module alternative this task used to offer is **withdrawn as wrong** —
      turning a local benchmark into a redistributable library is not in scope of any
      change and would be the redistribution this repo does not do.

      What it must reproduce from `codec`'s, read there and re-implemented here:
      warm-up outside the timed span; the call index passed to the measure so the input can
      vary; min/median/max over rounds rather than a single figure; and the
      **non-invariance assertion** (2.6). **The duplication is deliberate and SHALL be
      named** in a comment on both copies — a copy of a check with no pointer to its twin
      is the "two copies of one predicate" defect `AGENTS.md` records, and the pointer is
      what makes divergence a review question rather than an accident.

- [ ] 2.5 **The lane, with value checks first.** `benchVarint` value-checks the C parser
      against `varintValue` on the boundary vectors **before** printing any timing
      (`[0x01]`, `[0x81,0x01]`, `[0x80,0x80,0x01]`, `[0xFF,0xFF,0xFF,0x7F]`,
      `[0x81,0x00]` — the module's own six-row table), and prints `OK` per row.
- [ ] 2.6 **Non-invariance, per D5, on whatever 2.4 produced.** The lane asserts that each
      path's measurement **varies with the call index**, not merely that it is non-zero. A row
      whose measure cannot vary is a `measure` defect, not a buffer one — the `arrayRead`
      lesson. Mutation-test it: hoist the call out of the loop and confirm the lane fails
      naming the row.
- [ ] 2.7 **Record the yardstick's first numbers in `tasks.md` with the lane's own output**,
      not in a README table yet. D3's open question — whether a `Bytes n` single pass over
      the packed carrier is worth it — is answered by this line and by nothing else.

## 3. The single pass

- [ ] 3.1 **`varintValueAt : List UInt8 → Option (Nat × Nat)`** — one traversal, no
      intermediate list, returning value and consumed length. Name and shape are D3's
      provisional ones; record any deviation in `design.md` in the same commit.
- [ ] 3.2 **The agreement theorem** (`varintValueAt_eq`): same value as `varintValue`, and
      the consumed length is `varintRun_consumed`'s. **`#print axioms` must be
      `[propext, Quot.sound]`-only** — check it before believing the law, since a
      `by simp` on a dependent pair is exactly where `Classical.choice` has leaked in this
      family.
- [ ] 3.3 **The `Bytes n` entry point** (D4) — added as another entry, proved equal to the
      `List` form through the existing conversion. **Do not convert the module**; if the
      proof demands it, stop and record why rather than starting a re-derivation inside this
      change.
- [ ] 3.4 **Re-run the lane and compare against 2.6.** If the single pass is within the
      lane's noise of `varintValue`, **say so and keep the simpler function** — D5/Risks.
      A path that exists to be slower than what it replaced is not merged to look finished.
- [ ] 3.5 **Mutate the agreement**: perturb `varintValueAt`'s shift by one and confirm the
      lane's value check fails naming the vector. A proof plus a lane that both fail
      together is the evidence; a green lane alone is not.

## 4. Gates

- [ ] 4.1 Regenerate `../lean-basen`'s `Axioms.lean`; every new law pinned; the `expected*`
      constants and the header paragraph re-derived from the gate's own output.
- [ ] 4.2 `lake build`, `lake build bench`, `nix build '.#bench'` (builds **and runs** the
      lane), formatting gate. The sandboxed `.#bench` is the half `lake build bench` cannot
      do, and it is the one that would miss a broken C reference.
- [ ] 4.3 `openspec validate --all`; then re-check this change's MODIFIED block carries all
      its live scenarios before sync — the archive hazard has fired three times.

## 5. Record

- [ ] 5.1 `../lean-basen/CHANGELOG`: the single pass, its agreement theorem, and the
      yardstick with the lane that printed it.
- [ ] 5.2 **D2's withdrawal of "should adopt `EC_Overflow`" goes into `lean-codec`'s
      `README.md` `[W7]`** — it is the anchor that already records the absent width, and a
      decision recorded anywhere else would be a second site for the same fact.
- [ ] 5.3 **Any performance figure lands in the stamped table with its vintage**, per
      `AGENTS.md`'s rules: quote the median and the range, never the min alone; never
      subtract two committed figures from different sessions; derive any interval's
      endpoints twice. **If the host is loaded, leave this task open** — a restamp from a
      loaded run is worse than no restamp.
- [ ] 5.4 `AGENTS.md`'s Speed section: name the varint lane as a third measured quantity,
      if and only if 3.4 kept the path.
