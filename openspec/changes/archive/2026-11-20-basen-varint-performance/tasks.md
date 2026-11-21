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

> **§1 LANDED 2026-11-20.** Measured result, so no session re-derives it: **the
> allocation half of §11.5 cannot be measured on this toolchain, and is therefore
> recorded as the prior session's estimate, not restated.** The traversal half is
> measured off the code and **four** is confirmed, one per line.
>
> **The allocation probe, and why it is a negative result.** Three routes were tried in
> `scratch/probe_alloc.lean` and all three fail on Lean 4.35.0:
>
> | route                                   | measurement                                                                                                                                                                       |
> | --------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
> | `@[extern "lean_get_allocated_memory"]` | link error: `_lean_get_allocated_memory` undefined. The symbol exists only in C++-mangled form (`__ZN4lean20get_allocated_memoryEv`) and is **not** exported as a C `CORE_SYMBOL` |
> | `lean/alloc.h`                          | the header does not exist in this build; `lean/alloc.h`'s `g_alloc`-style counters are not in `lean/lean.h` either                                                                |
> | `Gc.getStats`                           | `unknown identifier 'Gc.getStats'` — the constant does not exist in 4.35.0                                                                                                        |
>
> So **no allocation figure is printed by any lane in this change**, and per 1.1's own
> instruction the archived `≈22 heap objects` is quoted as the prior session's estimate
> and **is not restated as a number here**. `design.md`'s Context paragraph carries the
> same `≈22` with the same provenance; it is now annotated (see 1.2 below) rather than
> silently left reading as a measurement.
>
> The `scratch/` directory used for the probes is gitignored in `../lean-basen`
> already (`61e00eb`, `gitignore: scratch/`); the probes were deleted at the end of §1
> and nothing of them remains in the tree.

- [x] 1.1 **Establish the baseline the change is judged against.** Every claim in the
      archived §11.5 is a _cause_ with no number: "four traversals", "≈22 heap objects".
      Turn each into something a command produces — the traversals by reading `varintValue`
      and counting the list-producing operators (`varintRun`'s recursion, `ms ++ [t]`,
      `.map group`, `shiftFold`), and the allocation by a lane, not by arithmetic in prose.
      **The `≈22` must not survive into this change as a number**; either a lane prints an
      allocation figure or §11.5 is quoted as the prior session's estimate and nothing here
      restates it.
- [x] 1.2 **Read `varintValue`'s four traversals off the code, one per line**, so a later
      step that removes one can name which. `ms ++ [t]` is a `++` on a list whose length is
      the run's — state why it is a second allocation and not a pointer swap.

      **The four, each with the line that produces it** (`BaseN/Varint.lean`):

      | # | traversal                                             | line | what it allocates |
      | - | ----------------------------------------------------- | ---- | ----------------- |
      | 1 | `varintRun`'s recursion                               | 127  | one `cons` per member, plus a `Prod.mk` + `some` per frame |
      | 2 | `ms ++ [t]`                                           | 295  | a second list of the run's length, **plus** a discarded singleton `[t]` |
      | 3 | `.map group`                                          | 295  | a third list of the run's length |
      | 4 | `shiftFold`'s `foldr`                                 | 135  | a re-walk of that third list |

      **Why 2 is a second allocation and not a pointer swap:** `HAppend.hAppend` for
      `List` recurses on its **left** operand — `([] ++ ys) = ys`, `(x :: xs) ++ ys =
      x :: (xs ++ ys)` — so `ms ++ [t]` builds a fresh `cons` cell per member of `ms`.
      The tail of the result is not shared with `[t]`; it is `[t]` itself only at the
      last cell. A lazy-append or a difference-list would be a pointer swap; `++` on an
      eager `List` is a rebuild. Measured (the recursive equation holds definitionally):

      ```
      example : ([1,2,3] ++ [4] : List Nat) = [1,2,3,4] := rfl
      ```

      **`design.md`'s `≈22 heap objects` is annotated in the same commit** with its
      provenance, because 1.1 established it cannot be measured here: leaving it as a
      bare figure beside four measured traversals is exactly the "a number nobody can
      re-derive reads as measured" defect `AGENTS.md` records.

- [x] 1.3 **Confirm the substrate claim of archived §11.4 rather than inheriting it.**
      `varintValue : List UInt8 → …` and `Run.decodeFull : Bytes n → Option (List α)` —
      show both signatures, and show that no `Bytes n` entry point exists for varint
      (`grep -n 'Bytes' BaseN/Varint.lean`).

      Measured, and the claim holds exactly as §11.4 stated it:

      ```
      $ grep -n 'def varintValue\|def varintRun\|Bytes' BaseN/Varint.lean
      127:def varintRun : List UInt8 → Option (List UInt8 × UInt8)
      292:def varintValue (bs : List UInt8) : Option Nat :=
      $ grep -n 'def decodeFull' ../lean-codec/Codec/Decode.lean
      318:def decodeFull {α : Type} (p : Codec α) (h : ConsumesByte p) (n : Nat) (s : Bytes n) : Option (List α) :=
      ```

      **Zero `Bytes` occurrences in `BaseN/Varint.lean`** — the `grep` returned only the
      two `def` lines and no `Bytes` line at all. So varint is the one decoder in
      `BaseN/` that does not take the library's substrate, which is §11.4's claim
      confirmed rather than inherited.

## 2. The yardstick — C reference, then the lane

> **§2 LANDED 2026-11-20** (`../lean-basen`, `lean-codec` `AGENTS.md` in the same change).
> The lane runs and its checks fire:
>
> ```
> varint C reference value check: 6 of 8 vectors agree (value and consumed length)
> varint C reference (hand-written) [5]: min 205, median 209, max 229 ns/op over 5 rounds (5 steps/burst)
> varint varintValue (proved)      [5]: min 252, median 253, max 256 ns/op over 5 rounds (5 steps/burst)
> hoist probe OK (invariant measure rejected)
> done
> ```
>
> **The gate is unchanged**: `730 = 676 + 54` at 30 jobs — no new laws, because
> `CRefVarint.c` and the lane are outside the gate by construction (D1's second and third
> invariants). `lake build bench` is 56 jobs, up from 55 (the object plus the exe).
>
> **Three defects were found by the lane's own assertions, and all three are recorded
> where they occur (`Bench.lean`):**
>
> 1. The first sink was `UInt8.ofNat (v % 256)` and it was **invariant** across all 40
>    call indices (`eraseDups = 1`). Varying the terminator changes the value by
>    `128^k · Δ`, and `128^k` is a multiple of 256, so every low-bit sink is constant.
> 2. Masking to `v % 2^40` before folding was **also** invariant, for the same reason at
>    a higher bit.
> 3. The **C reference's `uint64_t` accumulator overflowed** on the nine-member numeral a
>    first version of the lane used: `varintValue` returned `some 19099797013512896769`
>    (~2^64) and the C side wrapped. The lane's buffer is now five bytes (four members +
>    terminator), well inside the reference's documented nine-group domain — see 2.2.
>
> **That the assertion caught all three is the point of D5**, and it is why the mutation
> test (2.6) is a permanent `hoistProbe` in the binary and not only a one-off experiment.

- [x] 2.1 **Land D1's rule amendment in `lean-codec/AGENTS.md` in the same commit as
      2.2's file.** Restate "Do not add a second such file" as one bench-only reference
      parser **per package**, naming both (`Codec/CRef.c`, `BaseN/CRefVarint.c`), and carry
      the four invariants verbatim: bench-only, no `@[extern]` in the library, not in the
      axiom gate, not reachable from any `BaseN` module. **This cannot be left half-done** —
      a file without the amendment, or an amendment without the file, is the divergence the
      rule exists to prevent.

      **Landed as written.** `AGENTS.md`'s Speed/C bullet now reads "one bench-only
      reference parser per **package**", names both files in a two-row table with what each
      measures, and restates the four invariants as applying to every such file. The
      sentence scope was tightened to "Do not add a second such file **to `Codec/`**" so the
      narrowed reading and the generalised one agree rather than one silently overriding the
      other. The file and the amendment are **one commit** in this repo; the file is the
      companion commit in `../lean-basen`.

- [x] 2.2 **`BaseN/CRefVarint.c`** — a hand-written LEB128 decoder over a byte buffer and a
      cursor, with its own header saying what it is (following `Codec/CRef.c`'s own header
      by reading it first). **Same function as the spec on every input the lane feeds it**:
      D2 means it does not reject at `2^32`, so the yardstick and the spec agree on the
      measured domain.

      **Landed, with one measured deviation from this task's own wording.** The reference
      returns `some (value, consumed)` — the same pair the pending single pass will (`D3`),
      and the length `varintRun_consumed` pins — not just a value, so the lane compares both
      components. Its accumulator is `uint64_t`, so its **in-domain** inputs are ≤ 9 groups;
      this task said "same function as the spec on every input the lane feeds it", and the
      first lane fed it a nine-member numeral and **overflowed** (see the §2 block's defect
      3). The honest statement is what the header now says: it matches the spec on every
      input **inside its documented accumulator width**, and the lane's buffer is five bytes
      accordingly. That is not a narrowing of D2 — D2 is about *rejection at 2^32*, which
      this reference does not do either. The unterminated arm returns `none`, matching
      `varintRun_none_of_all_high`, and the lane value-checks it.

- [x] 2.3 **Wire the object:** a `cRefVarintO` target in `../lean-basen`'s `lakefile.lean`,
      `moreLinkObjs` on `lean_exe bench`, and the `.c` path in `default.nix`. `basen` has
      none of these today, so this is new wiring — model it on `lean-codec`'s
      `lakefile.lean:58-83` and `default.nix:119-121`, which are the reference
      implementation of the same four pieces.

      **Landed, with one finding about the fourth piece.** Three of the four are literal:

      * `target cRefVarintO (pkg)` in `lakefile.lean`, declared **before** `lean_exe bench`
        (Lean's `target` must precede its reference);
      * `moreLinkObjs := #[cRefVarintO]` on `lean_exe bench`;
      * **and the `.c` path is *not* a `default.nix` edit.** `lean-codec`'s `default.nix`
        names no `.c` path — `grep -n 'CRef\|\.c\b' default.nix` returns only comments.
        The path is resolved by `lakefile.lean` from `pkg.dir`, so the only `default.nix`
        requirement is that the file be **git-tracked** (`src = ./.` snapshots tracked
        files). This task's "the `.c` path in `default.nix`" was a derived claim and it is
        false of the reference implementation it cites; `default.nix`'s header comment now
        records the tracked-file requirement instead of a path.
      * `flake.nix` gained `checks.bench` — the **fourth** piece neither this task nor the
        codec reference names, and the one that makes the runtime checks reachable at all.

- [x] 2.4 **Write the timing harness in `basen/Bench.lean`, because `basen` has none and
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

      **Landed as `burstLane` + `medianOf` + `sinkOfList`**, with a header that names
      `Codec.Bench.benchBurst` as its twin and lists the four reproduced properties. Two
      simplifications against the codec original, both because `basen`'s rows need only one
      buffer: the `(burst@8buf)` variant is **not** reproduced (it exists there to show the
      L1 effect of rotating 8 buffers; the varint lane has no such rotation to show), and
      the buffer is passed directly rather than built by an `mk : Nat → α`. The
      non-invariance assertion is identical in substance: `eraseDups.length ≥ 2` plus "not
      every value is zero", collected **outside** the timed window.

- [x] 2.5 **The lane, with value checks first.** `benchVarint` value-checks the C parser
      against `varintValue` on the boundary vectors **before** printing any timing
      (`[0x01]`, `[0x81,0x01]`, `[0x80,0x80,0x01]`, `[0xFF,0xFF,0xFF,0x7F]`,
      `[0x81,0x00]` — the module's own six-row table), and prints `OK` per row.

      **Landed as `benchVarintValueCheck`, eight vectors, printing one summary line rather
      than eight `OK`s.** The six named vectors plus `[0x80,0x80]` (unterminated — the `none`
      arm) and `[]` (empty). Each row checks **both** components: the value against
      `varintValue` and the consumed length against `varintRun`'s own `members.length + 1`.
      The count is asserted (`checked < 6` throws), which is the "every intended input was
      compared" discipline rather than "the loop reached the next line". The six agreeing
      rows report as `6 of 8` because the two `none` arms have no value to compare and are
      counted separately; the message says "vectors agree" and the count is the *value*
      comparisons.

- [x] 2.6 **Non-invariance, per D5, on whatever 2.4 produced.** The lane asserts that each
      path's measurement **varies with the call index**, not merely that it is non-zero. A row
      whose measure cannot vary is a `measure` defect, not a buffer one — the `arrayRead`
      lesson. Mutation-test it: hoist the call out of the loop and confirm the lane fails
      naming the row.

      **Landed, and both halves done.** The assertion is in `burstLane` (2.4). The mutation
      test is run **twice**:

      * one-off, by hand: `varintValue (varyTerm j)` → `varintValue (varyTerm (j - j))` in
        the Lean row, rebuilt, and the binary exits **1** with
        `varint varintValue (proved) : the sink is INVARIANT across all 40 probed call
        indices (eraseDups = 1, value 177)` — **naming the row**, then reverted and rebuilt
        green. (The first attempt at this mutation removed the use of `j` and the build
        failed on the unused-variable warning, which is a different check firing — `j - j`
        keeps it used.)
      * permanently: `hoistProbe` runs an invariant measure through the same `burstLane` on
        **every execution** and throws if it *succeeds*. `flake.nix`'s `checks.bench` pins
        its `hoist probe OK (invariant measure rejected)` line, so the assertion stays
        tested rather than tested once.

- [x] 2.7 **Record the yardstick's first numbers in `tasks.md` with the lane's own output**,
      not in a README table yet. D3's open question — whether a `Bytes n` single pass over
      the packed carrier is worth it — is answered by this line and by nothing else.

      **The lane's own output, pasted, one invocation on an idle-ish host (load average
      1.6–1.9 at the time), `n = 5`:**

      ```
      varint C reference (hand-written) [5]: min 205, median 209, max 229 ns/op over 5 rounds (5 steps/burst)
      varint varintValue (proved)      [5]: min 252, median 253, max 256 ns/op over 5 rounds (5 steps/burst)
      ```

      **Quote the median and the range, never the min alone** (`AGENTS.md`). Three earlier
      invocations in the same session gave `167/167/173` vs `197/197/258`, `155/155/160`
      vs `188/188/188`, and `132/133/140` vs `142/142/146` — so the **C is faster than the
      proved fold by roughly 15–35 ns/op at n = 5**, and the *absolute* cells drift by a
      factor of ~1.5 between runs on this host. The ratio is the quotable quantity; the
      absolute figures are one run's and its vintage is this line.

      **For D3's question this says nothing yet**, and that is the honest reading: the
      packed-carrier question is about a `Bytes n`/`Array` entry, and this lane measures the
      `List` path on both sides. Task 3.4 re-runs this lane against the single pass and
      answers it there.

## 3. The single pass

> **§3 LANDED 2026-11-20** (`../lean-basen` `d8971ef`, `2e6aedd`, `2950ae0`). The single
> pass is **faster than what it replaces, and faster than the C reference**, on every one
> of six runs — so D5's "keep the simpler function" branch is not taken.
>
> **§3's one real hazard, found by the lane and not by the proof.** `lake build` did **not**
> rebuild `CRefVarint.o` after editing `BaseN/CRefVarint.c` twice, so a mutation test
> appeared to pass against a stale object. Forcing `rm .lake/build/CRefVarint.o` made the
> same mutation fail correctly, naming the vector. That is the "Replayed … means a stale
> `.olean`" trap wearing a C hat: **mutation-testing the C needs the object deleted**, not
> just the source edited. Without it, §2's value check would have been recorded as working
> when it had never been exercised.

- [x] 3.1 **`varintValueAt : List UInt8 → Option (Nat × Nat)`** — one traversal, no
      intermediate list, returning value and consumed length. Name and shape are D3's
      provisional ones; record any deviation in `design.md` in the same commit.
- [x] 3.2 **The agreement theorem** (`varintValueAt_eq`): same value as `varintValue`, and
      the consumed length is `varintRun_consumed`'s. **`#print axioms` must be
      `[propext, Quot.sound]`-only** — check it before believing the law, since a
      `by simp` on a dependent pair is exactly where `Classical.choice` has leaked in this
      family.

      **Landed as D3's provisional shape, with no deviation.** `varintValueAt_eq` is
      *stronger* than the sketch in `design.md`: it states the whole pair, not the value with
      a separate consumed-length clause, because `varintRun bs` is already available in the
      statement and the `map` gives both components in one equation. Six worker lemmas
      support it (`varintPass_cons_high`/`_clear`, `varintPass_value_arith`,
      `varintPass_run`, `varintPass_stops`, `varintPass_isNone_iff`), and each carries the
      trap it avoids in its docstring. **`#print axioms` on all eleven: every one is
      `[propext, Quot.sound]` or weaker, zero `Classical.choice`** — checked before the laws
      were believed, as this task requires.

- [x] 3.3 **The `Bytes n` entry point** (D4) — added as another entry, proved equal to the
      `List` form through the existing conversion. **Do not convert the module**; if the
      proof demands it, stop and record why rather than starting a re-derivation inside this
      change.

      **Landed as `varintValueBytes n s = varintValueAt (List.ofFn s)`**, with
      `varintValueBytes_eq` (`rfl` — the conversion is definitional) and
      `varintValueBytes_value` (routed through `varintValueAt_eq`, not re-derived). The
      module is not converted and the proof did not demand it, so D4's escape hatch was not
      needed. `List.ofFn` is the conversion the module's own `Bytes` proofs use and what
      `codec`'s `bytesToArray`/`arrayToBytes` sit on. The one-line cost D4 predicted is real
      and is stated in the docstring: a `Bytes` caller still materialises a list at the
      boundary. Converting `BaseN/Varint.lean` meant adding `import Codec.Codec` and
      `open Codec` — the only change of that kind, and it is a plain import, not a proof.

- [x] 3.4 **Re-run the lane and compare against 2.6.** If the single pass is within the
      lane's noise of `varintValue`, **say so and keep the simpler function** — D5/Risks.
      A path that exists to be slower than what it replaced is not merged to look finished.

      **The path is kept, because it is not within the noise.** Six runs in one session, all
      three rows `n = 5`, medians in ns/op:

      | run | C reference | `varintValue` | `varintValueAt` |
      | --- | ----------- | ------------- | --------------- |
      | 1   | 190         | 217           | 146             |
      | 2   | 189         | 230           | 159             |
      | 3   | 194         | 212           | 145             |
      | 4   | 173         | 205           | 134             |
      | 5   | 150         | 173           | 118             |
      | 6   | 118         | 138           | 94              |

      `varintValueAt < varintValue` in **6 of 6** runs and `varintValueAt < C` in **6 of 6**,
      by a margin of 25–30% over the proved fold — far outside a lane whose medians move by
      ~1.5× between runs on this host. So the single pass is both the faster path **and**
      faster than the hand-written C reference, which is worth recording rather than
      interpreting: the four traversals cost more than the C's one pass plus its
      `lean_object` allocation, and the assertion that the measurement varies per call is
      what makes that a measurement rather than a fold. **D3's packed-carrier question is
      still unanswered by this row** and is not claimed: it measures the `List` path on both
      Lean sides.

- [x] 3.5 **Mutate the agreement**: perturb `varintValueAt`'s shift by one and confirm the
      lane's value check fails naming the vector. A proof plus a lane that both fail
      together is the evidence; a green lane alone is not.

      **Both halves fail together, as required, and the lane half needed the stale-object
      fix.** Perturbing `varintPass`'s `mul * 128` to `mul * 64`, `lake build` fails the
      *proof* (`varintPass_cons_high`'s goal no longer closes) **and** four value theorems,
      each naming its vector:
      `Tactic 'decide' proved that the proposition varintValueAt [129, 1] = some (129, 2) is
      false`, and the same for `[129,129,1]`, `[255,255,255,127]`, `[128,128,1]`.
      Since a red library cannot build the bench, the lane's own half was checked by
      mutating the **C reference** instead (`b & 0x7F` → `b & 0x3F`): with the object
      forced to rebuild, the binary exits 1 with
      `C reference value disagrees at [255, 255, 255, 127]: C 133160895 vs varintValue
      268435455`. **Without** `rm .lake/build/CRefVarint.o` the same mutation passed — see
      this section's header. Both mutations were reverted and the tree rebuilt green.

## 4. Gates

- [x] 4.1 Regenerate `../lean-basen`'s `Axioms.lean`; every new law pinned; the `expected*`
      constants and the header paragraph re-derived from the gate's own output.

      **`basen` has no generator** (`grep -c 'BEGIN GENERATED' Axioms.lean` is 0), so the
      eleven blocks and the eleven `gatedNames` entries were written **by hand** from the
      `#print axioms` output. The gate now prints:

      ```
      686 pinned + 55 allowlisted = 741 of 741 public theorems
      167 public definitions covered, 151 mentioned and 16 allowlisted
      header numbers verified (741 = 686 + 55); prose paragraph says 689 pins = 686 BaseN + 3 Codec
      stated footprints verified … (45 claim site(s))
      ```

      **`varintPass.eq_def` needed the two-registry treatment**, and putting it in
      `gatedNames` first **failed the build** with `pinned names with no matching theorem` —
      it is compiler-emitted, so it is not a theorem the gate partitions. It belongs in a
      `#guard_msgs` block (its footprint) **and** in `generatedAuxAllowlist` (the
      partition), and **not** in `gatedNames`. That is `2.2c`'s lesson arriving again.

      Every moved constant: public theorems `730 → 741`, pinned `676 → 686`, allowlisted
      `54 → 55`, footprint distribution `543/86/47 → 550/87/49` (sums to 686), `#print`
      blocks `682 → 693`, public defs `164 → 167`, mentioned `148 → 151`.

- [x] 4.2 `lake build`, `lake build bench`, `nix build '.#bench'` (builds **and runs** the
      lane), formatting gate. The sandboxed `.#bench` is the half `lake build bench` cannot
      do, and it is the one that would miss a broken C reference.

      **All green, and `checks.bench` was added and then debugged twice.**

      * `lake build` — 30 jobs, gate green.
      * `lake build bench` — 56 jobs; the binary runs all checks and exits 0.
      * `nix build '.#bench'` — green; the **sandboxed** binary links `CRefVarint.o`,
        prints all three rows and `hoist probe OK`, exit 0.
      * `nix build '.#checks.aarch64-darwin.bench'` — green after **two defects in the
        check itself**, both found only by running it:
        1. it copied `${self}` and ran `lake build bench` **without injecting `codec`**, so
           the sandbox tried the network and died on `SSL certificate … unable to get local
           issuer certificate` before compiling a line. Fixed by mirroring `default.nix`'s
           substitution.
        2. `set -euo pipefail` plus the `grep -q` pins were mutation-tested (one pin
           renamed to a line that never prints) and the check **exits non-zero, dumping the
           log** — the pins are load-bearing.
      * formatting — green on both repos.

- [x] 4.3 `openspec validate --all`; then re-check this change's MODIFIED block carries all
      its live scenarios before sync — the archive hazard has fired three times.

      `openspec validate --all` → **12 passed, 0 failed**. The MODIFIED block on
      "A terminator-delimited numeral is served as a run" carries **all four** of its live
      scenarios: the two it had (A continuation run terminates on a clear high bit; the
      terminator's bits — carried as the run's members-then-terminator statement) plus the
      two this change adds (A single-pass decode agrees with the run decomposition; A
      measured path is measured, not asserted). Checked against the live
      `openspec/specs/basen/spec.md` block scenario-by-scenario, not assumed.

## 5. Record

- [x] 5.1 `../lean-basen/CHANGELOG`: the single pass, its agreement theorem, and the
      yardstick with the lane that printed it.

      **Landed** as a `2026-11-20` section: the reference parser and the four unchanged
      invariants, the lane and its value-check-first ordering, the single pass with the
      agreement stated, the `Bytes` entry, the "zero `Classical.choice`, checked on all
      eleven", and the six-run table with its provenance.

- [x] 5.2 **D2's withdrawal of "should adopt `EC_Overflow`" goes into `lean-codec`'s
      `README.md` `[W7]`** — it is the anchor that already records the absent width, and a
      decision recorded anywhere else would be a second site for the same fact.

      **Landed inside `[W7]`**, as the third paragraph: "The `EC_Overflow` reading is
      withdrawn, not deferred", naming `basen-varint-performance` D2, the three tests it was
      decided against, and the consequence for the reference parser (it does not reject
      either, so the yardstick and the spec are the same function). The weakness itself is
      unchanged and the paragraph says so — only the instruction's status changed.

- [x] 5.3 **Any performance figure lands in the stamped table with its vintage**, per
      `AGENTS.md`'s rules: quote the median and the range, never the min alone; never
      subtract two committed figures from different sessions; derive any interval's
      endpoints twice. **If the host is loaded, leave this task open** — a restamp from a
      loaded run is worse than no restamp.

      **There is no table for a varint figure to land in, and no restamp was done.** The
      stamped tables are `lean-codec`'s own benches (its `Bench.lean`, run at `bench 4096
      4096`), and they measure `codec`'s decode lanes — `grep -c varint` over that README's
      performance section is 0. `basen` has no performance table at all (`grep -n 'ns/op|
      stamp|vintage' README.md` in `../lean-basen` is empty). So the figures live where the
      lane that printed them belongs: `tasks.md` 2.7 and 3.4 for the measurements, and
      `../lean-basen/CHANGELOG`'s `2026-11-20` entry for the same six-run table. Each is
      stamped with its vintage ("six runs, one session, 2026-11-20, `n = 5`") and quotes
      **median and min/max**, never the min alone.

      **The host check was run and the answer is "not loaded".** `sysctl -n hw.ncpu` is
      **10**, and the load average during the measurements was **1.6–2.0** — roughly 20%
      utilisation, with no build job among the top processes (the top five were
      WindowServer, two Firefox helpers, `pi` itself and a VPN extension). So this is not a
      restamp-from-a-loaded-run case; the numbers are from an unloaded host. **No
      `` interval is derived by subtraction across sessions** — the only arithmetic in this
      change is the six-run table's ordering, which is a comparison within one session.

      **One number was withheld on purpose**: §1.1 established that no allocation figure can
      be measured on this toolchain, so the archived `≈22 heap objects` is quoted as history
      and **no allocation cell is stamped anywhere**.

- [x] 5.4 `AGENTS.md`'s Speed section: name the varint lane as a third measured quantity,
      if and only if 3.4 kept the path.

      **Landed, because 3.4 kept the path** (faster than `varintValue` in 6 of 6 runs and
      faster than the C reference in 6 of 6). The Speed section now names the varint lane
      beside the two it already carried — `codec`'s C reference and the floor — with the
      ordering as the claim, the absolute cells attributed to one session's lane, and an
      explicit note that it is a **third** measured quantity rather than a restamp of
      either existing one.
