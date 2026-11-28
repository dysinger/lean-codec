# Performance & honesty-of-measurement audit

Reviewer prefix: **PF-**. Scope: `lean-codec` (vintage `a466357`, README `2247` lines,
`Bench.lean` `1677` lines, `Codec/Packed.lean` `1934`, `Codec/CRef.c` `72`) and
`lean-basen` (`BaseN/Varint.lean` `815`, `Bench.lean` `1022`, `BaseN/CRefVarint.c` `109`,
`CHANGELOG.md` `801`, `README.md` `198`).

Host state for the whole session: **load average 10–60 on a 10-core host** (captured
below at each measurement). Every absolute number in this report is an
order-of-magnitude sanity check, not a measurement. Only **ratios taken inside one
process, in one run** are relied on.

---

## 0. What I ran

| #   | command                                                                                 | why                                                  |
| --- | --------------------------------------------------------------------------------------- | ---------------------------------------------------- |
| 1   | `./scratch/bench-snapshot 4096 4096` (copy of `.lake/build/bin/bench`, codec)           | reproduce the committed vintage's lane               |
| 2   | `./scratch/bench-snapshot` (basen `.lake/build/bin/bench`)                              | reproduce the varint lane                            |
| 3   | `clang -O2 scratch/microbench.c -lleanshared` (3 arms × **4** runs, the last at load 4) | price the C reference's materialisation              |
| 4   | `lake env lean --run scratch/{measure-alloc,sinkcost,varint-small,varint-small2}.lean`  | probe the varint sink, the harness floor, the decode |
| 5   | `git log/show`, `grep -n`, `python3` arithmetic                                         | every figure in the READMEs                          |

Load, verbatim:

```
11:25  up 5 days, 19:04, 2 users, load averages: 50.38 19.77 8.49     <- session start
11:30  ... load averages: 15.94 28.15 16.44                            <- bench run 1
11:33  ... load averages: 34.09 31.20 20.11                            <- basen bench
11:38  ... load averages: 42.44 36.62 25.27                            <- microbench run 3
11:46  ... load averages:  4.48 22.10 24.60                            <- microbench run 4 (idle)
```

Reproduction files are in `scratch/` (gitignored): `bench-snapshot`,
`bench-run1.txt` / `bench-run2.txt` (2026-11-11, the committed vintage),
`bench-mine-1.txt` (2026-11-28, mine), `microbench.c`, `run-microbench.sh`,
`microbench2.c`, `sinkcost.lean`, `varint-small2.lean`, `measure-alloc.lean`.

My run of `bench 4096 4096` is **byte-for-byte the same program** as the committed
vintage (checked: `diff <(sed 's/[0-9]\+/N/g' bench-run2.txt) <(sed 's/[0-9]\+/N/g'
bench-mine-1.txt)` shows only digits differing), so the vintage's **ratios** reproduce:

```
                             README (2026-11-09)   scratch/bench-run2 (11-11)   mine (11-28, load 34)
C reference   (burst)            4323 / 4380           4323 / 4380                4307 / 4361
Lean decodeWhole (burst)        13881 / 14052         13881 / 14052              13731 / 13800
ratio                             3.212 / 3.211         3.212 / 3.211              3.188 / 3.165
```

That is the good news, and it is worth stating plainly before the findings.

**And the primary risk to all of it:** `Bench.lean` has been **unmodified since
2026-11-08 12:32** (`git log -1 --format=%ci -- Bench.lean` → `2026-11-08 12:32:19`), while
the libraries it measures have moved 19 days past it (`c5c8e84`, `15acff3`, `814d0ea`,
`789ad5d`, `36488a1`, `4d04a7a`, `a466357`). See PF-16.

---

## 1. The key question: is the gap to C structural?

**Answer: mostly, yes — and the yardstick prices the _wrong structure_.**

The Lean decode is `decodeArray` (a `List (α × Nat)` per step) + `packedCands`
(`attach.map` rebuilding two proof terms per candidate) + `decodeFullArraySearch`. That
is four allocations per step where C allocates none per step:

```
Codec/Packed.lean:92     def decodeArray … | Codec.byte => if h : i < a.size then [(a[i], i + 1)] else []
Codec/Packed.lean:609    def packedCands … (decodeArray d a k).attach.map fun p =>
                              ⟨p.val, p.property, decodeArray_consumes …, decodeArray_bounded_upper …⟩
Codec/Packed.lean:646    def decodeFullArraySearch … match cands with | ⟨(x, c), _hmem, _hkc, hlt⟩ :: rest => …
```

Per step: 1 value cell (`Prod`), 2 list spine cells, 1 `PackedCand` (3 stored words) — then
that is all thrown away and the value re-pushed onto an accumulator. Nothing here is a
compiler failure; it **is** the `Codec` oracle's shape (a step must return the whole
non-determinism multiplicity). So:

| term                                                                       | priced?                      | where                          |
| -------------------------------------------------------------------------- | ---------------------------- | ------------------------------ |
| per-step `List` from `decodeArray` (`decodeFullArray` 27.56 vs floor 2.61) | ✔                            | README §"where the speed goes" |
| `packedCands` `attach.map` proof rebuilding                                | ✖ **not priced** — see PF-04 | README, `Bench.lean:1104-1123` |
| the accumulator (`List.reverse` per call)                                  | ✖ not priced                 | —                              |
| **the C reference's own `lean_object` materialisation**                    | ✖                            | this report, PF-09             |

The last one matters because it moves the headline: the "3.2× off hand-written C"
denominator is not a hand-written parser, it is a hand-written parser **plus** a boxed
`Array` of `lean_object`s (one heap word per byte) built to satisfy a Lean calling
convention:

```c
// Codec/CRef.c:63-67
lean_object *arr = lean_alloc_array(n, n);
lean_object **data = lean_array_cptr(arr);
for (size_t i = 0; i < n; i++) {
    data[i] = lean_box_uint32((uint32_t)src[i]);
}
```

Measured (PF-09): that protocol costs **1.6–1.8×** the parse it wraps, and the same output
size with an unboxed buffer is **1.5–1.6× faster**.

**The consequence for the roadmap.** A consumer of these libraries (`lean-ip`,
`lean-text`, a varint layer) does not call `decodeWhole`; it calls a **cursor and a
step**. The relevant yardstick is therefore not `decodeWhole vs CRef`, and it is not the
`10.5×` (which compares one decode against _eight_ passes of a byte-summing loop — PF-19).
`basen`'s `varintValueAt` is the first working instance of that shape, and on this
host, today, it beats **both** the fold it replaces and the C reference
(`varintValueAt 148 / C 192 / varintValue 231 ns/op`). That is the honest answer to
"are we fast": **the slice-shaped path is competitive, the oracle-shaped path is not, and
the bench only ever measured the oracle.**

---

## Findings

### PF-01 — MUST — `benchVarint`'s `ns/op` figures are **not** what the adjacent comment says they are (basen)

**Code.** `BaseN/Bench.lean:956-1012`. The buffer is a **5-byte** numeral:

```
BaseN/Bench.lean:975    let buf : List UInt8 := [0x81, 0x82, 0x83, 0x84, 0x05]
```

but the row label prints it as `n`:

```
BaseN/Bench.lean:946    The buffer is a **nine-byte** varint — `[0x81…0x89, 0x05]` — long enough that the C and
BaseN/Bench.lean:947    Lean paths both decode a full nine-group numeral, and varied per call at byte 0 so the
BaseN/Bench.lean:948    closure is not loop-invariant. `n` in the label is the decoded byte count, so
BaseN/Bench.lean:949    `ns/op ÷ n` is ns/step (printed both ways: a per-op figure and a per-step one, because a
BaseN/Bench.lean:950    reader wants the latter and a raw lane gives the former).
```

**Evidence — the lane's own output does not print what the prose says "both ways":**

```
$ ./scratch/bench-snapshot
varint C reference (hand-written) [5]: min 187, median 192, max 201 ns/op over 5 rounds (5 steps/burst)
varint varintValue (proved)      [5]: min 230, median 231, max 231 ns/op over 5 rounds (5 steps/burst)
varint varintValueAt (1 pass)    [5]: min 147, median 148, max 149 ns/op over 5 rounds (5 steps/burst)
```

`grep -n "ns/op\|per-step" BaseN/Bench.lean` → only lines `838` and `949`. Line 838 emits
**one** unit (`ns/op`); there is no per-step print anywhere in the file. The line also
carries the withdrawn nine-byte buffer in its prose.

**And the host's docs quote a per-step pair that nothing prints.** `lean-codec/AGENTS.md`
says:

```
  passes): e.g. 137 / 117 / 91 ns/op for `varintValue` / C / `varintValueAt` at `n = 5`
```

`137 / 5 = 27.4`, `117 / 5 = 23.4`, `91 / 5 = 18.2`. Those _are_ ns/step — and neither the
lane nor `CHANGELOG.md`'s committed table (`217/190/146` ⇒ `43.4/38/29.2` ns/step) is their
source. `benchVarint`'s comment says "because a reader wants the latter" about a quantity
it does not compute; three documents then wrote it down by hand.

**Fix.**

1. `BaseN/Bench.lean:946-950` — replace with the buffer that exists (`five-byte`, `0x05`
   terminator) and drop the "printed both ways" claim, or add the print. The comment 30
   lines below (`:966-975`) already explains the nine-byte withdrawal; the header above it
   was never updated.
2. `lean-codec/AGENTS.md` — quote the lane, not a per-step triple. The row is `ns/op` and
   the lane's op is a 5-byte numeral; there is no `n`-free way to divide it.

---

### PF-02 — MUST — `CRefVarint.c` is a strawman _for this lane_: its output allocation is inside the window, the Lean lanes' is not

**Code.** `BaseN/CRefVarint.c:98-108` allocates **three** `lean_object`s per call (`Prod`

- `Option.some`; the two `Nat`s are `lean_box`ed scalars, cheap but not free):

```c
    lean_object *consumed = lean_box((size_t)i);
    lean_object *val = lean_box((size_t)value);
    lean_object *prod = lean_alloc_ctor(0, 2, 0);  // Prod.mk
    lean_ctor_set(prod, 0, val);
    lean_ctor_set(prod, 1, consumed);
    lean_object *some = lean_alloc_ctor(1, 1, 0);  // Option.some
    lean_ctor_set(some, 0, prod);
    return some;
```

The Lean lanes return the **same** `Option (Nat × Nat)` shape — so on that axis the
three rows are comparable, and the header's "neither side pays a conversion the other
does not" is _true of the return type_.

**But the lane hands C a different input, constructed inside the window**:

```
BaseN/Bench.lean:1002   let cLane (j : Nat) (_ : Array UInt8) : UInt8 :=
BaseN/Bench.lean:1003     let a := Array.mk (varyTerm j)
BaseN/Bench.lean:1004     match cRefVarintDecode (ByteArray.mk a) with
```

`Array.mk` + `ByteArray.mk` = 2 fresh objects per call, and `varyTerm j` = `dropLast ++ [x]`
= 5 cons cells + 5 array elements per call, **all inside the timed span**; the Lean lanes
(`leanLane`, `atLane`) read a `List` that already exists. The resulting `Option` is consumed
by a `match` and never freed by either side (RC is 1 after the match drops it — the C side
allocates 3 objects per call that the Lean side does not, and the Lean side allocates 5
cells per call that the C side does not).

**Evidence (all three rows are within ~200 ns of each other, so a 190 ns funnel is not a
detail):**

```
varint C reference (hand-written) [5]: median 192 ns/op
varint varintValueAt (1 pass)     [5]: median 148 ns/op
```

A hand-written LEB128 decode of five bytes should not be in the same order of magnitude as
a five-traversal Lean fold. It is, because the funnel is ~190 ns: `scratch/varint-small2.lean`'s
harness floor (`fun _ => 7` through the same `burstLane`) reads **190–194 ns/op** at
`B ∈ {50, 200, 1000}`:

```
harness floor (body = const)     B=1000: median 190 ns/op (max 209)
varintValueAt body              B=1000: median 2405 ns/op (max 2494)      <- interpreter, `lean --run`
varintValue body                B=1000: median 3901 ns/op (max 3941)      <- interpreter, `lean --run`
```

(The last two are `lean --run` — the _interpreter_ — and are quoted only to show the body is
large against the floor; they are not comparable to the compiled 148/231.)

**So the CHANGELOG's headline is not supported by a lane that can resolve it:**

```
CHANGELOG.md:297  `basen-varint-radix` archived with its performance half deferred … This is its §2–§4.
CHANGELOG.md:318  **Measured — the lane's own output, `n = 5`, medians in ns/op over 5 rounds.** Six runs
CHANGELOG.md:324  | C reference     | 190, 189, 194, 173, 150, 118 |
CHANGELOG.md:332  So the four traversals cost more than the C's single pass plus its `lean_object`
CHANGELOG.md:333  allocation, and the single pass is ~25–30% faster than the fold it replaces.
```

"the C's single pass **plus its `lean_object` allocation**" is the one thing the lane cannot
price: the whole row is inside a ~190 ns harness floor whose composition is the very thing
in dispute. `varintValueAt` beating it is real and repeatable (6/6 runs, and 148 vs 192 in
mine); **`varintValue` also beating it is a claim about a 190 ns funnel**, and on a loaded
host it evaporates (mine: the model says `varintValue = 233` and the C model says `192`;
the measured `231` vs `192` is only 39 ns of margin, ~20 % of the floor).

**Fix.** Either (a) hoist `varyTerm j` and the `Array.mk` out of the timed closure so the
C lane decodes the same pre-built buffer the Lean lanes read (the trivial change, and it
changes the C row by the ~2 allocations' cost), or (b) state the funnel in the CHANGELOG
and drop "plus its `lean_object` allocation" — which the lane does not measure. (a) is the
honest one; the C file's own docstring says its job is the same job.

---

### PF-03 — MUST — `packedCands`' proof-term rebuilding is called "priced" and has never been priced

**Code.** `Bench.lean:1104-1123` (lane), README `1962-1975` (the row).

```
Bench.lean:1121    -- and once by passing `bytes := 1`, which made the memcpy reference a 1-byte copy
Bench.lean:1122    -- and priced clock granularity. The cost is the `attach.map` rebuilding
Bench.lean:1123    -- `PackedCand`'s *proof terms*; the figure this lane prints is the row README's
```

The lane's measure takes `cs.length` — the **one** thing a `PackedCand` rebuild does not
change:

```
Bench.lean:1093    let perStep (a : Array UInt8) : UInt8 :=
Bench.lean:1094      match Codec.packedCands Codec.byte byteConsumesByte a 0 (Nat.zero_le _) with
Bench.lean:1095      | [] => 0
Bench.lean:1096      | cs => cs.length.toUInt8
```

**Evidence — the lane aborts on the argument that it cannot be right, not on a number.**
README's rule (`1967-1973`) says a component cannot cost less than the loop it contains:

```
README:1967  **`decodeArray step`** was quoted at cold **12** while `idealCursor` — the bare,
README:1968  allocation-free cursor loop that a `decodeArray` step must _contain_ — is **15**.
```

with `idealCursor` at `15 ns/step` = `61440 ns/call` at `n = 4096`. The `packedCands` row:

```
scratch/bench-run1.txt:64   packedCands (per step) [4096]: 69 ns/op
scratch/bench-run2.txt:65   packedCands (per step) [4096]: 41 ns/op
scratch/bench-mine-1.txt:  packedCands (per step) [4096]: 69 ns/op
```

**41–69 ns/call against the 61,440 ns/call its row calls a lower bound** — a **890–1500×**
version of the 700× inversion the document cites `arrayRead` for deleting. README prints
`packedCands (per step)` in the _cold ns/step_ column as **`430–650`**, i.e. divides this
lane by nothing and compares it to per-step cells. No cell in either direction is defensible.

(The figure is probably right: `lean_box_array` allocates eagerly, so one `packedCands`
call genuinely is ~50 ns. That is the point — the function it is said to price is **85**
ns/call in the burst lane (`Bench.lean:1209-1210`), i.e. `decodeArray` + `attach.map` +
proofs ≈ 35 ns, not 430–650.)

**Fix.**

1. `Bench.lean:1093-1096` — replace the `cs.length` sink with a fold over the candidate
   values **and** the consumed counts (`s * 31 + x.val.1.toUInt8 + x.val.2.toUInt8`), the
   shape the `k` lane at `:1189-1198` already uses. Then the row means something.
2. README shape table — the `packedCands (per step)` cold cell becomes `see note`, not
   `430–650` (the `430–650` pair appears nowhere in this tree's committed bench outputs;
   see PF-17).
3. If the term is to be priced at all, price it **by difference**: `decodeFullArray` minus
   the same decode with `packedCands` inlined as `decodeArray` (one line, no new theorem).
   Quantitatively the size of that term is already bounded by PF-05's numbers.

---

### PF-04 — MUST — The per-step `decodeArray` list term is billed at ~20× its size

**Code.** README `2108-2126`:

```
README:2108  candidate: **18 ns** in both runs. So **4.0–6.4 ns/step is _not_ `packedCands`** — it is the
README:2109  `decodeArray` re-list plus the singleton `PackedCand` allocation in
README:2110  `decodeFullArraySearch`. That residue is what a rewrite would have to attack, and
README:2111  it is a measured number rather than a guess.
```

**Evidence.** The `packedCands` burst lane measures `decodeArray` **and** the `attach.map`
**and** both proof terms, at one cursor, and prints **85/86 ns/call** (`bench-run1.txt:64`,
`bench-run2.txt:65`). The "residue" is the difference between two lanes that both include
`decodeArray`:

```
decodeFullArray k=1 burst median : 13887 (run 1) / 13487 (run 2) ns / 512 steps = 27.12 / 26.34
packedCands   k=1 burst median   :    83 (run 1) /    85 (run 2) ns / 1  step  = 83    / 85
```

Two problems with quoting their difference as "the `decodeArray` re-list":

1. **They are not the same lane.** `packedCands` is `n = 4096` steps/burst with `cands1`
   reading a **different buffer of an 8-buffer pool** off an ignored argument
   (`Bench.lean:1189-1196`: `let a := bufs[j % 8]!`), i.e. it uses `benchBurst`'s
   `burst@8buf` shape while `decodeFullArray` uses the L1-resident one. README says so
   itself at `1999-2003` — and then subtracts them anyway.
2. **The quantities differ by an order of magnitude.** 85 ns of a 27 ns step is 3.1 steps,
   so the subtraction `27 − 0.165` (85/512) is "residue ≈ 27", not 4–6.
   `python3 -c` on the committed cells: `27.56 - 85/512 = 27.39`, `26.64 - 85/512 = 26.47`.
   If instead the 85 is read as a _per-step_ cost (which the burst@8buf shape suggests it
   is), it is **3.1× the whole decode step that contains it** — impossible, and the
   repo names that impossibility twice for other rows.

The 4.0–6.4 figure is the subtraction of two numbers that are not the quantities it names;
its _conclusion_ (the rewrite is not worth it) survives, because the term it describes is
a `List` of one pair, ≤ 60 ns/call by PF-05's independent arithmetic.

**Fix.** Delete `2108-2126` and replace with the derivation that _is_ available:
`decode step (27.56)  −  packedCands, same lane, same buffer, same span`, which requires
one change to `Bench.lean`'s `packedCands` callback (drop `bufs[j % 8]!`, use the argument
`benchBurst` hands it — the L1-resident variant) so the two rows are the same lane. Until
then the sentence is a cross-lane subtraction, which `AGENTS.md` forbids in so many words.

---

### PF-05 — MUST — The `10.22–11.31×` headline compares **one** decode against **eight** passes of a byte-summing loop

**Code.** `README:1847-1880`, `1853-1856`, `2025-2027`. The two rows the headline divides:

```
1855  | `idealCursor` (pure-Lean loop)   | 10674 / 9987 ns            | **2.61 / 2.44 ns/step**   |
1856  | `decodeFullArray` (whole decode) | 14113 / 13638 ns for 512 st | **27.56 / 26.64 ns/step** |
1899  | **ideal `Id.run` cursor loop** … | `idealCursor` (+`(burst)`)  | 4096 | 15 | **2.39–2.76** | …
1900  | `decodeFullArrayRoot` …          | `decodeFullArray` (+`(burst)`) | 512 | see note | **26.34–28.39** | …
```

**Evidence — the arithmetic, from the same table:**

```
$ python3 -c "..."
run1 floor(per-step) 20.85  decode/window 27.56    (10674/4096 ; 14113/512)
run2 floor(per-step) 19.51  decode/window 26.64    ( 9987/4096 ; 13638/512)
per byte of buffer: floor 2.61 vs decode 3.44 (run 1); 2.44 vs 3.33 (run 2)
```

`idealCursor` **sums the whole `n`-byte buffer** (4096 steps); `decodeFullArray` **decodes
an `n/8`-byte window** (512 steps). The document knows this — the `steps/burst` column was
added precisely for it, and `2050-2054` fixes the caption once. But the _headline_ is
`decode-of-512-bytes / (eight × sum-of-4096-bytes)`, so it reports **8×** what
"per step" implies. Per byte of buffer the decoder is **1.30–1.41×** a loop that only sums
bytes, not 10.5×.

The `steps/burst` column is also **inconsistent with itself** in the same table:
`idealCursor`'s cold cell is `15` (= 61440/4096) and its warm cell is `2.39–2.76`
(= 10674/4096), so the cold cell divides a _call_ by the _step count of a different lane's
burst_.

**Fix.** Either divide both rows by their own `steps/burst` (then the row is
`decode 27.56 / 8 = 3.44 vs floor 2.61` ⇒ **1.30–1.41×**, and the honest headline becomes
"the decoder is 1.3–1.4× a byte-summing loop per byte, 19–21× a _step_"), or say in the
headline sentence what it is: _"one decode of an `n/8` window vs eight passes of the
`n`-byte buffer"_. The second is a sentence edit; the first is the claim a reader can use.
Both are needed: the tables are correct, the _derived_ figure is not the ratio of what the
two lanes do.

---

### PF-06 — SHOULD — `"~3–4×, not 10–21×"` is the padded-range defect in the bullet that describes it (fixed)

**Code.** `README:2201`, as it stood at `a466357`:

```
2201  1. **The gap to hand-written C is ~3–4×, not 10–21×.** …
```

**Evidence.** The same section computes `27.11 / 8.44 = 3.212` and `27.45 / 8.55 = 3.211`
and quotes `3.21×` twice (`1165`, `2169`, `2172`); the previous vintage is `~4×`. **No
quotient in the section produces `3.0` on the low end**, and the endpoints (3.212, ~4) are
not represented by `3` and `4`. This is the fourth instance of the class the section is
named for, inside the bullet that warns about it.

**Fix (applied).** `README:2201` now reads "~3.2× (this vintage) / ~4× (the previous one)"
with the derivation, and says why the old form was the same defect.

---

### PF-07 — NITPICK — the `cell-derived` interval's upper end is a cross-run pair, stated as if it were a cell range (annotated)

**Code.** `README:1870-1874`:

```
1870  the same interval from the **full cell range** (all six cells of each row, min and max
1871  included: floor `2.39–2.76`, decode `26.34–28.39`) gives **9.54–11.87×** — a strictly
1872  wider interval.
```

**Evidence.** `python3` over the six floor cells (`10313,10674,11310,9798,9987,10115` ÷ 4096
`= 2.52, 2.61, 2.76, 2.39, 2.44, 2.47`) and the six decode cells (`13887,14113,14534,13487,
13638,13829` ÷ 512 `= 27.12, 27.56, 28.39, 26.34, 26.64, 27.01`):

```
all 36 cross cells:                 min 9.54   max 11.87     <- 28.39 / 2.39
the 4 same-run median quotients:              10.21–11.30
```

So `9.54–11.87` **is** reproducible from the two sets (I had initially believed it was
not — that hypothesis is refuted below). The defect is narrower and real: the **maximum is
a pair of cells from different runs** (run 1's decode max over run 2's floor min), which
the caption ("all six cells of each row") does not say and which is the _opposite_ kind of
mixture to the one the paragraph forbids (it forbids mixing the two _derivations_; this
mixes the two _sessions_). A reader reconstructing `11.87` within one run gets `28.39/2.47
= 11.50` and concludes the sentence is wrong.

**Fix (applied).** The sentence now says the maximum is the cross-run pair `28.39 / 2.39`.

### PF-08 — SHOULD — the encode throughput cells have no lane in this checkout, and the one that exists contradicts them

**Code.** `README:1778`, `1790-1792`:

```
1778  route (`fastEncodeRepeat` 20 MiB/s vs `encodeRepeat` 17 at 4 KiB). The wired surface
1790  `n` = 4 KiB: **32 MiB/s, against 17 for `encodeRepeat` and 20 for the old
1791  "fast" `fastEncodeRepeat`** — **1.6× …** (`32 / 20`), or **1.9×** (`32 / 17`).
```

**Evidence.** `encodeWhole`'s 32 MiB/s lane (`benchEncodeWholeRatio`) is the lane removed by
`codec-audit-round-nine` §7.6 (README `1560-1566`: "no arm asserts it… re-read the call site
by hand"). The only surviving lane prints:

```
scratch/bench-run1.txt:43   encodeWhole (6.5) [4096]: 58668 ns/op  (66 MiB/s)
scratch/bench-run2.txt:43   encodeWhole (6.5) [4096]: 53506 ns/op  (73 MiB/s)
scratch/bench-mine-1.txt:   encodeWhole (6.5) [4096]: 54818 ns/op  (71 MiB/s)
scratch/bench-run1.txt:28   encodeRepeat byte [4096]: 124997 ns/op  (31 MiB/s)
scratch/bench-run2.txt:28   encodeRepeat byte [4096]: 140127 ns/op  (27 MiB/s)
scratch/bench-run1.txt:29   fastEncodeRepeat byte [4096]: 104512 ns/op  (37 MiB/s)
scratch/bench-run2.txt:29   fastEncodeRepeat byte [4096]:  95989 ns/op  (40 MiB/s)
```

So the same program that prints `32` in the README prints **66–73** for `encodeWhole`,
**27–31** for `encodeRepeat` and **37–40** for `fastEncodeRepeat` (and 23/30/40 at 1 KiB/2
KiB). The 32/17/20 triple is from **2026-11-01 10:43** (`044803c`, `git log -S "32 MiB/s"`),
a month and several bench rewrites ago, and the _derived_ headline is off by **2×**:
`73 / 27 = 2.70`, not `1.9`.

(Note the numbers are also internally odd: README calls `fastEncodeRepeat` "20 MiB/s" and
`encodeRepeat` "17" and then computes `32/20 = 1.6` — the _wired_ surface is 1.9× the slow
route and 1.6× the fast one, which is the right shape. The 2026-11-11 run has
`fastEncodeRepeat` **faster** than `encodeRepeat` at every size — 23 vs 20, 30 vs 23, 37 vs
31 — which contradicts the README paragraph's premise that the fast route was "only ~1.2×
better" and "re-stages the accumulator".)

**Fix.** Either restore a lane for the encode ratio (the values are all printed; a
`printLane "encodeWhole"` already exists — the missing row is `encodeRepeat`/`fastEncodeRepeat`
`MiB/s` at the same `n`, which _are_ printed by `benchEncodeRepeat`/`benchFastEncodeRepeat`)
and restamp from one run, or replace the sentence with a pointer to those three lanes. Do
not leave a derived `1.6×`/`1.9×` whose three terms no lane prints.

---

### PF-09 — SHOULD — the C reference is honest but it is the _wrong_ yardstick for the consumer, and the README never says so (partially fixed)

**Code.** `Codec/CRef.c:56-72` (quoted in §1). Judged as a yardstick:

| property                                   | verdict                                                                                         |
| ------------------------------------------ | ----------------------------------------------------------------------------------------------- |
| same job as `decodeWhole Codec.byte`?      | **yes** — one value per byte, `Array` out, `some` wrapper                                       |
| value-checked at run time?                 | **yes** — six inputs incl. `n = 0` and `n = 1` (`Bench.lean:1260-1305`), with an asserted count |
| a straw man?                               | **no** — for the calling convention it targets it is the minimum, and its header says so        |
| the yardstick a downstream consumer needs? | **no** — a consumer slices; it never builds a per-byte `lean_object` array                      |
| does the README say so?                    | **no, before this audit**                                                                       |

**Evidence (three arms, three runs, one process each; `scratch/microbench.c`, 512-byte
window, data-dependent fold sink, window staggered per call):**

```
11:31  load 32.31   C0 parse only 560 ns/op (1.09 ns/step)   C1 960 (1.88)   C2 630 (1.23)
11:33  load 36.10   C0 510 (1.00)                           C1 870 (1.70)   C2 595 (1.16)
11:38  load 42.44   C0 260 (0.51)                           C1 460 (0.90)   C2 285 (0.56)
11:46  load  4.48   C0 370 (0.72)                           C1 650 (1.27)   C2 405 (0.79)
```

Ratios (the only thing a loaded host can support): **`C1/C0 = 1.71, 1.70, 1.77, 1.76`** — the
`lean_object` materialisation is 1.6–1.8× the parse — and **`C1/C2 = 1.71, 1.70, 1.61,
1.61`**, an unboxed same-size output is 1.5–1.7× faster. The **absolute** cells move 2× between
load 32 and load 4 and the **quotients do not**, which is the single cleanest illustration in
this audit of why this repo's rule is "quote the ratio". A second probe (`microbench2.c`) isolates the
axes: a single fused pass instead of build-then-fold changes C1 by nothing (875 vs 870),
`lean_dec_ref` costs nothing (950 vs 870 — slower, i.e. noise), and writing unboxed words
through `lean_array_cptr` is the same (870 vs 870). **The cost is the allocation of the
`lean_object` array itself, ~200 ns for 512 elements, ~0.4 ns/byte.** That is a property of
`lean_alloc_array`'s `malloc`, not of the boxed stores, so it is _the same cost a Lean
`Array.mk` pays_ — which is why the Lean decoder cannot be blamed for it either.

**Fairness statement I can defend:** `CRef.c` is **not** a straw man; the _comparison_ is
unfair to Lean in one direction (C's output protocol is what a Lean caller requires, so
it is charged the same `lean_object` overhead Lean pays) and unfair to C in the other (the
lane builds C's input inside the window). Both are small and both net out; what is _not_
stated anywhere is that **~1.1× of the 3.2× is the reference's materialisation, and none of
it is decoding**. The README's `[W6]` entry and the "hand-written C reference" section read
as though 3.2× were a parse-to-parse ratio.

**Fix (applied).** `README.md` §Performance gains a subsection "What the C column prices —
and what it does not" with the three-arm table, the ratio reading, and the statement that
"the honest yardstick for a downstream consumer is a slice decoder … and this bench has
none". `[W6]`'s judgement-call entry should carry one sentence pointing at it (left for the
`[W6]` owner: the `checks.weaknesses` census asserts grouping by heading, so a `[W6]`
edit must keep its group).

---

### PF-10 — MUST — the `packedCands` burst lanes use the `burst@8buf` shape, so the two rows priced against them are cross-lane (README says so, then subtracts them anyway)

**Code.** `Bench.lean:1189-1210` (quoted in PF-04). `benchBurst "packedCands k=1" n 200
(fun _ => arr) cands1` hands `benchBurst` a single buffer, and `cands1` **ignores it** and
indexes `bufs[j % 8]`. So the printed `packedCands k=1 (burst)` row is the `burst@8buf`
working set (`8n = 32 KiB`), while the row it is compared to (`decodeFullArray`) is
L1-resident. `Bench.lean:1183-1188` even says the rotation exists to defeat hoisting and
is printed "for the record" — but the `(burst)` variant has the same shape.

**Evidence.** Mine (`scratch/bench-mine-1.txt`):

```
packedCands k=1  (burst)       [4096]: min 81, median 81, max 83
packedCands k=1  (burst@8buf)  [4096]: min 81, median 82, max 83      <- same shape, same number
idealCursor      (burst)       [4096]: min 10579, median 10671, max 11181
idealCursor      (burst@8buf)  [4096]: min 10700, median 10872, max 10898
```

When the two variants agree to 1–2 %, the lane is not distinguishing them: the memory
figure the README attributes to `packedCands` ("**This row is the 8-buffer variant, unlike
every other burst row here**", `1999-2003`) is right in law and **unmeasurable in the
printed data**.

**Fix.** In `Bench.lean:1189-1198`, use the argument `benchBurst` provides
(`fun j a => …` with `a` instead of `bufs[j % 8]!`) and keep the 8-buffer variant for a
separate `benchBurst` call with the `@8buf` tag. Then the row is the same shape as
`decodeFullArray` and PF-04's subtraction becomes legal.

---

### PF-11 — MUST — `Bench.lean` is 19 days behind the tree, and the pages that changed are the pages it measures

**Evidence.**

```
$ git log -1 --format=%ci -- Bench.lean
2026-11-08 12:32:19
$ git log --oneline -8
a466357  4d04a7a  36488a1  789ad5d  814d0ea  15acff3  c5c8e84  f809632      (2026-11-27)
```

and the pre-existing scratch runs are `2026-11-11 21:29` — three days after the bench's last
edit, which is how the `packedCands (per step)` cell came to describe a pre-`i % 251` buffer
(PF-17).

`checks.bench` exists in both flakes, but on 2026-11-27/28 it proves the binary **links and
its runtime assertions pass**, not that the README's stamped vintage is current. That is the
same shape `AGENTS.md` records for the gate ("an unimported module is indistinguishable from
a module with no laws"): a bench that has not been re-run is indistinguishable from one
whose numbers are still true.

**Fix.** Add `checks.kind: bench-vintage` in the spirit of `gate-lines`: the bench writes a
one-line marker (`bench-vintage <sha> <load> <iso-date>`) and `flake.nix` fails if the
README's stamped vintage's sha is not an ancestor of `HEAD~0` within N commits of the last
change to `Codec/` or `BaseN/`. Cheaper version: a `#guard_msgs`-style `run_cmd` in
`Axioms.lean` is not possible for a date, so a `flake.nix` `runCommand` that greps README's
vintage sha against `git log -1 --format=%h -- Codec/` and fails on mismatch. Either way,
"the bench was run" must become a fact the build checks, or the next consumer inherits a
stale table silently.

---

### PF-12 — MUST — the varint single-pass lane cannot separate its three rows, and both `AGENTS.md` and `CHANGELOG.md` draw conclusions from the differences

Covered in PF-01 (units) and PF-02 (funnel). The distinct, additional claim:

**Code.** `CHANGELOG.md:332`: "So the four traversals cost more than the C's single pass plus
its `lean_object` allocation, and the single pass is ~25–30% faster than the fold it
replaces."

**Evidence.** `varintValueAt` vs `varintValue` is a **within-Lean** comparison and is the
one claim in that section the lane can resolve: `148` vs `231` ns/op in my run (64 %), and
the six-run table gives `118/138`, `134/173`, `145/205`, `146/212`, `159/230`, `94/137` —
i.e. **~1.45×** (30 %), consistently. ✔ That holds. **The C-side comparison does not**:
`192` vs `231` is 39 ns, ~20 % of the 190 ns harness floor measured in PF-02, and the same
lane's own history (`CHANGELOG:323`: C medians `190, 189, 194, 173, 150, 118` — a **1.6×**
spread) makes a 39 ns gap smaller than the run-to-run spread of the term it distinguishes.
"varintValueAt beats C in 6 of 6" is true of the printed numbers and is not evidence of
anything the lane measured.

**Fix.** State the fold-vs-single-pass result (it is robust), drop or re-lane the C
comparison (PF-02's hoist makes it a real comparison), and stop describing the harness
floor as if it were zero.

---

### PF-13 — SHOULD — `benchBurst` throws away all but one call of each burst, so the printed `ns/op` is an `ns/timed-window / bursts`

**Code.** `Bench.lean:237-243`:

```
237    for i in [0:rounds] do
238      let t0 ← IO.monoNanosNow
239      let mut sink : UInt8 := 0
240      for j in [0:bursts] do
241        sink := sink * 31 + measure (i + j) buffers[(i + j) % buffers.size]!
242      let t1 ← IO.monoNanosNow
243      times := (t1 - t0) / bursts :: times
```

**Evidence.** The sink is a `UInt8` fold with `* 31 + …`; 200 iterations of a `UInt8` fold is
a genuine data dependence, so the loop cannot be hoisted — good. But the clock bracket is
~41 ns granular, and the row prints `(t1-t0)/bursts` with integer division. At the small
`bursts` the decode lanes use (`inner = 3` for `benchDecodeShapes`, `200` for the bursts),
the **per-call** figure for a 4 KiB decode is fine; for `packedCands` 81–86 ns/op the window
is ~16 200 ns over 200 → ~2 ns of quantisation, i.e. 2 %. Not a defect _for these rows_.

The defect is the **label**: `benchBurst`'s docstring (`:170-186`) says "`bursts` back-to-back
calls inside ONE timing window", the row prints `ns/op`, and README divides it by a
`steps/burst` that is `n` for one row and `n/8` for another (PF-05). One unit (`ns/burst`),
one division per row, would end the confusion. Low severity on its own; it is the mechanism
by which PF-05 and PF-03 happened.

---

### PF-14 — SHOULD — the ISO 8601 lane is marked `TEMPORARY` in the source and is documented nowhere but the raw output file

**Code.** `Bench.lean:1336`:

```
1336  /-! ## TEMPORARY speed test: RFC 3339 date-time (AST-shaped, application-style)
```

`parseTimestamp`/`printTimestamp`/`benchIso8601Encode`/`benchIso8601Decode`
(`Bench.lean:1380-1584`) are ~200 lines of an RFC 3339 implementation **inside the bench of a
package whose `[S3]` rule says "no domain-specific leaf codecs"**, and they print
`iso8601 encode fast [23]: 468 ns/op` into every run.

**Evidence.** `grep -n "TEMPORARY\|iso8601\|ISO 8601" README.md AGENTS.md CHANGELOG.md` →
**no output** — the markers are in `Bench.lean` only. Its own output is in neither README
table nor any CHANGELOG entry, which means ~200 lines of a second codec is version-controlled,
compiled, timed and _unreviewed_ — the exact shape `AGENTS.md` describes for a mirror list
with no arm.

Two of its numbers are also un-derivable: `iso8601 encode fast [23]: 468 ns/op` (mine) vs
`1560` (bench-run1) at the same `n = 23` — a **3.3×** swing between two committed runs of
the same lane, which is what a 23-byte measurement looks like when the machine is loaded
(both runs stamp the same load band 1.66–2.18). `benchIso8601Encode` uses `timeBatch` with
`reps = 20`, so the whole timed span for the _fast_ lane is ~9 µs at 468 ns/op — above
granularity, but the 1560 reading is `31 µs`, and both are inside the noise band this host
demonstrates.

**Fix.** Either promote it: a stated purpose (it is the only end-to-end AST-shaped example
the ecosystem has), a README row, and a `benchBurst` shape so it is warm, not cold — or
delete it, since `[S3]` puts formats in their own package and no theorem in either repo
mentions `Timestamp`.

---

### PF-15 — SHOULD — the harness floor (~190 ns/op) is invisible in `burstLane` and dominates small-`n` rows

**Code.** `BaseN/Bench.lean:813-838`; the codec twin `Bench.lean:193-249`.

**Evidence** (`scratch/varint-small2.lean`, an identical `burstLane`, body = `fun _ => 7`,
on the same host, load 31–40):

```
harness floor (body = const)     B=1:    median 500 ns/op (max 44375)
harness floor (body = const)     B=5:    median 233 ns/op (max 275)
harness floor (body = const)     B=50:   median 194 ns/op (max 197)
harness floor (body = const)     B=200:  median 192 ns/op (max 193)
harness floor (body = const)     B=1000: median 190 ns/op (max 209)
```

The floor is **~190 ns/op — constant in `B`**, i.e. it is per _call_, not per _batch_.
At `B = 1` the floor is `500` with `max 44375`; the four `times` values that make the median
there include a 44 µs outlier, which is what `medianOf` on 5 samples hides.

`varintValueAt` is **148 ns/op** — _below_ the floor. That is not a contradiction (the floor
is measured for a different closure; allocation-elision and branch prediction differ), but it
means **no row in `benchVarint` can be read as a compute measurement** without the floor
printed beside it. The codec's `benchBurst` has the same structure and the same absence; its
rows are 10–14 µs, so the floor is diluted to ~1.5 %, which is why nobody noticed.

**Fix.** Print the floor once per process (`benchBurst "harness floor" … (fun _ => 7)`) and
state it in `AGENTS.md`'s measurement rules; refuse to print a row whose median is below
`3 ×` the floor (the `benchRatio` "memcpy below clock granularity" guard is the same idea).

---

### PF-16 — NITPICK — the 55 MB binary and the 15-minute default run

`bench 4096 4096` on this host took **~40 s** wall (mine) — acceptable. The default `n` is
1 MiB and `decodeFull` at `n = 4096` already costs **96 ms/op** × 20 reps × 15 samples ≈ 29 s
_for that lane alone_, so the default caps are load-bearing and are documented
(`Bench.lean:1601-1612`). No action; recorded because a consumer re-running the bench on a CI
box will hit the caps and think the lane skipped.

---

### PF-17 — MUST — three cells are quotes of a program the bench no longer is (one fixed, two open)

| cell                     | README            | what the lane prints now               | status                            |
| ------------------------ | ----------------- | -------------------------------------- | --------------------------------- |
| `packedCands (per step)` | `430–650`         | `41` (11-11), `69` (11-11, 11-28)      | **fixed** — row is now `see note` |
| `packedCands k=1`        | `85 / 86 / 87`    | `83/85/86` at 11-11, `81/81` at 11-28  | open                              |
| `packedCands k=2`        | `105 / 106 / 107` | `101/104` at 11-11, `102/102` at 11-28 | open                              |

**Evidence.** The `85/86/87` triple is the row at `README:2011`; `2068` and `2115` quote
`83 / 86` and `101 / 104` for the same rows in the same document — three different triples
for one lane (`grep -n "85 / 86 / 87\|83 / 86\|101 / 104" README.md`), and the lane's own
output is a fourth. Two after-the-fact commits (`0c014bf`, `3ec836e`) rewrote the row
without re-running it.

**Fix.** Re-run on an idle host, regenerate all three cells from one run, and add the
`checks.gate-lines` treatment (a generated block) to the performance tables — the mechanism
exists in `flake.nix` and covers only the gate block today.

---

### PF-18 — MUST — `README:2121` calls a 2-candidate decode "**49.55–51.04 ns/step**"

**Code.** `README:2120-2126`: "the numbers say the rewrite is worth **4.0–6.4 ns/step** of a
**49.55–51.04 ns/step** decode".

**Evidence.** The table row is `| decodeFullArray k=2 | 24874 / 25372 / 25825 | 25126 / 26130 /
26508 | **49.55 / 51.04** |` — 512-byte windows, so a _call_ decodes 2 × 512 values, and the
`k = 1` row's `27.56` is likewise per window. Calling `49.55` a per-step figure is the
`steps/burst` confusion of PF-05 applied to a row where the caption is right. It is also
inconsistent with `k = 1` one column over: the second candidate costs `21.99–24.40 ns/step`
by the section's own derivation, so `k = 2` is `27.56 + 24.40 = 51.96 ns` **per window**,
and per step of the 512-window it is `101.5 ns/value`. Either the row is a per-window figure
(and the word "ns/step" is wrong) or the `k = 1` row is, and they cannot both be.

**Fix.** One unit for all three rows: `ns per 512-byte window`, and derive "per value" in
prose where needed. This is the same edit PF-05 needs.

---

### PF-19 — SHOULD — the encoder's own docstring says `encodeArray` has "no per-element intermediate", which is true, and shows `s₁ ++ s₂`, which is not free

`Codec/Packed.lean:1767-1773` ("Folding `encodeArray` removes the intermediate — the
per-element write goes straight into the accumulator") and `encodeArray`'s `Codec.seq` arm:

```
Codec/Packed.lean:173-174   (encodeArray d₁ x₁).bind fun s₁ =>
                              (encodeArray d₂ x₂).map fun s₂ => s₁ ++ s₂
```

`++` on an `Array` copies `s₁`, so a **composite value** (a tuple, or any `seq` chain)
re-copies every byte produced by the left half once per `seq` node. For the flat
`encodeWholeRepeatAcc` (`:1775-1779`) the accumulator is copied once per element
(`acc ++ a`), which is why the measured lane reads 27–73 MiB/s at 4 KiB — 13 ns/byte for
copying one byte. `[S]`-level attribution would put it in `encodeArray`'s `seq` arm, and it
is _not_ in the named causes list. (No theorem moves; this is a documentation gap.)

**Fix.** One sentence in `[W6]`'s cause list, and a lane that encodes a `seq`-shaped value
(2-tuple) to price the per-`seq` copy.

---

## 2. What is _right_ here (so the next reader does not re-derive it)

These were hypotheses I expected to break and could not:

1. **The burst guard is real.** `eraseDups ≥ 2` plus "not all zero" (codec `Bench.lean:206-215`,
   basen `Bench.lean:822-829`) is the right pair, and `hoistProbe` mutation-tests it on every
   run (basen). I tried to construct an invariant closure that passes it and could not: any
   measure that ignores `j` fails `eraseDups` by construction, and a measure that varies only
   outside the sink fails "not all zero" by construction. The failure it _cannot_ catch is a
   measure that varies its _sink_ but not its _input_ — `packedCands`'s `cands1` varies the
   sink seed and the buffer, so it is on the right side of the line, but
   `Bench.lean:1183-1188` documents that this is a **judgement by the author**, not an
   assertion. (Recorded as an observation, not a finding: I could not demonstrate a fold that
   passes all three arms.)
2. **The C reference is value-checked against the decoder before any number prints**, with an
   asserted count and `n = 0` / `n = 1` in the set (codec `:1260-1305`, `:1311`; basen
   `:870-905`, `:906`). Both also re-check the round trip on the _write_ side. That is a real
   check and it fired correctly when I ran it ("C reference value check: 6 of 6 inputs agree
   with decodeWhole").
3. **The `packedCands` k-premise is asserted** (`k1 = 1 ∧ k2 = 2`, `Bench.lean:1197-1200`) and
   two buffers differing only at index 0 were _corrected_ to differ at the cursor
   (`1183-1188`). That is the right kind of check.
4. **`medianOf` on 5 samples rather than a mean or a min** is the right choice for a decaying
   round sequence, and the comment explaining _why_ (mean averages the cold start; a
   best-of picks up 41 ns granularity) is accurate.
5. **The 3.2× ratio reproduces from a 19-day-old bench.** Mine: `3.188 / 3.165` against the
   README's `3.212 / 3.211`. The _value_ is durable even though the source file's other rows
   are not.
6. **`CRefVarint.c`'s domain guard** (`shift >= 64`, `:88-90`) is a real bound, documented, and
   the lane's buffer stays inside it after a measured withdrawal (nine groups → five, because
   nine overflowed `uint64`). That is the right way to narrow a lane.

---

## 3. Optimisations left on the table (realistic, and their axiom cost)

| #   | change                                                                                                                                                                                                                                                                                                                                                                                       | expected gain                                                                                                                                                                                                                                                                                                                                                                                                           | axiom risk                                                                                                                   |
| --- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------- |
| O1  | `decodeArray` → `decodeArrayStep : … → Option (α × Nat)` for the _search_ (keep the `List` oracle, prove `List` = `map` of the singleton as the existing `decodeArrayFast_eq` does)                                                                                                                                                                                                          | the per-step `List` is ~1 allocation × 3 cells; by PF-05 the whole decode is 1.3–1.4× a byte-sum loop, so **most of the 27.56 is the oracle's shape** — plausibly 2–4× on slice decoders                                                                                                                                                                                                                                | none: a `def` + an equality theorem in the existing style (`[propext, Quot.sound]`, the same recipe as `decodeArrayFast_eq`) |
| O2  | `decodeFullArraySearch` receives `PackedCand`s built by `attach.map`; the search only reads `.val` and the two proofs are never _used_ outside `decodeFullArrayFast`. A `--` "step then search" formulation drops both per-step proof terms                                                                                                                                                  | priced at **< 60 ns/call** by the `packedCands`-lane arithmetic (85 ns for the whole candidate build incl. `decodeArray`); so ≤ 6 % of the step                                                                                                                                                                                                                                                                         | none, if stated as an equality against the existing definition; the `termination_by` pair is unchanged                       |
| O3  | `encodeWholeRepeatAcc`'s `acc ++ a` → an `Array.push` fold (`Array.push` is amortised O(1))                                                                                                                                                                                                                                                                                                  | measured 27–73 MiB/s at 4 KiB, i.e. **13 ns/byte for a one-byte copy** — the encoder is dominated by the per-element `++`                                                                                                                                                                                                                                                                                               | none (`encodeArray_eq` composes); a new theorem `encodeWholeRepeatAcc_eq` in the style of the existing ones                  |
| O4  | the `Bytes`/`Suffix` fast path builds its suffix via `Array.toList.drop … .toArray` (`Packed.lean:153-154`). Measured: `transport List vs seam [65536]: 352500 ns vs 9375 ns` (run 1), `367458 ns vs 5708 ns` (mine) — **37–64×**, the largest single term in existence                                                                                                                      | **not taken, deliberately**, and the recorded reason is sound: `Array.toList_extract` reports `Classical.choice`, and the cursor wrap needs `System.Platform.numBits = 64` (`Packed.lean:1533-1571`). **But note**: only `decodeFullFastRoot` builds a suffix; `decodeWhole` never does, so **no consumer of the wired surface pays this**. The `[W6]` cause list should say so rather than imply it is on the hot path | unchanged                                                                                                                    |
| O5  | `Codec.decodeWholeBytes` packs through `bytesToArray` (`List.ofFn`, one box per byte). A `Bytes n → Array UInt8` seam would delete the packing, but `bytesToArray_size` already needed named lemmas to avoid a `simp`-induced `Classical.choice` leak (`Packed.lean:75-84`). **Not worth it**: measured `decodeWholeBytes` is value-checked but unbenchmarked, and the packing is O(n) once. | small                                                                                                                                                                                                                                                                                                                                                                                                                   | **high** (`List.ofFn` reasoning is where this repo has leaked `Classical.choice` before — `Packed.lean:77-80`)               |

**The realism note.** O1 and O3 are the only two that attack what the measurements say is
large (the oracle's shape, the encoder's per-element copy). Both are _new `def` + equality
theorem_ work in a recipe this repo has executed six times (`decodeArrayFast_eq`,
`encodeWhole_eq`, `decodeWhole_eq`, …). O2 is smaller than the README claims. O4 is a
`Classical.choice`-blocked optimisation that `AGENTS.md` is right to refuse — and that no
consumer actually pays.

---

## 4. Refuted / could not confirm

| hypothesis                                                                            | verdict                                                                                                                                                                                                                                                                                                                                                                                                                                                             |
| ------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| **"The stamped vintage (2026-11-09) is not reproducible at all."**                    | **REFUTED.** Load/duration aside, `bench-run2.txt` (11-11) and my run (11-28) print identical _ratios_ for the C comparison (`3.212/3.211` vs `3.188/3.165`) and identical enough absolute cells that the `10.22–11.31×` headline would re-derive. The vintage is a real run of the current bench.                                                                                                                                                                  |
| **"`benchBurst`'s guard passes vacuously, as it did before `ada10de`."**              | **REFUTED for the guard; could not confirm for the rows.** The guard is `eraseDups ≥ 2 ∧ ¬allZero`, and `hoistProbe` (basen) proves an invariant fold is rejected _on every run_. What I could **not** confirm is that `packedCands k=1/2`'s closures _would_ pass had they been invariant: with `bufs = pool` where `pool = Array.range 8                                                                                                                          | >.map (Array.mk ∘ List.ofFn (k*7+i)%251)`, **`bufs`is an`Array`, not a function** — applying `[j % 8]!`to an`Array`of 8 gives the same 8 buffers forever, so the sink is non-invariant, and the guard is not vacuous *here*. (It nearly was: an`Array.range 8 | >.map`returning an`Array`is indexable, so the code is correct, but`1183-1188`'s prose reason — "vary the BUFFER" — is not the reason the guard passes: the loop varies **`j`**, and `j`only reaches the sink through`bufs[j%8]`, which repeats every 8. That works. I tried to make it fail and could not.) |
| **"`CRef.c` is a straw man (does less work than the Lean path)."**                    | **REFUTED.** It does the same job, allocates the same output shape, is value-checked on 6 inputs including `n = 0`/`1`, and its per-byte allocation cost is _the same `lean_object` cost Lean pays_ (`microbench2`: unboxed stores through `lean_array_cptr` cost the same; the cost is `lean_alloc_array`). The **comparison** is biased in the other direction: the varint lane builds C's input in-window (PF-02).                                               |
| **"`decodeArray` allocates more than the README says."**                              | **Could not confirm quantitatively.** The `packedCands` lane says the whole per-step candidate build is 85 ns/call; by PF-05's per-byte figure the decode is 3.44 ns/byte × 512 = 1760 ns per window = 3.44 ns/step, and 85 ns does not fit inside 3.44 ns. The two lanes disagree by 25×, and I believe **neither** number prices the term the README attributes to it. Reported as PF-04 (the subtraction is illegal) rather than as a claim about the allocator. |
| **"`varintValueAt` beats the C reference (6/6) because it is a better algorithm."**   | **REFUTED as an explanation.** It beats it by ~40 ns on a ~190 ns funnel (PF-02/PF-15); the fold/single-pass comparison (1.45×) is the one the lane can resolve.                                                                                                                                                                                                                                                                                                    |
| **"The `[W6]` `3.2×` table's rows were pasted from different sessions."**             | **REFUTED.** `bench-run2.txt` reproduces every cell of the client table (`4323/13881`, `4380/14052`) and the 8buf column. The table is one run.                                                                                                                                                                                                                                                                                                                     |
| **"Something in `Bench.lean` can be dead-code-eliminated despite the sink."**         | **REFUTED for the lanes I could inspect.** Every measure ends in a `match` on an `Option` whose payload feeds a `foldl`, and `benchBurst`'s outer loop chains into a `UInt8` sink read at the end. The one genuine elision I found is the _old_ `packedCands` `cs.length` sink (PF-03), which is a length, not a value.                                                                                                                                             |
| **"`benchCReference`'s window trick makes both sides pay the same `Array.extract`."** | **TRUE (checked).** Both `cLane` and `lLane` call `window j a = a.extract off (off + a.size/8)` (`:1330-1345`). So the 3.2× is extract-inclusive on both sides, and the extract is a 512-byte `memcpy`. This _flatters_ nothing; if anything it dilutes both by ~equal amounts.                                                                                                                                                                                     |
| **"`9.54–11.87×` is not producible from the two cell sets."**                         | **REFUTED** (my own first hypothesis). `python3` over all 36 cross cells gives `min 9.54, max 11.87` exactly. The finding shrank to the narrower PF-07 (the max is a cross-_run_ pair, which the caption does not say). A number that is hard to reconstruct is not thereby a number that was never measured.                                                                                                                                                       |
| **"The `packedCands (per step)` row is a fencepost error."**                          | **Could not confirm.** 41–69 ns/call is a plausible cost for `lean_box_array` + one `decodeArray` step + `attach.map`; the defect is that it is _quoted as a per-step cell_ and compared against values 3 orders of magnitude away (PF-03/PF-17).                                                                                                                                                                                                                   |

---

## 5. Changes I made to the working tree (read-only on `Codec/`, `BaseN/`)

`README.md` only, 90 lines; `nix build .#checks.aarch64-darwin.formatting` exits 0.

- PF-06: the `"~3–4×"` bullet now states the two vintages and explains the derivation defect.
- PF-07: the `9.54–11.87×` cell-derived interval now says its upper end is the cross-run
  pair `28.39 / 2.39`, not a cell of either run.
- PF-03/PF-17: the `packedCands (per step)` cold cell is `see note`, and the paragraph that
  quoted `430–650` now records the three measured cells, the 2026-11-08 buffer change that
  invalidated it, and that no committed artifact carries the pair.
- PF-09: new subsection "What the C column prices — and what it does not" with the three-arm
  probe, the ratio-only reading, and the slice-decoder boundary on `[W6]`.
- PF-05/PF-18: new subsection "What the `10.22–11.31×` headline compares — and what it does
  not", with the `4096` vs `512` division made explicit and the `1.30–1.41×` per-byte figure.

Not edited (out of a README reviewer's reach, or needs a decision): `Bench.lean` (PF-03,
PF-10, PF-13, PF-14), `BaseN/Bench.lean` (PF-01, PF-02, PF-15), `AGENTS.md` (the varint
per-step triple), `CHANGELOG.md` (PF-12), `Codec/Packed.lean`'s `encodeArray` docstring
(PF-19).
