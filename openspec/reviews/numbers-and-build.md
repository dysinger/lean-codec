# Review — numbers, build claims, repo hygiene (`NB-`)

Reviewer prefix: **NB-**. Scope: `/Users/user/_/lean-codec`, `/Users/user/_/lean-basen`,
`/Users/user/_/lean-nix-flake-template`. Mandate axes A–E plus the extended F/G/H.
Read-only on library files; only `scratch/` probes (deleted after use) and this report
were written.

**Host load was ~51 throughout. No timing figure here is evidence**; other reviewers own
performance. Where a claim needed a run, `nix develop --command lake build` was run once
per repo (codec 15 jobs, basen 31 jobs — both green) and its printed lines are quoted as
the environment-of-record.

## Summary counts

| severity                    | count                 |
| --------------------------- | --------------------- |
| MUST                        | 3                     |
| SHOULD                      | 5                     |
| NITPICK                     | 4                     |
| **total**                   | **12**                |
| refuted / could-not-confirm | 3 (listed at the end) |

The three MUSTs are all the same shape the repos themselves name: **a count that a check
never reads has rotted.** Two are in `Axioms.lean` prose blocks that their own header
paragraphs claim "cannot rot"; one is a stated interval whose own listed intermediates
contradict it.

---

## MUST

### NB-M1 — `lean-codec/Axioms.lean` "Current state" table says `427 = 345 + 82`; the gate prints `447 = 365 + 82`

- **Location:** `lean-codec/Axioms.lean:145` (total), `:149` (gated `345`).
- **Stated figure:** `**427** public theorems are covered`; gated = **345**.
- **What the code/environment says:** the gate prints `447 public theorems partitioned,
365 gated and 82 allowlisted`, and the asserted constants are `expectedPub := 447`,
  `expectedGated := 365`, `expectedAllow := 82` (`Axioms.lean:1853,1858,1859`).
- **Arithmetic run:**

  ```
  $ cd lean-codec && nix develop --command lake build 2>&1 | grep 'partitioned'
  info: Axioms.lean:1599:0: axiom gate: 447 public theorems partitioned, 365 gated and 82 allowlisted

  $ grep -n 'let expectedPub\|let expectedGated\|let expectedAllow' Axioms.lean
  1853:  let expectedPub := 447
  1858:  let expectedGated := 365
  1859:  let expectedAllow := 82

  prose: 345 + 82 = 427
  gate : 365 + 82 = 447      delta = 20 (all in the gated bucket)
  ```

- **Root cause, measured:** `git show 79c8ffb -- Axioms.lean` shows the commit that
  bumped the constant _without touching the prose_:

  ```
  -| **total** | **345** |
  -  let expectedPub := 427
  -  let expectedGated := 345
  +  let expectedGated := 346
  ```

  The prose table was never revisited; the gated count has since gone 346 → 365 and the
  prose still says 345/427.

- **Why nothing caught it:** `lean-codec/Axioms.lean`'s `headerNumbers` does **not** read
  the source text — it asserts the `expected*` constants only. Confirmed:

  ```
  $ grep -c 'IO.FS.readFile' lean-codec/Axioms.lean
  0
  ```

  Contrast `lean-basen/Axioms.lean`, which _does_ `IO.FS.readFile "Axioms.lean"` and binds
  the prose. So codec's header table is exactly the "transcribed number beside a green
  gate" class that codec's own AGENTS.md §"Adding a gate arm" says was closed.

- **Verdict:** FALSE as committed. The table does not reproduce.
- **Exact correction:** edit `Axioms.lean:145` → `**447** public theorems are covered`,
  `:149` → `| gated (\`gatedNames\`) | **365** |`. Better (and the durable fix): copy
basen's `digitsAfter`-from-`IO.FS.readFile`binding into codec's`headerNumbers`so the
"Current state" block and the`thmInfo`/`defnInfo` table are read out of the source and
  compared, not transcribed. Without that, this is fixed only until the next law lands.

### NB-M2 — `lean-codec/Axioms.lean` `ConstantInfo` census table says `thmInfo 771` / `defnInfo 348`; environment is `793` / `353`

- **Location:** `lean-codec/Axioms.lean:43` (`771` counted, `427` in universe),
  `:44` (`defnInfo` `348`), `:50` (`771 today`).
- **Stated figure:** `thmInfo` **771**, `defnInfo` **348**.
- **What the environment says:** the gate's own census prints `thm 793 … def 353`; a
  `run_cmd` probe over `env.constants` reproduced the whole split.
- **Evidence (command + output):**

  ```
  $ cd lean-codec && nix develop --command lake build 2>&1 | grep 'constant kinds'
  info: Axioms.lean:1920:0: axiom gate: constant kinds — thm 793 (gated + allowlisted),
  def 353 (mention proxy), opaque 0 / axiom 0 (no arm, must be 0),
  induct/ctor/rec/quot 30 (machinery, not walked); …

  # probe: scratch/nb-census.lean (deleted after use)
  $ nix develop --command lake env lean scratch/nb-census.lean
  CENSUS thm 793 def 353 induct 8 ctor 14 rec 8 quot 0
  ```

- **Arithmetic run:**

  ```
  thmInfo : prose 771 | env 793 | delta 22
  defnInfo: prose 348 | env 353 | delta  5
  induct/ctor/rec/quot: prose 8+14+8+0 = 30 | env 8+14+8+0 = 30 | delta 0  (split is CORRECT)
  ```

  So the `induct/ctor/rec/quot` row `8 / 14 / 8 / 0` is **right** (verified), and the build
  prints only their sum `30` — that sub-claim is independently correct. The two rows that
  are wrong are the two the table itself flags as "the two numbers" a reader must not
  confuse.

- **Why nothing caught it:** the census arm deliberately _prints_ these rather than
  asserting them (`Axioms.lean:1897`: "they are **printed, not asserted** — asserting them
  would make the gate fire on unrelated edits"). That decision is defensible for the
  fired-on-every-edit problem, but it means a transcribed constant in the table beside the
  print has no reader. The printed line is authoritative and the table is stale by 22/5.
- **Verdict:** FALSE as committed. Table ≠ its own build print.
- **Exact correction:** `:43` → `**793** counted, **447** in the universe` (the `427` in
  that cell is also NB-M1's stale total); `:44` → `348` → `353`; `:50` → `771` → `793`. If
  asserting them is off the table (per the comment at `:1897`), then **delete the numeric
  cells and point at the printed line** — AGENTS.md's own rule: "a number a reader cannot
  re-derive from a command will be wrong within one change. Generate it, assert it, or
  delete it in favour of a pointer."

### NB-M3 — `lean-codec/README.md` gap-to-floor interval: the four listed quotients contradict the stated range

- **Location:** `lean-codec/README.md:2096-2099`.
- **Stated figure:** the gap-to-floor is `19.02–20.93×` "taking all four same-run
  quotients of the medians (`49.55 / 2.61 = 18.98`, `49.55 / 2.44 = 20.31`,
  `51.04 / 2.61 = 19.56`, `51.04 / 2.44 = 20.92`; the extreme pair stated is the min and
  max of those four, computed with `python3` rather than by eye)".
- **What the numbers actually are:** the four **listed** values are `18.98 / 20.31 /
19.56 / 20.92`; their min/max is `18.98 / 20.92`. The **stated range** `19.02–20.93`
  is producible only from the _unrounded_ medians and does **not** equal the min/max of
  the four listed values. The sentence "the extreme pair stated is the min and max of
  those four" is false of the four it lists.
- **Arithmetic run:**

  ```
  # from the k=2 table (README:2057-2059 cells) and the floor table (README:1855):
  k2  = [25372/512, 26130/512] = [49.5547, 51.0352]
  fl  = [10674/4096, 9987/4096] = [2.6060, 2.4382]

  from ROUNDED cells (what the README lists):
    49.55/2.61 = 18.98   49.55/2.44 = 20.31
    51.04/2.61 = 19.56   51.04/2.44 = 20.92     -> min 18.98, max 20.92
  from UNROUNDED medians (what the range uses):
    49.5547/2.6060 = 19.02   49.5547/2.4382 = 20.32
    51.0352/2.6060 = 19.58   51.0352/2.4382 = 20.93   -> min 19.02, max 20.93
  ```

  The four listed intermediates and the range are **two different derivations**, and the
  range's endpoints sit _outside_ the span of the four numbers printed beside them
  (`19.02 > 18.98`, `20.93 > 20.92`). By the repo's own definition of the padded-range
  defect ("a range must contain its own derivation's endpoints; derive the interval
  twice… and say which one you are quoting") this paragraph both mixes derivations **and**
  claims it did not.

- **Verdict:** the stated range `19.02–20.93` is _correct_ if derived from the six
  unrounded medians; the four listed quotients are _correct_ if derived from rounded
  cells; **the prose asserting they are the same derivation is false.** This is the same
  defect class the paragraph immediately below it (`~19.6–22.0`, `~20–22×`) says it exists
  to fix, re-fired in the fix.
- **Exact correction:** pick one derivation and make the four listed values match the
  range. Either state the four as `19.02 / 20.32 / 19.58 / 20.93` (unrounded, range
  `19.02–20.93`) **or** state the range as `18.98–20.92` (rounded, as listed). Do not leave
  four intermediates whose min/max is `18.98/20.92` under a range of `19.02–20.93`.

---

## SHOULD

### NB-S1 — `lean-basen/Axioms.lean` theorem-allowlist decomposition: prose `46 + 14`, measured `49 + 11` (sub-parts wrong, total right)

- **Location:** `lean-basen/Axioms.lean:1624-1629`.
- **Stated figure:** "Of the 60 allowlisted, **46** are the ones the suffix classifier drops
  (`*.inj` ×9, `*.injEq` ×9, `*.sizeOf_spec` ×11, `*.eq_def` ×17) and **14** are the
  hand-reviewed ones that the classifier does _not_ match (`brecOn.eq` ×2, `*.go` ×6,
  `Run.step`, `RunThenTail.step`/`htail` ×2, `RunThenTail.mk.inj`/`injEq`/`sizeOf_spec`
  ×3)".
- **What the environment says:** suffix-classified = **49**, hand/other = **11**.
- **Evidence (command + output):** `scratch/nb-allow2.lean` (deleted):

  ```
  $ cd lean-basen && nix develop --command lake env lean scratch/nb-allow2.lean
  inj 10 injEq 10 sizeOf_spec 12 eq_def 17  sum-suffix 49
  other (11):
    BaseN.Base32.B32.brecOn.eq
    BaseN.Base64.B64.brecOn.eq
    BaseN.Base32.b32BytesOf_ofBytes.go
    BaseN.Base32.b32Split_ofBytes_ofBytes.go
    BaseN.Base32.b32Split_shape.go
    BaseN.Base64.b64BytesOf_ofBytes.go
    BaseN.Base64.b64Split_ofBytes_ofBytes.go
    BaseN.Base64.b64Split_shape.go
    BaseN.Common.Run.step
    BaseN.Common.RunThenTail.step
    BaseN.Common.RunThenTail.htail
  ```

- **Arithmetic run:**

  ```
  prose suffix: 9 + 9 + 11 + 17 = 46     measured: 10 + 10 + 12 + 17 = 49
  prose hand  : 2 + 6 + 1 + 2 + 3 = 14   measured: 11
  prose total : 46 + 14 = 60             measured: 49 + 11 = 60   (total agrees, parts do not)
  ```

  Three sub-counts are each low by one (`inj 9→10`, `injEq 9→10`, `sizeOf_spec 11→12`).
  And the prose's hand list names `RunThenTail.mk.inj`/`injEq`/`sizeOf_spec` ×3 as things
  "the classifier does _not_ match" — but those three **end in** `.inj`/`.injEq`/
  `.sizeOf_spec`, so `isGeneratedAux` **does** match them; they are inside the 49, not the 11. That is why the prose hand total is 3 too high and the suffix total 3 too low: the
  same three entries were filed on the wrong side.

- **Verdict:** FALSE. This is precisely AGENTS.md's recorded "correct total with wrong
  parts" shape (`13 + 4 + 2 = 19`, round six), and the grand total `60` is asserted
  (gate: `764 = 704 + 60`) which is exactly why the wrong _sub_-parts passed.
- **Exact correction:** `:1624` `**46**` → `**49**`, `**14**` → `**11**`; rewrite the
  parenthetical to `*.inj ×10, *.injEq ×10, *.sizeOf_spec ×12, *.eq_def ×17` and the hand
  list to the 11 entries above (`brecOn.eq ×2, *.go ×6, Run.step, RunThenTail.step,
RunThenTail.htail`) — **drop** the `RunThenTail.mk.{inj,injEq,sizeOf_spec}` ×3 from the
  hand list, they are suffix-matched. Better: compute the split in the gate and assert it,
  as the def-side "decomposed by cause" table already is.

### NB-S2 — `lean-basen/Axioms.lean:1678` "`grep -c '^#print axioms'` reports **698** against `gatedNames`' **691**" — stale by 13, self-consistent so it reads as measured

- **Location:** `lean-basen/Axioms.lean:1678-1679`.
- **Stated figure:** 698 blocks vs 691 `gatedNames`, "the seven `RadixCodec`/`Varint`
  `eq_def` blocks".
- **What the tree says:** 711 blocks, 704 `gatedNames` — the **same numbers the file's own
  header states** at `:45,:61` and that `headerNumbers` asserts.
- **Arithmetic run:**

  ```
  $ cd lean-basen && grep -c '^#print axioms' Axioms.lean
  711
  $ python3 (parse gatedNames from source)
  gatedNames entries: 704
  711 - 704 = 7   (the "seven extras" is still right)

  prose here: 698 - 691 = 7   (also internally consistent, but both absolute values stale)
  ```

  The stated 698/691 were **true at commit `029a077`** (`git log -S "reports **698**"`),
  where `blocks = 698` and `gatedNames = 691`; six more law pins landed since and neither
  number in this sentence moved.

- **Why nothing caught it:** `headerNumbers` binds only two prose markers — `carries **`
  (→ 707) and `universe is **` (→ 764) — plus the _constant_ `statedPrintBlockCount := 711`.
  It never reads this `N against M` sentence in the middle of the module docstring. The
  §8.5 binding that the header says "cannot rot" was applied to the header's own two
  sentences, not to this one five hundred lines down.
- **Verdict:** FALSE. A remembered pair whose _difference_ is still right and whose
  _values_ are 13 stale — the most deceptive form, since a reader checking `698−691=7`
  concludes it was measured.
- **Exact correction:** `:1678` `**698**` → `**711**`, `**691**` → `**704**`. Or delete the
  absolutes and keep the relation ("seven more blocks than `gatedNames`, being the 3
  `Codec.*` pins and the 4 `eq_def` blocks"), which is the derivable claim.

### NB-S3 — `lean-basen/Axioms.lean:1649` "187 = 169 + 18" is a remembered transcription nothing reads

- **Location:** `lean-basen/Axioms.lean:1649` (and the table `:1641-1646`).
- **Stated figure:** `187 = 169 + 18` defs.
- **What the environment says:** `187 public definitions covered, 169 mentioned and 18
allowlisted` — **the numbers are correct** (gate line quoted below).
- **Evidence:**

  ```
  $ cd lean-basen && nix develop --command lake build 2>&1 | grep 'public definitions'
  info: Axioms.lean:4201:0: basen axiom gate: 187 public definitions covered, 169 mentioned and 18 allowlisted (mention proxy)
  $ grep -n 'expectedDefs\|expectedMentioned\|expectedDefAllow' Axioms.lean
  4225:  let expectedDefs := 187
  4226:  let expectedMentioned := 169
  4227:  let expectedDefAllow := 18
  ```

- **The defect is not the number — it is that the number is not _bound_.** The def check
  compares the three constants to the environment; the **prose sentence** `187 = 169 + 18`
  at `:1649` is read by nothing (the only `IO.FS.readFile` bindings are the two theorem
  markers). So this sentence is in the exact state the header's own §8.5 paragraph says is
  impossible ("If this paragraph drifts, the build names the figure") — it can drift
  freely and the build stays green. It agrees today by luck/freshness, not by check.
- **Verdict:** value TRUE now, **binding absent** — a latent MUST one edit away.
- **Exact correction:** add a third `digitsAfter paragraph "\`BaseN\` namespace (after
  dropping compiler machinery) | **"`-style binding, or simpler: extend the existing
`digitsAfter`reads to pull`187`, `169`, `18`from the def table and compare with`defs.size`/`mentionedCount`/`definitionSurfaceAllowlist.size`. Until then, state in
  the paragraph that these three are _constants-checked, prose-unchecked_, so the next
  reader does not trust the §8.5 claim for them.

### NB-S4 — `lean-codec/AGENTS.md:75` "26 more `codec` changes" does not reproduce under any reading

- **Location:** `lean-codec/AGENTS.md:75`.
- **Stated figure:** "the last downstream port (`lean-basen`, 2026-10-18) was followed by
  **26 more `codec` changes**."
- **Evidence / arithmetic run:**

  ```
  $ ls openspec/changes/archive/ | awk -F- '{d=$1"-"$2"-"$3; if (d > "2026-10-18") print}' | wc -l
  22                                    # total archived changes after the port
  $ ... | grep -c codec
  13                                    # of those, codec-named
  $ git log --oneline --since=2026-10-18 -- Codec/ | wc -l
  108                                   # commits touching Codec/ since the port
  ```

  No reading yields 26: not archived-change count (22), not `codec`-named change count
  (13), not raw code commits (108).

- **Verdict:** does not reproduce → FALSE as a measured-sounding number.
- **Exact correction:** state the reproducible fact, e.g. "followed by **22 archived
  changes** (13 of them `codec`-named) and **108 commits touching `Codec/`**" — or delete
  the figure and keep the qualitative "the port was followed by a lot of `codec` churn".
  The surrounding sentence ("Measured reason for care:") claims measurement, so it must be
  re-derived or withdrawn.

### NB-S5 — `lean-codec/AGENTS.md:604-605` describes `basen` as "green today: 25 jobs … `490 = 444 + 46`" — it is 31 jobs, `764 = 704 + 60`

- **Location:** `lean-codec/AGENTS.md:604-606`.
- **Stated figure:** "`../lean-basen` builds green today … `Build completed successfully
(25 jobs)`, six gate lines … (`490 = 444 + 46`)."
- **What the environment says:**

  ```
  $ cd lean-basen && nix develop --command lake build 2>&1 | tail -1
  Build completed successfully (31 jobs).
  $ ... | grep 'header numbers verified'
  info: Axioms.lean:4067:0: basen axiom gate: header numbers verified (764 = 704 + 60); prose paragraph says 707 pins = 704 BaseN + 3 Codec
  ```

- **Verdict:** FALSE. This is a `> blockquote` history/baseline paragraph, but it reads as
  a current-state claim ("builds green **today**") and the numbers are two changes stale
  (the gate also prints **eight** lines now, not six — the same file at `:1638` says so).
- **Exact correction:** either mark the blockquote as a dated snapshot with its commit
  (`basen-radix`-era, `490 = 444 + 46`, six lines) or update to `31 jobs`,
  `764 = 704 + 60`, **eight** lines. Given this file's own rule ("Quote the gate, never a
  number written in a file"), the cleanest fix is to delete the numbers and say "read the
  gate".

---

## NITPICK

### NB-N1 — `lean-codec/AGENTS.md:613` "~70 commits … in the blast radius" is now 153

- **Location:** `lean-codec/AGENTS.md:613`.
- **Stated:** "Do not bump the pin 'just in case': that moves ~70 commits of unrelated
  `codec` work into the blast radius."
- **Evidence:**

  ```
  $ cd lean-codec && git rev-list --count 14b54faeb4c7c6fdab669a055d1dc07ba3af9536..HEAD
  153
  ```

  `14b54fa` is an ancestor of HEAD (verified: `git merge-base --is-ancestor … → YES`), so
  bumping today moves **153** commits, not ~70.

- **Verdict:** FALSE as stated; the direction of the advice is unaffected.
- **Fix:** `~70` → `153` (and note it grows); or drop the number — the argument stands
  without it.

### NB-N2 — `lean-basen/CHANGELOG.md:556` writes a `codec` SHA, while `lean-codec/AGENTS.md:1034` says "read `basen`'s `flake.lock`, never a SHA here"

- **Location:** `lean-basen/CHANGELOG.md:554-556`; rule at `lean-codec/AGENTS.md:1034`.
- **Observation:** the CHANGELOG records `codec → 3277d48` for the 4.35.0 bump; that SHA
  resolves in `lean-codec` (`git cat-file -t 3277d48 → commit`) but is **not** the current
  lock (`14b54fa`). The AGENTS.md rule says the pin lives in `flake.lock` and not in prose.
- **Verdict:** a dated historical entry, so not wrong — but it is a second prose copy of a
  pin that the rule says must not be copied. NITPICK because a CHANGELOG entry is a record
  of what a release did, and at that release the pin _was_ `3277d48`.
- **Fix:** leave the number but add "(the pin at that release; the current pin is in
  `flake.lock`)" — or leave as-is and accept the tension, since the CHANGELOG is history.
  `1d06008` also resolves as the nixpkgs rev in basen's `flake.lock` (verified), so the
  toolchain half of that sentence is sound.

### NB-N3 — `lean-codec/openspec/reviews/` is untracked

- **Location:** `git status --short` → `?? openspec/reviews/` in `lean-codec`.
- **Observation:** three prior review artifacts (`api-consumer-fit.md`, `performance.md`,
  `artifacts/`) sit in an **untracked** directory. `lean-codec/AGENTS.md`'s "Reviewer ids
  resolve in-repo" and the global `/tmp`-lesson both require a review worth keeping to be
  committed (a citation to an untracked file is a citation to a file that may not exist).
- **Verdict:** hygiene gap, not a correctness defect. (This report is in the same
  directory and will also be untracked until someone commits it.)
- **Fix:** `git add openspec/reviews/*.md` (individual files, per the git rule) with a
  commit message naming what each review covers, or move them under
  `openspec/changes/archive/<date>-…/reviews/`. Do not leave them only on disk.

### NB-N4 — `lean-codec/Axioms.lean:43` cell mixes two concepts ("771 counted, **427** in the universe") where the universe total is the stale one

- **Location:** `lean-codec/Axioms.lean:43`.
- **Observation:** this is a sub-case of NB-M1/M2 but worth an id because the cell
  `**771** counted, **427** in the universe` contains _both_ a stale census number (771→793,
  NB-M2) _and_ a stale partition total (427→447, NB-M1) in one cell — so fixing one without
  the other leaves a cell that is half-wrong.
- **Verdict:** same defect, flagged so the M1/M2 fix is applied to this cell together.
- **Fix:** `**793** counted, **447** in the universe`.

---

## Axis-by-axis notes (what was checked and held)

**A — performance figures (non-timing).** Every `ns/step` cell in the two committed tables
reproduces from its own row: `10674/4096 = 2.606 → 2.61`, `9987/4096 = 2.438 → 2.44`
(span 4096); `14113/512 = 27.564 → 27.56`, `13638/512 = 26.637 → 26.64` (span 512,
caption says `n/8`); k=2 `25372/512 = 49.55`, `26130/512 = 51.04`. The subtractive
derivations hold: `49.55 − 27.56 = 21.99`, `51.04 − 26.64 = 24.40` (same lane, same run);
`21.99 − 18 = 3.99`, `24.40 − 18 = 6.40`. The `10.22–11.31×` headline reproduces from the
**unrounded** medians. The one figure that does not cohere is NB-M3. Captions' span claims
(`4096` for `idealCursor`, `512` for the decode lanes) match each row's stated span.

**B — counts.** Codec gate block in README matches a fresh build 14/14 lines, 0 diffs.
Basen gate: `764 = 704 + 60`, `187 = 169 + 18`, `native_decide 12`, `45` footprint claim
sites — all reproduced. `91/404 = 22.52%` reproduces. Def-allowlist decomposition
`9 + 2 + 5 + 2 = 18` sums. Theorem-allowlist decomposition does **not** (NB-S1).

**C — build claims.** `-DwarningAsError=true` is on **every** root that compiles gated
modules: codec `lean_lib codec` (`lakefile:20`), `lean_lib Axioms` (`:48`), `lean_exe bench`
(`:82`); basen `lean_lib basen` (`:39`), `lean_lib Axioms` (`:47`), `lean_exe bench` (`:77`);
template `lean_lib demo` (`:27`), `lean_exe cli` (`:48`). `packages.bench` vs `checks.bench`
is as documented in both repos: codec `checks.bench` builds **and runs**, fails on non-zero,
`grep -q`-pins ten lines incl. `^done$`; basen `packages.bench` builds+smoke and
`checks.bench` runs + pins six lines incl. `^done$`. The "only git-tracked files" caveat
(AGENTS.md) is correctly qualified — `src = ./.` snapshots tracked-or-more; the doc already
says a bare `nix-build` takes the directory while the flake takes the tree.

**D — pin & version hygiene.** `basen/flake.lock` `codec` rev `14b54fa` is an ancestor of
codec HEAD, **153 commits behind**; the reason it is not bumped is recorded at
`codec/AGENTS.md:607-614`, but its commit count is stale (NB-N1). `lean-toolchain` is
`v4.35.0` in all three and **nothing reads it** (`grep -rn lean-toolchain` over the three
flake/lake/default files → no hits), so the "inert" claim holds. CHANGELOG SHAs: codec
CHANGELOG has none; basen's four resolve (`3dfc249`, `9d5074e`, `c18b6a3` are commits,
`1d06008` is the nixpkgs rev, `3277d48` is a codec commit); template has none. Every SHA
in `codec/AGENTS.md` that "misses" in codec resolves in basen (all 14 verified) — they are
`../lean-basen` commits cited cross-repo, which is correct.

**E — hygiene.** `.gitignore` in both repos correctly ignores `.lake/`, `lake-manifest.json`,
`result*`, `scratch/*` (codec keeps `scratch/.gitkeep`; basen ignores `scratch/` wholesale).
`lake-manifest.json` is **untracked** in both, as documented. `result`/`result-1..4` are
nix store symlinks, correctly ignored. No stray or empty tracked file found. The one gap is
the untracked `openspec/reviews/` (NB-N3).

**F — `lean-codec/AGENTS.md` "Current state".**

- "`changes: []`" — `openspec list` context: no open change (archive present). ✔
- "`openspec validate --all` **11 passed, 0 failed**" — `nix develop --command openspec
validate --all` → `Totals: 11 passed, 0 failed (11 items)`. ✔ (The sync commit's own
  message said "12 passed" because it counted the then-open change; 11 is right post-archive.)
- "`spec/basen` is 19 requirements / 75 scenarios" — parsed: **19 / 75**. ✔
- "the merge was **120 insertions, 0 deletions**" — `git show 36488a1 --numstat` → `120 0`. ✔
- Archive-hazard check: scenario counts per requirement sum to 75 and the three MODIFIED
  requirements show 6/3/5 scenarios, the ADDED one 3 — none dropped. ✔
- The quoted 8-line gate block (`:1648-1654`) matches a fresh build exactly; `Axioms.lean`
  is unchanged between the cited `d1fd3dd` and basen HEAD `db8bf7a`, so the quotation is
  current. ✔
- "`../lean-*` is `lean-codec`, `lean-basen`, `lean-nix-flake-template` and nothing else" —
  `ls -d /Users/user/_/lean-*` → exactly those three. ✔
- "**26 more `codec` changes**" — ✘ (NB-S4).
- `:604-606` "25 jobs / `490 = 444 + 46`" — ✘ (NB-S5).

**G — `lean-basen/Axioms.lean` header + prose, every number.**
_Asserted by `headerNumbers` (constants compared to environment):_ pin total `707`
(`carries **707`), universe `764` (`universe is **`), partition `764 = 704 + 60`
(`expectedPub/Gated/Allow`), distribution `568 + 87 + 49 = 704` (`statedDist*`), block count
`711` (`statedPrintBlockCount`, compared to a column-0 `#print axioms` count), `gatedNames`
`704` (`statedGatedNamesCount`), defs `187 / 169 / 18` (constants in the def arm).
**Only remembered in prose (no reader):** the theorem-allowlist `46 + 14` decomposition
(:1624-1629, **wrong** — NB-S1), the `698 against 691` sentence (:1678, **wrong** —
NB-S2), the def prose `187 = 169 + 18` (:1649, right but unbound — NB-S3), the "22
theorems added by §4" and "before §4 three of the four non-canonical tail shapes had
neither" (historical, not re-derivable without the §4 diff), and "Seven of the 30 new
`gatedNames` entries report no axioms" (:51). So basen's header is **half bound**: the
top-of-file counts and distribution are asserted; the allowlist decomposition, the print-
block pair, and the def sentence are not — and the two that are wrong are both in the
unbound set. That is the answer to "is the paragraph still remembered": **the numbers that
have drifted are exactly the ones nothing reads.**

**H — `openspec/specs/basen/spec.md` counts.** Every count in the spec was checked against
the tree: "One package covers **all seven bases**" ↔ `radixInstances = [2,4,8,10,16,32,64]`
length 7 (`RadixTie.lean:1136,1152`); "the **five** fixed-width bases … one asserted list
(length **5**)" ↔ `runInstances_length : … = 5` (`RunInstances.lean:106`); "the padded pair
in a second (length **2**)" ↔ `runThenTailInstances_length : … = 2` (`:170`); the cross-list
law `allInstances_cover` states disjointness ∧ `runNames ++ runThenTailNames = [the seven]`
(`:220-223`). "19 requirements" is the AGENTS.md/commit claim, verified as **19**. All spec
counts hold; the two-list split and the cross-list assertion the spec describes are actually
in `RunInstances.lean`.

---

## Refuted / could not confirm

1. **REFUTED (my own first read) — "`lean-basen/Axioms.lean`'s `headerNumbers` reads the
   wrong `/-!` segment."** The in-code comment says "the LAST `/-!` in the file's first 200
   lines", but the code does `(String.splitOn proseSrc "/-!").drop 1 |>.head?` — the
   **first** segment after the copyright block. I checked both against the actual
   paragraph and the first-segment read is the correct module docstring (29 `/-!` segments
   total; segment 1 is the header the numbers live in). The comment's prose is imprecise
   but the _behaviour_ is right, and the `carries **`/`universe is **` markers resolve in
   it. Not a defect; recorded so it is not re-raised.

2. **COULD NOT CONFIRM — the codec `ConstantInfo` table's `opaque 0 / axiom 0` "globally
   1355 `opaque` and 12 `axiom`" line.** Not re-derived: it deliberately reports the
   _global_ environment (all of Lean/stdlib), and re-deriving it needs a full toolchain env
   walk whose cost exceeds the value (the claim is that _none_ are authored in
   `Codec`/`Iso`, which the `opaque 0 / axiom 0` namespace count _does_ confirm). The
   namespace-zero half is confirmed by the build line; the global counts are unverified.

3. **COULD NOT CONFIRM — whether the 2026-11-09 performance vintages correspond to the
   code as it stands now.** The arithmetic of every committed cell reproduces (axis A), but
   whether `Bench.lean`'s measured functions have changed since that run cannot be settled
   without running the bench — and host load ~51 makes any run I produce meaningless, so I
   did not. **What would settle it:** an idle-host `bench 4096 4096` whose burst medians
   land on `10674/9987` and `14113/13638`; if they do not, the tables are stale (a
   performance-owner question, flagged not asserted). I did **not** guess a figure.

_End of review `NB-`._
