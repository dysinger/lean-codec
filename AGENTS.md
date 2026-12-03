# AGENTS.md

Guidance for AI coding agents working in this repository.

> ## START HERE: six remediation changes open — **`codec-consumer-surface` §2–§5 are DONE; start §6.1**
>
> **Run `openspec list --json` first; it is the authority. This block is the pointer.**
>
> ### State at 2026-12-03 (end of session — `codec-consumer-surface` §2–§5 LANDED, unarchived)
>
> |                         |                                                                                                                  |
> | ----------------------- | ---------------------------------------------------------------------------------------------------------------- |
> | **open changes**        | **six** — `openspec list --json` is authoritative                                                                |
> | **landed this session** | `codec-consumer-surface` **§2 (2.3–2.6), §3 (3.1–3.4), §4 (4.1–4.6), §5 (5.1–5.4)** — 25/34 tasks total          |
> | **validate**            | `openspec validate --all` **17 passed, 0 failed**                                                                |
> | **next action**         | **`/opsx-apply codec-consumer-surface`**, starting at **task 6.1**                                               |
> | **the gate**            | `codec` **`451 = 382 + 69`**, defs **`144 = 119 + 25`**; `basen` **`768 = 714 + 54`**, defs **`190 = 172 + 18`** |
> | **the plan**            | `openspec/reviews/BATCH.md`; **and `codec-manyupto-consumesbyte/tasks.md` §4 for archive order**                 |
> | **two repos**           | `codec` edits here, `basen` edits in `../lean-basen` — separate git repos, separate commits                      |
>
> ### §6 is the next session, and it is a cross-repo MOVE — read this first
>
> **§6.1 moves `upperByte`/`upperBytes` from `basen` into `codec`.** That is a reversal of
> an archived decision, and the archive _asked for the reversal_: `basen-uppercase-prepass`
> D1 said _"Revisit when a second one appears"_. `UX-9` is that second instance (the
> pre-pass's read side does not compose with its write side; the fix needs a byte map at a
> **field** of a mixed grammar, not at a buffer). `design.md` D7 carries the full argument
> and a measured pre-flight; task 6.1 carries the same in brief. **Annotate the archived D1
> and its `tasks.md` §6.5 with a pointer in the §6.1 commit**, or the two read as
> contradictory.
>
> Measured pre-flight, so the next session does not rediscover it: the defs are at
> `../lean-basen/BaseN/Common.lean:801-805`, the laws 809-845, `upperNormalizer` at the
> file's end, and the whole block sits under a `/-!` section whose prose states the
> `basen`-keeps-it rationale — **the prose moves with the code**. `BaseN/Common.lean`
> already imports `Codec`, so the `basen` re-export is an alias — but `basen`'s
> definition-coverage arm refuses a public `def` no law mentions (§5.2 hit exactly this and
> needed three `rfl` laws), so budget for that.
>
> ### Four plan statements this session MEASURED to be FALSE — none is a tactic problem
>
> This is the thing to internalise before §6/§7: **the plan's hypotheses, not the plan's
> tactics, were the defects, four times.** Each was found by _attempting_ what the task
> asked, and each is now corrected in its own document.
>
> 1. **§2.3's `Unambiguous d`** — wrong **direction of strength**. `huniq ⟹ Unambiguous`
>    is provable (so `Unambiguous` is the _weaker_ hypothesis and a law taking only it is
>    the _stronger_ claim) and that stronger claim is **false**: a codec can relate one
>    **value** to a string and still admit two full-consumption **lists** to it. Landed
>    `decodeWholeOne_encodeWhole_of_huniq` (+ `Bytes` twin) plus
>    `decodeRepeat_singleton_mem`. Proofs in `scratch/s23-*.lean`.
> 2. **§2.5's "the `UX-7` counterexample fails `Rel_of_encodeWhole`"** — **impossible**:
>    that theorem is `encode_rel` read through `encodeWhole_eq`, unconditional for every
>    codec. It fails the **committing view**, not the membership law. The spec scenario
>    said the encoded value "is not among the results" — refuted, corrected.
>    `scratch/s25-probe.lean`.
> 3. **§4.3's "`"010"` rejects on canonicality"** — false: `readNumeralNat 10 3 255
"010" = some 10`. The task contradicted its own D3 ("no canonicality rule"); the code
>    follows D3.
> 4. **Three guessed `#print axioms` footprints** (`[propext, Quot.sound]` written from the
>    goal's _shape_; measured `[propext]` / other). The stated-footprint arm named each
>    one. **Never write a footprint from inspection** — the arm exists because this is the
>    most tempting of the false-sentence classes.
>
> **The generalisation, which is now three sessions old:** when a plan hands you a
> hypothesis or a law, check _the direction of strength_ and _whether it is the law the
> spec states_ before reaching for tactics. Both times the answer was "the plan is wrong",
> and both times the proof attempt is what said so.
>
> ### What landed this session, so it is not re-derived
>
> - **§2.3** `decodeWholeOne_encodeWhole_of_huniq`, `decodeWholeOneBytes_encodeWholeBytes_of_huniq`,
>   `decodeRepeat_singleton_mem` (`([x], Suffix.empty n) ∈ decodeRepeat d h n s ↔ Rel d x s`),
>   and a `private` `relRepeat_at_empty_suffix`. Trap: the transport `s = r.prepend s₀`
>   sits **under a dependent `relRepeat` index**, so `rw` does not fire on the goal —
>   needs a `subst`-friendly hypothesis (the §2.1 trap, second occurrence).
> - **§2.4** `decodeWholeOneBytes_spec` (`decodeWholeOneBytes d h s = some x ↔ decodeFull d h
n s = some [x]`). Two rewrites: the `Array` goal is `decodeWholeBytes`'s own body, so
>   `decodeWholeBytes_spec` reads it at `n`/`s`.
> - **§3.1** `Iso.ofPartial` + `ofPartial_apply`/`_unapply`/`_roundtrip`. It does **not**
>   remove a hypothesis (`Iso.law` _is_ the biconditional); it removes the
>   `constructor`/`intro`/`Option.some.inj` boilerplate and lets both directions be
>   `Option`-valued. Leaf verified in `scratch/s31-leaf.lean`.
> - **§4** `BaseN.RadixCodec.readNumeralDigits` / `readNumeralNat` (+ `…_spec` some-form
>   contracts). Home = `RadixCodec.lean` beside `readNumeral` (decision recorded in the
>   section header and README). Neither needs an alphabet predicate — **`toNat` already
>   rejects off-alphabet bytes**.
> - **§5.1** `isDigitsOnly_ofNat`, `eq_ofNat_of_toNat` — the two theorems that close a
>   numeral leaf's `Iso.law`. `scratch/s51-leaf.lean` is a worked hex-digit leaf.
> - **§5.2/5.3** renames `isCanonical → isReduced`, `isDigitsOnly → isNumeralSpelling`,
>   `numeralText → readNumeral`, each with a `def` alias **and** a `rfl` law naming it
>   (the definition-coverage arm refuses an alias no law mentions — §5.2 hit this).
>   Removal condition is a _checkable condition_, not a date.
> - **§4.4** `readNumeral` is now `readNumeralDigits b ds.length ds` behind `isReduced`.
> - **Noemal text**: `basen`'s pins are **by hand** (no generator); every `basen` change
>   moves `expectedPub`/`expectedGated`/`expectedDefs`/`expectedMentioned`/`statedDist*`/
>   `statedPrintBlockCount`/`statedGatedNamesCount` and several prose figures — the gate
>   prints each one it wants, one build at a time.
>
> ### `P1` — the gate hole, and why its fix is DEAD CODE
>
> `CodecAxioms.isBareProj` classified a `List.brecOn`-rooted structural recursion as a bare
> projection. `isValueRecursion` now excludes `brecOn`/`recOn`/`rec`/`casesOn`/`fix`/`below`
> at the **root** of a body. **Measured: 260 bodies match the names, 14 bare projections
> exist, 0 are hidden.** But because §1 wrote `choiceConsumesByte` as `by induction`, the
> exclusion currently reclassifies **0 theorems** — it is **dead code**, documented as such
> (same shape as `Codec.Nat.eq_irrel`'s classifier exemption). Its only observed trigger
> was the spelling §1 no longer uses.
>
> ### `UX-5b` — a premise in the batch was FALSE, and it is now corrected
>
> `codec-consumer-surface` §1 asserted in its spec delta, design D1 **and** task 1.2 that
> `ConsumesByte (manyUpTo n p)` is false at `n = 0` and true for `1 ≤ n`. **It is false at
> every `n`:** `List.range (n + 1)` starts at **`0`**, so `count 0 p` — which decodes the
> empty list **in place** — is a member of the `choice` at every bound.
> `not_manyUpTo_consumesByte` states it, and the consequence is larger than the bound:
> **`decodeWholeOne`/`decodeWhole` are unreachable for `manyUpTo` at every `n`**; a
> whole-input bounded repetition wants `count n p` or a run value.
>
> **Two claims made _during_ an earlier session that were WRONG** — recorded so they are
> not re-derived from a stale summary:
>
> 1. **"`omega` is broken for `<` on `Nat`." False.** `omega` is sound and works. The
>    confusion came from authoring **false** goals and reading the refusal as a toolchain
>    defect. **A tactic refusing a false goal is a tactic working.**
> 2. **A theorem reported as "proved and compiling" was never in the tree** — lost in an
>    edit, described from scratch state. **Verify a theorem exists with `grep` or the
>    build, never from your memory of a scratch file.**
>
> ### The landing order now
>
> | #   | change                        |        tasks | proofs? | gate constants    |
> | --- | ----------------------------- | -----------: | ------- | ----------------- |
> | 1   | `codec-consumer-surface`      | 34 (25 done) | **yes** | move              |
> | 2   | `codec-manyupto-consumesbyte` |           17 | **yes** | move              |
> | 3   | `gate-universe-closure`       |           21 | **yes** | move              |
> | 4   | `paper-attribution-closure`   |           15 | no      | **must not move** |
> | 5   | `performance-honesty`         |           22 | no      | must not move     |
> | 6   | `codec-diagnostics-and-split` |           26 | **yes** | move              |
>
> **The next session's first task, exactly: `codec-consumer-surface` task 6.1** — the
> cross-repo move. **Read `tasks.md` first**: §2–§5's rows are ticked with the reasoning
> each cost, and four of the batch's own documents were corrected across the last two
> sessions, so a stale copy of any of them will mislead.
>
> **`codec-manyupto-consumesbyte` archives with `codec-consumer-surface`, and its
> `tasks.md` §4 has the order** — both deltas ADD the same requirement, so archiving one
> before the other is a validation failure in one direction and a dropped scenario in the
> other. Do not archive either alone.
>
> **Two of the five are prose-and-arms only and MUST NOT move a gate constant.** If a task
> in #4 or #5 moves `expectedPub`/`expectedDefs`, the task is mis-scoped — those changes add
> no theorem, and the header states it.
>
> **Every change here that adds a proof DOES move the constants.** Every new public
> declaration needs its `#guard_msgs` footprint block **and** its
> `gatedNames`/`definitionSurfaceAllowlist` entry **in the same commit**, and the header
> table, the `ConstantInfo` census, `expectedFootprintCounts` and
> `expectedVocabularyCounts` all move with it. `lake build` names each one that is stale —
> that is the arm working, not a regression.
>
> ### What the audit found, in one paragraph
>
> Five reviewers audited both repos on 2026-11-27. **No soundness defect**: no
> `Classical.choice` leak, no `sorry`, no `native_decide`, and every one of ~65 footprint
> claims matched except `Iso.ofTotal` (`[propext]`, not `[propext, Quot.sound]`). **Every
> substantive finding was one class — a number or a sentence that nothing reads** — plus six
> missing definitions that would have cost `lean-ip` ~190 lines of glue. The reports are in
> `openspec/reviews/`; do not re-audit before reading them.
>
> ### What `docs-truth-closure` landed, so it is not re-derived
>
> - **`codec`'s `headerNumbers` reads its own prose** (`headerDocstring`/`figAfter`/
>   `figBefore`), and a **missing** figure is a build failure, never a skip. The first
>   `figBefore` had a vocabulary bug the mutation test caught: on a deleted figure it
>   reached across a table to a neighbouring row's `**0**`. Requiring the marker to follow
>   the `**N**` **exactly** is what makes "deleted" mean "not found".
> - **`codec`'s `ConstantInfo` census asserts** the `thmInfo`/`defnInfo` counts and the
>   `induct/ctor/rec/quot` split; `machinery` is four counters so a correct sum cannot hide
>   a wrong bucket. **Do not quote its numbers from here** — they moved with every change
>   since (`thmInfo` is `804` at 2026-12-03 and will move again in §6); the gate prints
>   them, and the header arm fails on a stale figure.
> - **`basen`'s gate grew the half it lacked**: the allowlist decomposition is asserted
>   part-by-part (`49 + 11 = 60` + per-suffix sub-counts), the 7 block extras by cause
>   (3 + 4), and the def table is **read** rather than transcribed.
> - **`"go"` is LIVE in `basen`'s `derivedDefPatterns`** — the audit arm named
>   `B32.brecOn.go` and `B64.brecOn.go` as compiler workers in the def universe, so the def
>   table moved `187 = 169 + 18` → **`185 = 167 + 18`**. This is a **definition** count;
>   the theorem count `764` is unchanged. A def-table move is legitimate here; a
>   `expectedDefs` move is not a theorem move.
> - **`codec-audit-round-seven` never existed.** Its commits landed straight on `master`
>   (`086cd9f`, `ed111d3`). `openspec/reviews/round-seven-ids.md` is now the record, and
>   `checks.reviews` resolves **source** citations in both directions (rows marked `†`/`‡`
>   are cited from `basen` or a commit message).
> - **`basen`'s README documents the numeral layer** (`toNat`/`ofNat`/`readNumeral`/
>   `readNumeralDigits`/`readNumeralNat`/`numeralIso`, the lax/strict/wire fork, and the
>   three renames with their aliases) and varint. The old names `numeralText`/
>   `isCanonical`/`isDigitsOnly` live on **only as aliases** (§5.2).
>
> ### Things this batch settled, so they are not re-litigated
>
> - **`UX-9` is decided by measurement** (`openspec/reviews/UX-9-DECISION.md`). The
>   reviewer's proposed `Codec.mapInput` **is provable** and is **not** the fix: it widens
>   the accepted **value** set and normalises every `seq` branch. The answer is `Normal` at
>   the **field**, closing in `codec-consumer-surface` §6.
> - **D2/D3 of `basen-consumer-surface` stay settled** — `RunThenTail` for the padded pair
>   (codomain reason), and `isCanonical` meaning a _fixed point_, so `isCanonical 10 "007"`
>   is `false`. Both are in the archived ledger and in `README.md` `[S7]`. **The predicate
>   is now named `isReduced`** (§5.2); `isCanonical` is an alias, and the semantics did
>   not change.
> - **`Perm` on a `List` leaks `Classical.choice` under `decide`** — generic row in the
>   `lean` skill §2b.
>
> ### Standing rules that this batch made load-bearing
>
> - **Every number you write comes from a command you ran**, and derive byte vectors with
>   `String.toList` (`[32,53,55]` is `" 57"`, not `" 7"`). The defect class here is a true
>   theorem beside a false sentence; the audit found twelve of them behind a green gate.
> - **A check that has not been mutated is not a check**, and a check that cannot find its
>   input must **fail**, not skip.
> - **Never restamp a performance table from a loaded host.** The audit ran at load ~51 and
>   quoted no absolute cell; `performance-honesty` decides what to do about it.
>
> ### After this batch
>
> The downstream libraries are **`lean-ip`** (RFC 3986/4291) and **`lean-text`** (UTF-8),
> then a varint layer. `codec-consumer-surface` is the change that closes the interface gap
> they would otherwise hit; **do not start a consumer before it lands**, and the choice of
> which one is an owner decision this file does not make.
>
> ---
>
> ## History: `codec-decodeone-completeness` (archived 2026-11-24)
>
> **`codec-decodeone-completeness` landed and ARCHIVED 2026-11-24** as
> `openspec/changes/archive/2026-11-24-codec-decodeone-completeness/` (18/18). It closed
> the last open _proof_ obligation in this repo, and it did so by discovering the
> predicate the plan proposed was the wrong one.
>
> **What it landed:** `Codec.TotalFirst` — "at most one `decodeArray` result per cursor
> **and** `decodeOne` returns it" — proved to distribute over all seven constructors
> (`totalFirst_byte/_empty/_pure/_satisfy/_alt/_seq/_iso`), plus
> `exists_decodeOne_of_totalFirst` (completeness given the gate) and
> `FirstResult.of_totalFirst`. The spec gained one requirement (4 scenarios), `+1 / ~0 /
-0`, synced before archiving.
>
> **Gate: `codec` `447 = 365 + 82` at 15 jobs; defs `143 = 118 + 25`.**
>
> ### What `codec-decodeone-completeness` decided — history now, not a live instruction
>
> **D1 — the first predicate was wrong, and the stuck proof is what said so.** The plan
> proposed `FirstResult d := decodeOne d a i = (decodeArray d a i).head?`. It does **not**
> distribute over `seq`: `alt (pure 0) byte` and `satisfy evalIsOne` each satisfy it, and
> their `seq` does not (that composite _is_ the landed counterexample). The reason is
> reusable — `head?`-agreement never mentions `d₁`'s _other_ results, and those decide
> whether the `seq` commitment is safe. **When a distribution proof gets stuck, read the
> stuck goal before blaming the tactics: it may be telling you the predicate is too weak.**
>
> **D2 — `decodeOne`'s completeness is still FALSE unconditionally, and that stays
> recorded.** `decodeOne_not_complete_of_functional_aligned` is the refutation, and
> `not_firstResult_counterexample` pins `FirstResult` as insufficient via it. Do not read
> `TotalFirst` as "completeness is solved": it is a _hypothesis a caller supplies_.
>
> **D3 — the whole-description pair does not gate completeness.** `Functional ∧
RelAligned` closes _uniqueness_ (`decodeArray_unique`) and provably does not close
> completeness, because `decodeOne` commits inside sub-descriptions. Do not re-derive
> this; the counterexample is two `decide` lemmas.
>
> **Reasoning and the two corrections the plan needed** (the split predicate, and
> `totalFirst_alt`'s disjointness hypothesis) are in the archived `tasks.md` §Landed and
> the module header — not restated here.
>
> ---
>
> **`basen-varint-performance` landed and ARCHIVED 2026-11-20** as
> `openspec/changes/archive/2026-11-20-basen-varint-performance/` (22/22). It is the
> successor to `basen-varint-radix` (archived 2026-11-19) and its whole input was that
> change's archived §11.4–11.6, all three of which are now closed. `openspec validate --all`
> is **11/11**. The next work is an owner decision: this file names none, and guessing one
> is how a stale banner starts.
>
> **What it landed:** the single-pass varint decoder `varintValueAt` (faster than
> `varintValue` in 6 of 6 runs and faster than the C reference in 6 of 6), proved equal to
> the run decomposition (`varintValueAt_eq`, `[propext, Quot.sound]`-only), a `Bytes n`
> entry, `BaseN/CRefVarint.c` (the second bench-only reference parser, with `AGENTS.md`'s
> rule amended to "one per package"), and `basen`'s first bench lane + `flake.nix`'s
> `checks.bench` (which builds **and runs** it). D2's `EC_Overflow` reading is **withdrawn**
> and recorded at `README.md` `[W7]`. The `basen` spec gained three scenarios on the
> single pass (synced before archiving).
>
> **Gate: `basen` `741 = 686 + 55` at 30 jobs; defs `167 = 151 + 16`; bench 56 jobs.**
> `codec`: `lake build` green at 15 jobs. (Quote the gate; the numbers above were true at
> the landing commit.)
>
> ### What `basen-varint-performance` decided — history now, not a live instruction
>
> **D1 — a second C reference is a rule amendment, landed with the file.** `AGENTS.md`'s
> "Do not add a second such file" is scoped to `Codec/`; this change adds
> `BaseN/CRefVarint.c` in **`basen`**, and treats the generalised reading as amended anyway
> (one bench-only reference parser **per package**, invariants unchanged: bench-only, no
> `@[extern]` in the library, not in the axiom gate, not reachable from any `BaseN` module).
> Tasks 2.1 and 2.2 are **one commit** and neither may land alone.
>
> **D2 — the width contradiction is resolved, and it is a withdrawal.** The archived §11.6
> said a future C path "should adopt `fstar`'s `EC_Overflow`-at-`2^32`" and, next sentence,
> that the choice "belongs to the change that builds the C path". This change is that
> change, and it **withdraws** the `EC_Overflow` reading: the pure layer keeps stating its
> bound (`varintValue_lt`) and claims no rejection, and the C reference does not reject
> either, so the yardstick and the spec are the same function on the measured domain. The
> three-test derivation is in `design.md` D2. **Do not re-adopt it from the archived text.**
>
> **D3/D4 — the path is added beside the decomposition, not over it.** The laws are stated
> over `varintRun`; the single pass is `varintValueAt : List UInt8 → Option (Nat × Nat)`
> with **one** agreement theorem (`varintValueAt_eq`) rather than a second definition, and
> the `Bytes n` entry point is a **second entry**, not a module-wide conversion.
>
> **Ordering is the operative constraint: §2 (yardstick + lane) before §3 (the path).** A
> faster path that nothing benchmarks is the defect this repo has recorded four times. §3.4
> says explicitly that if the single pass is within the lane's noise, **the simpler function
> stays** and the change says so rather than shipping a path to look finished.
>
> ### `basen-varint-radix` is archived history — do not reopen it
>
> 52 tasks, 4 unticked **by design**. 12.5 is **policy** ("do not pursue behavioural
> convergence"; a departure is justified by _performant C_, _clean proofs_, or
> _host-language perfection_, never by "does the sibling do it" — `tasks.md` §12.4). 11.4–11.6
> were the deferred performance items and they are **now tracked by
> `basen-varint-performance`**, which is why they needed no live checkbox in an archive. Read
> the archived ledger as history only.
>
> ### What `basen-varint-radix` established
>
> **The split (§2–§3).** `IsRadix` carried two meanings — "`digitVal` knows this alphabet" and
> "this radix is positional" — and the four exhaustive matches plus six `isRadix_le64` uses
> are all proofs of the **second**, which is false at 128. `ServesDigits` (`ofRadix` + `b128`)
> carries the first alone, `IsRadix` is untouched at 7 constructors, and `not_isRadix_128` is
> the refutation that keeps them from being interchangeable. There is deliberately **no
> coercion**.
>
> **Varint (§4).** A maximal high-bit-set run plus a terminator, folded
> least-significant-group first. **Not `toNat 128`**: on `[0x80,0x80,0x01]` the shift-fold
> gives `16384` and `toNat 128` gives `1`, and `varintValue_ne_toNat_128` pins it. The two
> folds agree on every **palindromic** group list, so the obvious vectors prove an equality
> that does not hold.
>
> **The contract (§11).** `varintValue_lt` bounds a value by the run's member count
> (`< 128^(k+1)`); `varintRun_consumed` gives the remainder and the length equation;
> `varintRun_consumed_pos` makes a stream loop terminate. The layer imposes **no** width and
> says so — `fstar-codec` splits that question across two layers with two different answers,
> so there is no single behaviour to copy.
>
> **The `[Wn]` section (`lean-codec` `README.md`).** `[W1]`–`[W7]` record what this package
> does not guarantee. The heading `### Weaknesses` was a false claim and is gone: the seven
> are findings, trust boundaries, a scoping note and one judgement call (speed). Ids are
> unrenumbered; `checks.weaknesses` asserts the census. Details live in the README.
>
> ### The two reviews, and the defect class they both found
>
> `reviews/post-impl.md` (7 MUST / 7 SHOULD / 5 NITPICK / **18 REFUTED**) and
> `reviews/varint-contract.md`. **Every MUST in the first was a defect in the prose around
> sound theorems; none was a false theorem** — ten prose, four ledger/requirement. The
> sharpest: the change whose thesis is _state the fold's domain precisely_ **spliced a
> `List Nat` group list onto a `List UInt8` vector in four files**, and it survived five copies
> because `group c := c.toNat % 128` makes a byte and its group coincide in the first two
> positions of the vector chosen.
>
> **The reviewer refuted itself three times** (R15, R17, its own first draft of M2), which is
> why its MUSTs were re-measured before acceptance. A review is a check, and a check is only as
> good as what enters it.
>
> ### The alignment finding, recorded and deliberately NOT fixed here
>
> `[D2]` and `[D3]` carry **opposite meanings** in the two READMEs: `lean-codec` returns the
> paper's `List (α × Suffix n)`, `fstar-codec` returns one answer. **Both are right in their
> host language** — one of `fstar`'s three interpreters is C, and a list-per-parse has no
> lowering to a buffer and cursor.
>
> So this is **not a defect to minimise**. What _was_ a defect is that `lean-codec` had no
> weakness section at all (§12.1, now `[W1]`–`[W7]`). The id collision is a **readability**
> issue for a porter citing an id cross-repo, worth 12.4's one line and **not** a
> restructuring of a working departures table.

> ### The four findings that matter most
>
> **1. A false sentence sat beside a check that could not read it — twice.** §8.1's spec
> claim and §8.5's header paragraph are the same defect: a number or claim a check never
> looks at. 8.5's fix is the durable one — `headerNumbers` now splits the source at the
> docstring delimiters and pulls `carries **N` and `universe is **N` **out of the prose**,
> comparing each with the environment. Mutation-tested three ways, including **rewording
> the sentence**, which is the arm that catches a binding that silently matches nothing.
>
> **2. Seven theorems were added to satisfy a gate statistic and were not laws.** `:= rfl`
> on a structure projection cannot fail for any edit to the function it names. The commit
> message that added them says they exist because the def arm refused the allowlist drop.
> **The correct fix was to revert the drop** — done, with `expectedDefAllow` back to 18.
>
> **3. Three of §8's own findings were wrong, and measurement is what caught them.** The
> `CHANGELOG`'s `229/64` pair did not reproduce from any commit (the reproducible base is
> `c18b6a3~1` → HEAD: `182 = 127 + 33 + 22`); §8.13's Base16 claim is mis-stated
> (`hexBlockApply "6f"` is `none` — the case-folding path is `decodeFoldHex`, a separate
> decoder); and §8.15's "`rfl`, so not a constraint" is refuted — `radixInstances_radices`
> is the **only** law that catches a same-length substitution or a duplicate in the radix
> enumeration. **A refuted finding is a result.**
>
> **4. This session committed the repo's own forbidden command, and the reason is worth
> keeping.** A `git checkout <file>` was used to undo a mutation probe and destroyed ~40
> minutes of uncommitted `RadixTie` work. It was recoverable only because 8.2 had already
> been committed. `AGENTS.md`'s rule is `git stash`/`git checkout`/`git reset` **never** —
> and mutation probes are exactly where the temptation appears, because the probe's whole
> design is "corrupt a file, measure, restore". **Recover the probe by `cp` from a saved
> copy, not by asking git for the committed version.**
>
> ### The lesson to carry, stated once
>
> **A gate statistic is not a law, and a sentence about a gate is not a check.** §8's
> fourteen findings are almost all one of those two, and both were produced by the same
> habit: treating a number that moved correctly as evidence that the claim _around_ it was
> true. The gate caught every count this change moved. It could not see the seven `rfl`s,
> the stale paragraph, the spliced triple, or the false docstrings — and the fix that
> actually closed that class was **reading the prose from the build**, not adding a
> fifteenth arm.
>
> ### What the reviewers REFUTED, so it is not re-litigated
>
> - **The `_8` ties are not vacuous.** Reversing `bitVal d0`/`bitVal d1` in `bitBlockApply`
>   gives `toNat 2 "10000000" = some 128` against a mutated `some 64`; perturbing the fold's
>   weights breaks it too.
> - **`n ≤ 255` is not a vacuous hypothesis:** `toNat 8 "777" = some 511`,
>   `octBlockApply "777" = none`.
> - **No `codec` change was made or needed**; no `Classical.choice`, no `sorryAx` in any
>   committed footprint block.
>
> ### The order §8 should be done in — and it is NOT the listed order
>
> **`tasks.md` §8 has the full table; read it before starting.** The items move the same
> counters in opposite directions, so the naive order produces a _wrong_ intermediate gate:
>
> 1. **8.1, 8.2, 8.6, 8.7** — text only, zero gate movement. One commit. (8.5 is **not** here —
>    see step 6.)
> 2. **8.8** — the `lean-basen` lakefile one-liner; re-run `lake build bench` afterwards.
> 3. **8.4** — revert the allowlist drop (−7 theorems, `expectedDefAllow` 11→18), re-derive.
> 4. **8.3** — the `_L` split; **after** 8.4, not before. This one is **spec-mandated, not
>    preferred**: the spec requires an implication pair and five of the seven bases already
>    state one, so 32/64's `∧` is a spec violation. Restating it is a _conformance_ fix, and
>    it is inside the paper's law shape (`apply`/`unapply` as functions), so no `[Dn]`/`[S]`
>    filing is involved.
> 5. **8.10** — the two iff theorems (+2).
> 6. **8.5 LAST** — rewrite the header paragraph to the numbers the gate then prints, and
>    **bind it** so the next drift fails the build. It is the only item that reads every
>    constant, so it cannot precede any change to one.
> 7. 8.11–8.15 — orphans and wording.
>
> **`git show 5044f95~1:Axioms.lean`** holds the pre-drop constants (715/663/539/83/41,
> mentioned 143, defAllow 18) — use it to _predict direction_, never to paste a number.
>
> **8.9 is CLOSED — resolved as `[S7]` in `README.md`, a strengthening, not a `[D9]`
> departure.** The paper _softens the law_ (§3.1) but its _device_ is an `Eq` parameter
> (`element :: Eq α ⇒ α → Iso () α`, §5.1); `codec`'s `Iso` has no `Eq` slot, so `Normal`
> reifies a canonical representative instead and the law comes out **stricter** than the
> paper's softened reading. Do not re-open it as a departure: the observable semantics is
> stricter, not different (`"7 "`/`"7x"`/off-alphabet stay **rejected**).
>
> ### §3's predecessors: what landed before it
>
> **2.2c + 4.1 LANDED 2026-11-15** — `../lean-basen` `9d547dd`, this repo `49238a3`.
> `BaseN.RadixCodec` is imported and its **117** laws are pinned by hand, and 4.3's
> constants moved with them because they had to. The gate now prints **`653 = 601 + 52`
> at 28 jobs** (it was `533 = 484 + 49` at 27). **Quote the gate, not this line.**
>
> **The paragraph that used to sit here was wrong twice, and both are worth carrying.**
> It predicted "~99 unpinned theorems plus one uncovered `def`". The arm named **117**
> theorems and **two** defs on the import — the `99` was a 2026-11-14 measurement that
> three sessions of new laws had invalidated, and `numeralIso` is a `def` the predictor
> never considered. Read the arm's output; never a count in a file.
>
> **What §3 needs before it starts:**
>
> 1. **§3.1's seven radix instances**, each carrying its `2 ≤ b` witness, enumerated from
>    **one source** so a missing radix is a build failure rather than a shorter list.
> 2. **§3.2's seven ties** by the canonicity-filtered implication pair of `design.md` D6 —
>    **two schemas**, `_8` (`Iso (List UInt8) UInt8`, consequent `some (UInt8.ofNat n)`) and
>    `_L` (`Iso (List UInt8) (List UInt8)`, consequent `some (bytesOfNat n)`). A single
>    `BlockVal` placeholder does not typecheck across the two codomains.
> 3. **§4.2 + 4.2b together, with 4.3's constants re-derived again.** Trimming
>    `definitionSurfaceAllowlist` moves `expectedDefs`/`expectedMentioned`/`expectedDefAllow`
>    and the def table; the seven new-tied isos _leave_ the allowlist while three
>    (`hexBlockIsoF`, `b32TailIso`, `b64TailIso`) **stay**, so read §4.2's explicit name list
>    rather than counting.
>
> **A new law still needs its `#guard_msgs` block and its `gatedNames` entry in the same
> commit** — that rule has not changed, and §3.2's pairs mean a base may contribute **two**
> theorems, so expect the deltas to be even.
>
> ### The one thing §2.2c taught that the plan did not have
>
> **A `#guard_msgs` block and a `gatedNames` entry are two registries with different
> jobs, and neither substitutes for the other.** Three compiler-emitted `eq_def`
> theorems (`digitTail`, `isDigits`, `strip`) are in the environment but **not** in
> `publicTheorems`, so no block/name pair can cover them: they need a block for the
> _footprint_ **and** a `generatedAuxAllowlist` entry for the _partition_. So the block
> count exceeds the `gatedNames` count — `lake build` in `../lean-basen` prints **both**
> figures (`grep -c '^#print axioms'` against `gatedNames`) and **fails** if either moves,
> and "they are the same number" is a false assumption that fails the build. **Read that
> gate line; do not quote a figure from this file** — this paragraph used to say `607`
> against `601`, which was `basen`'s count three changes stale (`docs-truth-closure` task
> 1.3, `GC-S8`). A comment claiming the opposite was written and
> refuted by the `partition` arm in the same commit; that is the fix-introduces-the-next-
> defect pattern, and it is recorded at the entries themselves.
>
> **Session 2c LANDED 2026-11-15** — `../lean-basen` `8aec2a8` → `909babe`. **The zero-spelling
> bug is FIXED and its witness landed.** `trimFor`'s all-absorbed branch now tests
> `isZeroSpelling` instead of `isDigits`, so `"  0"` reaches `some [48]` at every radix.
> Measured against a model written straight from `spec.md` + D3/D4 over **20 witness rows**:
> 4 disagreed before, **0 after**. All ten laws `[propext, Quot.sound]`-only, zero
> `Classical.choice`. Gate still **`533 = 484 + 49` / 27 jobs** (`RadixCodec` still
> unimported, so 2.2c remains the gate's blind spot).
>
> **The plan's prescribed fix was wrong, and the plan text is corrected.** `tasks.md` 2.3 had
> called the `isZeroSpelling` predicate (every byte a blank or the zero digit) "correct, and
> it is the design to finish". It is not — it reproduces **both** regressions of the design it
> replaced (`"  "` and `"0 "` both become `some [48]`). The cause, which neither earlier
> design named: **`strip` absorbs `"0 "` and `"  0"` identically**, so no predicate defined
> against `strip`'s output can separate leading blanks from trailing ones. The predicate that
> works has **three** conditions and separates blanks from zero digits _in its own recursion_:
> leading blanks only; at least one zero digit; every other byte a zero digit.
>
> **Two consequences the plan did not predict, both measured:**
>
> 1. **`trimFor_idem` LOSES its `IsRadix` hypothesis.** Both branches now settle on `strip`'s
>    own equations, so idempotence is about the normaliser's _shape_. The unused argument
>    fails `warningAsError` — the compiler making the same point. Dropped, not kept.
> 2. **`trimFor_none_toNat_none`'s zero branch must NOT go through the spelling predicate.**
>    A `strip`-empty list that is not a zero spelling contains a **blank**, and a blank
>    anywhere makes the fold reject (`toNat_none_of_mem_blank`). The route the plan described
>    needs `hr` on a digit-level lemma and is strictly harder.
>
> **`Classical.choice` warned here in a new place:** `Classical.byContradiction` closes
> `exists_blank_of_strip_nil_not_spelling` in one line and **leaks it** — measured on that
> very lemma before the constructive route was written. The constructive proof goes through a
> `Bool`-directed `any isBlank` search. Re-measure `#print axioms` on any lemma whose shape is
> "not-but-then-exists".
>
> **2.4 also LANDED 2026-11-15** — `../lean-basen` `ca552c7`: `trailing_blank_rejected`,
> `out_of_alphabet_rejected`, `trailing_data_rejected`, plus six support lemmas. **Section 2
> is now closed: 2.1–2.4 all done.**
>
> **The plan's wording for 2.4 was wrong in a way worth carrying forward.** This file and
> `tasks.md` both said a trailing non-digit and trailing data "all yield `none`", which reads
> as though `digitVal b c = none` alone suffices. It does not: **a blank byte reads as
> `digitVal b c = none`**, so the off-alphabet predicate is _true_ of a trailing blank. The
> trailing-data law therefore needs `isBlank c = false` as an explicit hypothesis, and the two
> rejections have different proofs — `strip` absorbs a blank, `isDigits` rejects a non-digit.
> A hypothesis the plan did not think of is not a convenience; it is a fact about the alphabet.
>
> **2.2c + 4.1 LANDED 2026-11-15** — `../lean-basen` `9d547dd`. The import and the pins, in
> one commit, and the coverage arm named **117** theorems and **two** `def`s when it fired —
> not the `~99` and the one predicted in the banner that used to sit here. `basen` still has
> **no generator** (`ls ../lean-basen/scripts/` fails, `grep -c 'BEGIN GENERATED' Axioms.lean`
> is `0`), so the 117 were pinned **by hand**. The arm remains the enforcement. Its two
> registries are _not_ interchangeable — see the START HERE block above.
>
> **Session 2b LANDED 2026-11-15** — `../lean-basen` `08d220f` → `a1fee8b` → `9a02f89`.
> **`numeralIso` is a full `Iso`**, both law directions unconditional on the quotient:
> the value↔byte bridge (`digitVal_some_byteOfDigit`, task 2.2b), `normF` + `normF_idem`,
> `map_val_eq_ofNat`, and `fixed_eq_ofNat` (task 2.2 + 2.2b′). All `[propext,
Quot.sound]`-only, zero `Classical.choice`. At that landing the gate still read **`533 = 484 +
49` / 27 jobs** with `RadixCodec` unimported — **since superseded: `653 = 601 + 52` at 28
> jobs**, because 2.2c landed. The `533` in this paragraph is history, not the current gate.
>
> **The `trimFor` zero-spelling bug that task 2.3 found is now CLOSED** (session 2c, above).
> The block below is kept as history because it is the measurement that started the fix; its
> claim that the `isZeroSpelling` predicate is "correct" is **disproved** in `tasks.md` 2.3.
>
> ```
> trimFor 10 "  7"  -> some [55]
> trimFor 10 "  0"  -> none          <-- must be some [48]
> isDigits 10 [32,32,48] -> false    <-- the cause
> ```
>
> The all-absorbed branch guards on `isDigits b ds` — the **raw** input, blanks included —
> so it rejects a spelling of zero that D3's table and the spec's "Three spellings are one
> value" scenario both require it to accept. Only the zero class is affected, which is
> exactly why the three-spelling witness is the task that finds it. `tasks.md` 2.3 records
> **both fix designs tried and reverted** (`ds ≠ []` alone is too weak — it admits `"  "`
> and `"0 "`; the `isZeroSpelling` predicate is correct and is the design to finish), the
> one hard lemma and why it needs `hr : IsRadix`, and the **six** proofs that must be
> re-shaped with the fix. **Read it before touching `trimFor`.**
>
> **Read `tasks.md`'s "Session 2 landed, part 1" block before starting the next session.**
> It records the four places this plan's prose was wrong, each found by the compiler:
>
> 1. **`trimFor` cannot be `List UInt8 → List UInt8`.** `"7x"` names no number, so collapsing
>    it would make `fill` a bijection onto a quotient of _meaningless strings_. It is
>    `Option`-valued; `normF` (identity on rejection) is what `Codec.Normal` instantiates.
>    So §2.2's codomain is `Normal (List UInt8) (normF b)`, **not** `(trimFor b)`.
> 2. **Two guards are not idempotent; one pre-pass is.** `digitTail (dropWhile isBlank s)`
>    is not idempotent: on `"0 7"` the first pass gives `[32,55]` and the second `[55]`,
>    because the zero is stripped _before_ the blank is seen. `strip` removes both in one
>    interleaving (`[55]` on the first pass), making `strip_idem` structural.
> 3. **`Base2.bitVal` accepts ASCII 48 _and_ 49** (`Base2.lean:36`), not 49/50. So no
>    encoder/decoder alphabet split exists and that paragraph was deleted.
> 4. **§2.2's stated route is incomplete.** Round-trip + `fill_surj` gives only the `Iso`
>    law's `→`. `←` needs numeral uniqueness (`natVal_inj_head`, now proved) **and** the
>    value↔byte bridge — which is task **2.2b**, new and open.
>
> **The gate trap fired in the reassuring direction.** `BaseN.RadixCodec` is **not** imported
> by `BaseN.lean` yet, so the gate never saw it and stayed green all session — §0.4's "an
> unimported module is indistinguishable from a module with no laws". Measured: the import
> makes the coverage arm name **99 unpinned theorems** + one uncovered `def` (`isNumeral`).
> Task **2.2c** lands that import with 4.1's pins, and it **cannot be left half-done**.
>
> **What is NOT done:** the **`trimFor` zero-spelling fix** and then the three-spelling
> witness (2.3), the rejection laws (2.4), **2.2c** (import + pins), 3.1's radix instances,
> the seven ties (§3.2), §4.2/4.2b's allowlist trim, and §5/§6.
>
> **Three corrections this session's compiler found, on top of session 2a's four** (all in
> `tasks.md` 2.2 / 2.2b / 2.2b′, each with its measurement):
>
> 1. **`normF`'s fallback cannot be the input.** `(trimFor b ds).getD ds` is the natural
>    total endofunction and it is **wrong**: `[]` is then a fixed point, while
>    `trimFor b [] = none` and `toNat b [] = some 0`, so the law's `←` would demand
>    `[] = ofNat b 0 = "0"`. The fallback is `ofNat b 0`, which makes every fixed point a
>    numeral (`fixed_is_numeral`). D2's _argument_ survives; its implementation did not.
> 2. **`vs.head? ≠ some 0` does not rule out `vs = []`** — the empty list's head is
>    `none`, which _satisfies_ it. `map_val_eq_ofNat` needs `vs ≠ []` as a separate
>    hypothesis.
> 3. **2.2b's recipe closes, with one step the plan did not name:** restate each arm's
>    `if`-chain as one equation at a **literal** radix (`unfold digitVal; simp`). That is
>    what removes the need for `split`, and `byteOfDigit_toNat_eq` (in-range, so no `% 256`)
>    is the final step — so obstacle (b) the plan feared is not an obstacle at all.
>
> **What it is, in one sentence:** `basen` decodes text to `List UInt8` and **never to a
> number**, so `"300"` gives three digit bytes and the number `300` never exists. This
> change adds the one missing rung — a **radix-generic** `digitVal` / `toNat` / `ofNat`
> over `Nat`, plus `numeralIso` per radix over the `Normal` quotient — for **base 2, 4, 8,
> 10, 16, 32 and 64**.
>
> Its `design.md` has four decisions that are **settled, do not re-litigate**: D2 the
> codomain is the **quotient** (over raw `List UInt8` the law is _false_, not unproved);
> D4 zero is the **single zero digit**, not the empty sequence; D5 `numeralIso` does **not**
> go through the `B32`/`B64` tail spine (padding there encodes a length class, which a
> minimal-width numeral has not); D6 the **seven** block isos are **kept and tied to the fold by
> a canonicity-filtered implication**, not deleted and not "proved equal" — base 64 re-encodes
> and compares, base 10 rejects `n > 255`, base 32 rejects a pad byte, and the `UInt8`-valued
> bases truncate, so an equality is false.
>
> ### `basen-radix` is SIX session-halves. Read this table before starting any of them.
>
> (The heading said "FOUR sessions" through three landings; the table had grown to six rows
> and the heading had not. Believe the table — and the `<count>` in this sentence is the one
> that goes stale, so it is stated once here and nowhere else.)
>
> **The first session is §1 (the fold), not §3.** An earlier banner said "do 3.2 first", which
> is impossible — 3.2's statements mention `toNat`, so the fold must exist to state them. 3.2
> was the **risk sink**, and the probe ran in session 1: base 10's block iso agrees with
> `toNat` on `"255"` and returns `none` on `"999"` where `toNat` yields `999`, so an
> equality is **false** and D6's implication-pair shape is confirmed. The seven ties
> themselves are still unwritten.
>
> | session          | tasks                                                                         | green at the end means                                                                                                                         | **not yet true**                                      |
> | ---------------- | ----------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------- | ----------------------------------------------------- |
> | **1** ✅ landed  | 1.1–1.4, **4.1**, 4.3's constants, + the throwaway block-iso probe            | `toNat`/`ofNat` exist, round-trip proved, `RadixAlphabets` agrees at all seven radices, gate green with the new laws pinned (`533 = 484 + 49`) | no `numeralIso`, no ties, no instances                |
> | **2a** ✅ landed | 2.1 (+ the uniqueness lemma 2.2's `←` needs)                                  | `strip`/`trimFor` total + idempotent; `trimFor_ofNat`; `natVal_inj_head`; all `[propext, Quot.sound]`-only                                     | `numeralIso` itself, no ties                          |
> | **2b** ✅ landed | 2.2b, 2.2, 2.2b′                                                              | the value↔byte bridge; `numeralIso` a full `Iso`, law unconditional on the quotient                                                            | `trimFor`'s zero-spelling bug; the witness; 2.2c pins |
> | **2c** ✅ landed | **fix `trimFor`, then** 2.3, 2.4, **2.2c + 4.1**, 4.4, 4.5, 5.1/5.1b/5.2      | zero spellings accepted; witness mutation-tested; rejection laws; 117 laws imported and pinned by hand; gate `653 = 601 + 52` / 28 jobs        | no ties, no radix instances                           |
> | **3** ✅ landed  | 3.1's radix instances, 3.2 (all seven bases), 3.3–3.5, 4.2, 4.2b, 4.3 (again) | all seven block isos tied; allowlist **18 → 11**; header constants re-derived; gate `722 = 670 + 52` at 29 jobs                                | **its own review findings (§8)**                      |
> | **4** ✅ landed  | 5.3, 5.4, 6.2, 6b.x, 7.x                                                      | value-check inventory, `CHANGELOG`, two-repo commits recorded, non-goals stated                                                                | —                                                     |
> | **5** ✅ landed  | `tasks.md` §8's 13 MUST / 17 SHOULD / 14 NITPICK                              | every MUST closed or one of the three refuted by measurement; spec delta true of the code; **archived 2026-11-15**                             | — (`basen-radix` is archived)                         |
>
> **Why session 2 moved from §3 to §2, and session 3 is now the ties.** §4.1 plus the
> asserted constants had to land with §1 (a `BaseN` theorem with no `#guard_msgs` block is
> a RED gate, so there is no partial state). §2's `numeralIso` is stated over
> `Normal (List UInt8) (trimFor b)`, so it needs `trimFor` and is **independent of the
> ties**; §3.2's seven implications are the larger and riskier piece and deserve their own
> session. Doing §2 first also leaves the allowlist untouched until session 3, where
> §4.2's trim and §4.3's constants land together — which is what the "cannot be left
> half-done" rule below requires.
>
> **Tasks that CANNOT be left half-done** — stopping mid-way leaves a RED gate, and this repo
> requires a green build per commit:
>
> - **4.1** — a public `BaseN` theorem with no `#guard_msgs` block and no `gatedNames` entry
>   fails the coverage arm.
> - **4.2 together with 4.2b and 4.3** — trimming `definitionSurfaceAllowlist` without
>   re-deriving the header constants trips `headerNumbers`. These three are one commit.
> - **Any commit that adds a `BaseN` public theorem.** There is no partial state where a law
>   exists but is not yet pinned. This is why `BaseN.RadixCodec` is **deliberately unimported**
>   right now: importing it without pinning makes the gate red on 99 theorems, so the import
>   (2.2c) and the pins (4.1) are **one commit**.
>
> **Everything else stops at a task boundary cleanly.** If a session runs out of time, stop
> _before_ one of the three above, not during it.
>
> **A cold-start reader needs exactly three things besides this table:** §0's measured facts
> (the two-repo split, the `codec` pin, the `BaseN.lean` import requirement); the note that
> **`basen` has no generator**, so pinning is by hand; and the rule below.
>
> ### Trust the measured rows of `basen-radix`; verify the derived ones
>
> Two adversarial review rounds ran on this plan (`openspec/changes/basen-radix/reviews/`).
> The finding that matters is not any single defect — it is **which ones survived**:
>
> | kind of claim                                                                                                                                                                                                    | survived both rounds?                                |
> | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ---------------------------------------------------- |
> | a fact obtained by running a command (`§0`'s two-repo split, the pin, the `BaseN.lean` import, the seven block-iso names)                                                                                        | **yes, untouched**                                   |
> | a claim _derived from_ those facts by prose (`"seven entries"` from a list of ten, `"the same shape"` for two functions that are `48 + d` and one that is not, `"special cases"` for canonicity-filtered guards) | **no — 4 of round two's 5 MUSTs were of this shape** |
>
> **The instruction, stated plainly: implement first and read the design after.** Not the
> other way round. It was written for session 1 and **it earned its keep there** — two of
> the plan's derived claims were wrong and the compiler found both (the `ofNat`
> `n+1`-tail formulation, and `Classical.choice` leaking from `omega` on a conjunction).
> **It applies to session 2 unchanged.** Promoted here because it is the single most useful
> thing either review round produced:
>
> > _"That's a signal about the plan's prose, not just its content. For session 1 I'd suggest
> > implementing first and reading the design after, rather than trusting the document's
> > derived claims. The parts that survived both rounds untouched are the ones grounded in a
> > command — and those are the parts you should trust."_
>
> Concretely, in order:
>
> 1. **Run `§1`'s commands first.** `grep` what exists, write `toNat`/`ofNat` against the tree,
>    and let the compiler and the gate tell you what is true.
> 2. **Then read `design.md` D1/D2 and compare** — not to learn what to do, but to see whether
>    the prose agrees with what you built.
> 3. **Where they disagree, the command wins**, and the sentence gets corrected in the same
>    commit. That is not a special rule for this change; it is `AGENTS.md`'s standing one.
>
> **Why the prescription and not just the diagnosis:** "verify before relying" tells you to
> distrust the prose and then still consult it. The measured conclusion is stronger — the
> derived prose was wrong **four times in five**, so the default should be to build against the
> commands and treat `design.md`'s derived claims as a review checklist, not a specification.
> Round two found: an allowlist said to hold "seven entries" that holds **ten**; two inverse
> maps said to be non-injective that are **`48 + d`**; a single `BlockVal` placeholder that
> does not typecheck across `UInt8` and `List UInt8` codomains. Each was caught in one command.
>
> **And the meta-lesson, which is why this section exists:** four of those five were
> introduced _by the fix for the previous round's finding_. When you land a fix to this plan,
> re-read the sentence you wrote about it in the same commit — the repo's standing rule, now
> with a measured hit rate on this change.

> ### `basen-radix` spans TWO repos, and the split is the first thing to get wrong
>
> Measured 2026-11-13, so no session has to rediscover it:
>
> |                                                               | where           |
> | ------------------------------------------------------------- | --------------- |
> | the **code** (`BaseN/*.lean`, `Axioms.lean`, `lakefile.lean`) | `../lean-basen` |
> | the **spec** (`openspec/specs/basen/spec.md`) and this change | **this repo**   |
>
> **`../lean-basen` has no `openspec/` directory at all.** Every `openspec` command runs
> here; every `lake` command runs there. It is a **separate git repo with a separate
> history**, so "commit early" applies per repo — a commit here does not commit a `BaseN/`
> edit.
>
> **`../lean-basen` builds green today**: `lake build` →
> `Build completed successfully (31 jobs)`, eight gate lines self-consistent
> (`764 = 704 + 60`). That is a regression baseline, not a repair job. **Quote the gate;
> the numbers above are from the 2026-11-29 build and `basen` has no `checks.gate-lines`
> equivalent to regenerate them** — re-run `lake build` in `../lean-basen` for the
> current figures.
>
> **The `codec` pin is `14b54fa` — and no bump is
> needed.** Measured by diffing the **declaration lines** of `Codec/Normal.lean` at both revisions:
> the 12 declarations this change needs (`Normal`, `Normalizer`, `fill`, `fill_surj`,
> `decodeNormal`, …) have identical names and signatures. The files differ in docstring prose
> only (29 insertions / 9 deletions), which does not affect the pin. Both toolchains are
> `v4.35.0`. Do not bump the pin
> "just in case": that moves 157 commits of unrelated `codec` work into the blast radius
> (`git rev-list --count 14b54fa..HEAD`; the count grows, so it is a pointer to the command,
> not a figure to trust — `docs-truth-closure` task 1.3).
>
> **A new `BaseN/*.lean` must be imported by `BaseN.lean`** or `lake build` never compiles
> it and its laws never reach the gate. An unimported module is indistinguishable from a
> module with no laws — which is the repo's own recurring defect class wearing a new hat.
>
> `codec-drift-closure` and `codec-audit-round-nine` both **landed and archived** (2026-11-12
> and 2026-11-13). **Do not start either again.** Read their `tasks.md` under
> `openspec/changes/archive/` as history; round nine's `reviews/round-ten.md` is the evidence
> base for the prose-vs-code defect class, and `codec-drift-closure`'s `design.md` D0 is the
> measured table of six instances of it.
>
> **`basen-nat-iso` was RETIRED into `basen-radix`** (2026-11-13) — it was the base-10-only
> slice of the same layer, and landing both would have given one package two `Nat` codecs and
> two zero conventions. Its analysis is carried forward; `basen-radix/tasks.md` §6.1
> tabulates where each requirement went. Do not reopen it.
>
> `basen-uppercase-prepass` **landed 2026-11-15** — the library-division decision was made in
> favour of keeping the pre-pass in `basen` (see its `tasks.md` §6.5). Do not reopen the
> question of whether it belongs in `codec`; the answer is recorded.
>
> ### `codec-drift-closure` attacks the one class the gate arms cannot see
>
> Round nine's own five-pass adversarial review ended its **gate** axis with
> _"NO FURTHER MUSTS FOUND"_ — the arms are mutation-tested, the vocabulary reconciles, the
> class table is probed in both directions. What the same review produced instead was six
> **prose** findings, five of them one shape:
>
> > **a claim whose stated method is not its code's method.**
>
> | the claim                                                                      | the code                                                        |
> | ------------------------------------------------------------------------------ | --------------------------------------------------------------- |
> | a header cell read `thmInfo 769 — the gated/allowlist partition`               | the partition is `427`; `769`/`771` is a _census_               |
> | a review file said it held "every id"                                          | three cited ids missing, three findings sharing one id          |
> | a list was described as "ordered longest-match-first"                          | not length-sorted; nothing asserted it                          |
> | a check's docstring said "the cross-file comparison is what `lake build` does" | the check compared two lists _inside itself_                    |
> | "`grep -rn Normalizer Codec/` finds none"                                      | `Bench.lean:61` constructs one — the **path** excluded the file |
> | a range `26.97–28.56`                                                          | not a cell of any table; `28.56` excludes a committed `28.70`   |
>
> **The fix is not a fifteenth arm.** It is `design.md` D2/D3: a number that a reader
> cannot re-derive from a command is a number that will be wrong within one change, so
> **generate it or delete it**; and a sentence that says _how_ a check works is a claim
> about code, so **assert its effect or delete it**. Round nine already proved the pattern
> with the footprint vocabulary: assert that each phrase produces its own label (an
> effect), rather than that the list is sorted a particular way (a rule that turned out to
> be **false of the correct list**).
>
> **Group A is blocked on the host, not on the work.** The benchmark re-run needs an idle
> machine. **If the host is loaded, do Groups B/C/D and leave Group A open — never restamp
> the tables from a loaded run.** Round nine deferred it once for exactly that reason and
> its ledger says the committed medians are pre-`§1` measurements of a program that no
> longer exists (`benchBurst`'s buffer and guard both changed).
>
> ### The two lessons round nine added, which you will need
>
> **A fix is the most likely source of the next drift.** Round nine's five review passes
> each found defects in the pass before's fixes, and **three were introduced by the fix for
> the previous defect.** So when you land an arm, mutation-test it _and_ re-read the
> sentence you wrote about it.
>
> **The padded range.** Four times in one session a range was written by taking one run's
> value and widening it until it covered another's — each time while fixing the previous
> occurrence. A range must contain its own derivation's endpoints; derive both ends and say
> which you are quoting. `~20–22×` excluded `19.58`; `~19.6–22.0×` excluded both;
> `26.97–28.56` was not a cell of any table.
>
> ### Reviewer ids resolve in-repo, and the reconciliation is a build check
>
> The source cites findings as `review P<pass>-<axis><n>` — `P2-A4`, `P3-M4`, `P1-PA1`.
> They resolve to `openspec/changes/archive/2026-11-13-codec-audit-round-nine/reviews/round-ten.md`, which
> holds every id with what it found and what closed it. **`checks.reviews` fails the build
> if a cited id has no row, or a row has no citation, in either direction.** An id whose
> record lives only in `/tmp` is a citation to a file that will not exist.
>
> ### Archived rounds, so they are not re-invented
>
> `codec-gate-denominators` landed and archived 2026-11-08 (41/41, `+10 / -0`); its
> `isBareProj` predicate is landed and gate-green, and round nine's task 6.2 was struck
> because that predicate supersedes it. `codec-audit-round-eight`, `-six`, `-five`,
> `-four`, `-three`, `-two` and `lean-basen` are all archived with ledgers under
> `openspec/changes/archive/`. Read a `tasks.md` there as **history**; do not reopen it.
>
> ### This box has gone stale twelve times
>
> It has named a landed change, denied an open one, and undercounted tasks, repeatedly.
> **Believe the command, never this box.** It names the _change and the order_, never a
> task count, and **not the finding count either** — round nine's re-evaluation changed
> that by more than a deletion pass would suggest.
>
> ### Reviewer ids in the source resolve to a file, not to `/tmp`

The source cites findings by id — `review M-1`, `review A-6`, `review G-01`, `review F-1`.
Their reports were written under `/tmp`, which is **not** under git history, so the ids are
resolved by
`openspec/changes/archive/2026-11-13-codec-audit-round-nine/reviews/round-ten.md`: a table of every id, what it
found, and what closed it. **That file is the artifact; the `/tmp` reports never were.** If
you cite a review id from now on, either add it there or cite a change's `tasks.md`.

Round ten is also the round whose _reviews of this round_ are recorded, four passes deep,
because the pattern it establishes is the one to carry: **every pass found defects in the
pass before's fixes**, and three of them were defects introduced _by the fix for the
previous defect_. A fix is a check, and a check is only as good as what enters it.

### The lesson has now fired in THREE layers, and round nine found the third

> **"A check is only as good as what _enters_ it."** That sentence arrived in round
> eight about the **axiom gate**. Round nine found it is not about the gate — it is
> about checks, and it has now fired in three separate layers of this repo:
>
> | layer               | the check                                                                                                                                                                                  | what enters it, unaudited                                                                                                                                                                                                                 |
> | ------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
> | **the gate**        | rounds five–eight: a name classifier, a prefix filter, an attribution rule, a `skipped` total, `isBareProj`, a mirror list — thirteen instances, then a **vocabulary** (round nine's 5.3a) | a phrase list that decides which docstring segments are footprint claims, so a spelling it does not know is not checked, not skipped, and not out of scope — **it does not exist**                                                        |
> | **the bench**       | `benchBurst`'s fold guard, `if sink == 0 then throw`                                                                                                                                       | the sink is a **constant `7`** on every multi-call row: `31a+1 mod 256` has period 16, and every window was a 512-byte slice of an all-`1` buffer. The guard passed, and every committed burst median from six rows was clock granularity |
> | **the prose table** | a committed performance cell                                                                                                                                                               | another session's `ns/byte` **control** column, at a different `n`, presented as an `ns/step` cell of this session's two-run table — the citation form of the subtraction the same file forbids                                           |
>
> **Name the three, not the instances.** The gate instances were each fixed individually
> and the class survived fourteen times; the reason it keeps surviving is that "what
> enters this check" is a question about a **place**, and a fix in one place does not
> travel to another. So when you write a check — any check, in any of the three layers —
> ask in order: what is the **denominator**; what are the **removals, by cause**; and if
> the input is selected by **matching a vocabulary**, what is **the vocabulary's own
> denominator**. The third question is round nine's addition and is the one a careful
> author still forgets, because a vocabulary does not look like a filter.
>
> The bench half also has a mechanical rule now: **`benchBurst` asserts
> non-invariance, not non-zero-ness.** The two catch different folds — a hoisted loop
> returns one value forever whatever it is, and an elided one can return a varying set of
> zeros — and a row whose `measure` cannot vary with the call index is a `measure` defect,
> not a buffer one (`arrayRead` was exactly that: it read index `0..39` of a buffer that
> varied only at index 0).

### Why the ninth and tenth rounds exist, in one paragraph

> Ten adversarial rounds have produced **zero soundness defects** — no
> `Classical.choice`, no `sorry`, every law `[propext, Quot.sound]`-only. What they
> produce, every round, is **one defect class, fourteen times over**: _a check whose input
> has a filter that nothing audits._ `codec-gate-denominators` exists to stop that at the
> generator instead of fixing instance fifteen. Read its proposal's table of all fourteen
> — it is the single most useful page in `openspec/` for understanding why the gate arms
> are shaped the way they are.
>
> ### What round eight closed, and the one thing to carry forward
>
> Round eight's findings were **all one shape: a check that reports nothing.** Four of
> them, and each is now a printed, asserted count:
>
> | was invisible                                                                                         | now                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             |
> | ----------------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
> | `opaqueInfo`/`axiomInfo` — matched by **no arm** of eight, and `exclusions` _refuses_ an `opaque`     | a `constantKindCensus` arm prints all seven `ConstantInfo` kinds and **fails** the build on a non-zero `opaque`/`axiom`                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                         |
> | `propProjections`' validity — the docstring said a non-projection entry "would fail"; nothing checked | a second arm reads the **same** `isBareProj`; mutation-tested                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   |
> | the footprint arm's denominator — it printed how many claims it **read**, never how many existed      | a denominator plus a skip split **decomposed by cause**, both asserted by `expectedFootprintCounts`; two quantities stay printed-only, and the gate's own log line says which is which. **Read the log for the numbers — never a number written in a file** (`codec-drift-closure` §2.4: this cell quoted the round-eight values for a whole round after they had moved, and README's copy of them went stale in 3 of 14 lines). The _design_ the cell records is that the arm reports a denominator, its removals **by cause**, and its vocabulary's own denominator. (History worth keeping: an earlier version of this cell said "three are asserted, `8 left`"; `codec-gate-denominators` §1.3 then split the `8` by cause, so the number of asserted quantities moved from three to five.) |
> | `gen-axioms.lean`'s **mirror** of `propProjections`                                                   | drift found and fixed; it had un-pinned `Codec.Suffix.hle` while `headerNumbers` read the mirror's own count, so the numbers agreed with each other and not with the tree                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       |
>
> **The lesson, now five times over, and the fifth one is the sharpest:** a check is only
> as good as what _enters_ it — and a **mirror list is a name list.** Round five's
> `isDerivedDefName` removed `Iso.prod` from a green gate; round seven's
> `nm.getPrefix == \`Codec` removed 139 declarations; round eight's attribution rule
> skipped two live claims; and round eight's regeneration found a _second copy_ of a
> name list, three entries to the real one's four, that had been silently un-pinning a
> law. Two lists that must agree, and no arm comparing them, is the same defect as one
> list with no completeness arm. **When you add a check, ask what removes things from
> its input, whether that removal is recorded — and whether anything else holds a copy
> of the same list.**
>
> ### `nix fmt` does not format markdown here — use the flake formatter
>
> Cost a build cycle in round eight, so it is here, not buried. **`nix fmt` in this
> dev shell has no `prettier`**: it formats `*.nix` only and prints "0 changed" for
> markdown it never touched. Every "`nix fmt` clean" claim in this file's history and
> in the archives covered Lean and Nix and **not markdown**. The real markdown gate is
> `checks.aarch64-darwin.formatting` (treefmt + sandboxed prettier), reachable as
> `nix build .#formatter.aarch64-darwin`; it **caches per tree**, so after an
> out-of-band edit run it with `--clear-cache`, and remember the check reads the
> **git tree**, so an uncommitted fix cannot turn it green. Round eight found a
> pre-existing red this way (`185eebd`, an archived ledger).
>
> ### The archive hazard, which has now fired three times
>
> A MODIFIED block **replaces** the live requirement wholesale, so any live scenario the
> delta does not restate is dropped at sync time. Two changes modifying the same
> requirement must archive dependency-first, with the order recorded in the later
> change's `tasks.md`. Fired in `lean-basen` / "The `basen` bases are `Codec` values",
> and twice in `codec/axiom-gate` (`round-two`→`round-three`, then `round-three`
> rewriting `round-two`'s text). **Check the live spec's scenario count against the
> delta's before syncing** — `openspec validate` will not always catch a narrowed set.
> Round eight's archive was checked: `+96 / ~0 / -0`, 32 scenarios, nothing dropped.
> Do the same for any future change that touches a requirement another already rewrote.
>
> ### History, so it is not re-invented
>
> `codec-audit-round-five` closed 46/46 and archived 2026-11-07
> (`R6-01`…`R6-38`; the def-side audit arms). `codec-audit-round-four` closed 52/52
> (`R5-01`…`R5-37`). `codec-audit-round-three` closed 56/56 on 2026-11-06 (7
> requirements added, 6 modified, 0 removed). `codec-audit-round-two` closed 42/42 on
> 2026-11-05. All four are additive-only deltas, verified scenario-by-scenario at their
> archive time rather than assumed. Read an archived `tasks.md` as **history**; do not
> reopen it.

## Current state

**Do not record status here — compute it.** The ledger is the source of truth:

| Question                       | Authoritative file                                                                        |
| ------------------------------ | ----------------------------------------------------------------------------------------- |
| **What is the task right now** | whatever `openspec list --json` reports; **six open, `codec-consumer-surface` §6.1 next** |
| Open changes + task counts     | `nix develop --command openspec list --json`                                              |
| Are the spec deltas sound      | `nix develop --command openspec validate --all`                                           |
| Archived history               | `openspec/changes/archive/<date>-<name>/tasks.md` (e.g. `2026-11-05-lean-basen`)          |
| Lessons (not direction)        | `openspec/lean-notes.md`                                                                  |

**Six changes are open as of 2026-12-03** — read `openspec list --json` for the task
counts, which move every session and are not restated here. `openspec validate --all` is
**17 passed, 0 failed**. They are the remaining remediation batch for the 2026-11-27
audit, and the top of this file carries the landing order and the exact next task
(`codec-consumer-surface` 6.1). `openspec/reviews/BATCH.md` has the plan;
`openspec/reviews/VERIFICATION.md` has what was measured and what was refuted.

**`codec-consumer-surface` is 25/34, not archived**: §1–§5 landed across the last two
sessions (`codec` `451 = 382 + 69`/defs `144`; `basen` `768 = 714 + 54`/defs `190`), §6
(the `UX-9` cross-repo move) and §7 (integration, glue re-count, sync) are open. **Three
plan statements were measured FALSE and corrected in place** (§2.3's `Unambiguous`
hypothesis, §2.5's claim that the counterexample fails `Rel_of_encodeWhole`, §4.3's
`"010"` witness), plus one _class_ of defect — a footprint guessed from the goal's shape
— three times. Read tasks.md §2–§5 before touching a neighbouring task: the pattern is
that the _hypothesis_ or _the law itself_ was wrong, never the tactics.

**The batch's first change landed: `docs-truth-closure` archived 2026-11-29** (17/17) as
`openspec/changes/archive/2026-11-29-docs-truth-closure/`. It made each `Axioms.lean`
header arm **read its own prose** (a stale number is now a build failure, and a _missing_
figure is a failure rather than a skip), made `codec`'s `ConstantInfo` census assert, gave
`basen` the block-count and decomposition assertions it lacked, corrected the twelve
measured figures, rewrote `basen`'s README to describe the numeral layer, and recovered
the dead `codec-audit-round-seven` ids into `openspec/reviews/round-seven-ids.md` (which
`checks.reviews` now resolves in both directions). It added **no theorem** — the gate
reads `codec 447 = 365 + 82`, `basen 764 = 704 + 60` before and after. What it did move
is `basen`'s **definition** count, `187 → 185`, because the audit arm measured `"go"` live:
`B32.brecOn.go`/`B64.brecOn.go` were compiler workers sitting in the authorial-surface
universe. The arm did its job: the entry was **live**, and adding it was what surfaced the
two defs. A def-count move is legitimate in this change; a **theorem**-count move was not,
and did not happen.

**This section used to say "no change is open, the next work is an owner decision". That
was true of _which consumer library to build_ and false of the audit — the findings were
already measured and scoped, and presenting them as a decision point left 134 tasks'
worth of verified work on the table.** The distinction to keep: product direction is the
owner's; converting a finished audit into changesets is not.

`basen-consumer-surface` **archived 2026-11-27** (16/16) as
`openspec/changes/archive/2026-11-27-basen-consumer-surface/`, **synced before archiving**
(this repo `36488a1`) — which is why `openspec archive` reported `specsUpdated: false` with
every operation count zero. At sync the scenario diff was re-run on the live spec first:
`4 → 6`, `2 → 3`, `4 → 5`, **0 live scenarios dropped**, plus one ADDED requirement with 3
scenarios. Post-merge `spec/basen` is 19 requirements / 75 scenarios and the spec diff is
**120 insertions, 0 deletions**. What it landed: five `Run` values, the padded pair's
`RunThenTail` with both equality laws `intro n s; rfl`, two asserted enumerations plus a
cross-list law, and the strict numeral reader (today `isReduced`/`isNumeralSpelling`/
`readNumeral` — renamed in `codec-consumer-surface` §5.2, the old names kept as aliases)
with its `some`-form contract. `codec` was untouched — 15 jobs before and after.

`codec-decodeone-completeness` **archived 2026-11-24** (18/18) as
`openspec/changes/archive/2026-11-24-codec-decodeone-completeness/`, `+1 / ~0 / -0` at
sync (one ADDED `codec` requirement, four scenarios, nothing dropped). It closed
`decodeOne`'s last open proof obligation with `TotalFirst`, having first discovered the
predicate the plan proposed does not distribute — see the START HERE block's D1.
`basen-varint-performance` **archived 2026-11-20** (22/22) as
`openspec/changes/archive/2026-11-20-basen-varint-performance/`. It gave
`basen-varint-radix`'s deferred §11.4–11.6 a live home and closed all three: the single
pass, the C yardstick, and the substrate entry. Its spec delta was synced before archiving
(one MODIFIED requirement, `basen`: three scenarios added, none dropped).
`basen-varint-radix` archived
2026-11-19 (52 tasks, 4 unticked by design — see the START HERE block for why, and for how
their remainder is tracked). `codec-drift-closure` (the closure of round nine's residue plus
the one defect class the gate arms cannot see — a claim whose stated method is not its code's
method) landed and archived 2026-11-12; `codec-audit-round-nine` landed and archived
2026-11-13; `basen-uppercase-prepass` (**20/20**), `basen-radix` (**59/59**) and
`basen-varint-radix` (**48/52**, remainder deferred) archived 2026-11-15 and 2026-11-19.

- `codec-drift-closure` — **archived** 2026-11-12 as
  `openspec/changes/archive/2026-11-12-codec-drift-closure/` (33/33). It closed round nine's
  residue and the one class the gate arms cannot see: **a claim whose stated method is not
  its code's method.** What it left behind is the part worth knowing: `checks.gate-lines`
  regenerates README's quoted gate block and fails on drift (the block was **3 of 14 lines
  stale** at its start, while the prose said "pasted verbatim from a green build");
  `checks.values` asserts README's two value counts from an environment walk;
  `scripts/audit-method-sentences.py` enumerates method sentences **with a denominator**
  (4,991 prose lines scanned, 728 matched, 9/9 markers firing). Four live falsehoods were
  fixed, including two "ordered longest-match-first" sentences that were **false of the
  correct list**. Its Group A also took the benchmark re-run round nine had deferred, on an
  idle host, and restamped all three performance tables to **vintage 2026-11-09**.

- `codec-audit-round-nine` — **archived** 2026-11-13 as
  `openspec/changes/archive/2026-11-13-codec-audit-round-nine/` (69/69). Round nine's implementation
  plus a **five-pass adversarial review of that implementation** (the review is recorded
  in-repo at `openspec/changes/archive/2026-11-13-codec-audit-round-nine/reviews/round-ten.md`, with every
  finding id resolvable and `checks.reviews` asserting it). It closed §5.3a's
  **vocabulary hole** (22 of 155 docstrings were invisible to the footprint arm; the arm
  now asserts `recognised + blind + exempt = mentioningLiteral` with `blind = 0`), made
  `benchBurst` **assert non-invariance** rather than non-zero-ness, added `checks.bench`
  (which was red from the day it was written — `nativeBuildInputs` had no Lean),
  `checks.mirror` and `checks.reviews`, promoted `Codec.findFrom.induct`, and gated
  `Codec.alt_not_functional` / `Codec.functional_pure` to record where `Functional` fails
  to compose. **Its `2.1`/`2.3` are open — the benchmark re-run — and they are
  `codec-drift-closure`'s Group A.**

- `codec-gate-denominators` — **archived** 2026-11-08 as
  `openspec/changes/archive/2026-11-08-codec-gate-denominators/` (41/41, synced
  `+10 / -0`, 32 → 42 scenarios, none dropped). It installs the **arm obligation**: every
  diagnostic arm reports its _denominator_ and its _removals decomposed by cause_, both
  **asserted**, not logged. Three arms came into compliance (def classifier per-pattern
  decomposition, footprint `skipped` split into three causes, the pattern audit reading
  one rule), and `isBareProj` was hoisted from two `let rec` copies into **one** definition
  and fixed — it now separates a projection of a _hypothesis_ from an application of a
  proved _theorem_ by the head constant's own body, not by head-and-arity. Five captures
  moved out of the gated set (`CandAligned_fst`/`_at`, `packedCands_mem`, both
  `Iso.*_eq_some_of_*`); `roundtrip`, `findFrom_finds` and `CandAligned_tail` stay gated.
  Its `tasks.md` §1 has the measured log lines, §5.5 records the regeneration diff that
  caught a comment sitting inside a generated region, and **0.4a is a violation report**,
  not a completed task — read it before trusting a 41/41.

- `codec-audit-round-eight` — **archived** 2026-11-07 as
  `openspec/changes/archive/2026-11-07-codec-audit-round-eight/` (22/22). The eighth
  review round produced 9 MUST / 15 SHOULD / 18 NITPICK; five were fixed in the landing
  session and **two refuted** (R8-01's `filter ||` and M-2's `86→106`). What the change
  landed is four counts that were previously silent — the `constantKindCensus` arm, the
  `propProjections` **validity** arm, the footprint **denominator** (a denominator, a
  skip split **by cause**, and the vocabulary's own denominator — quote the gate for the
  numbers), and the fix for a **mirror list**
  in `scripts/gen-axioms.lean` that had been un-pinning `Codec.Suffix.hle` while
  `headerNumbers` read the mirror's own count. Read its archived `tasks.md` as history.
  Its §6 records the paper/numbers SHOULDs it fixed and the ones it **refuted** (S-6's
  suffix-vs-component, N-7's "15 jobs" — `lake build` really does print that).

- `basen-uppercase-prepass` — **20/20 complete 2026-11-15, awaiting archive.** Replaced
  `Base16`'s 24-theorem case-folding tier with the shared `BaseN.Common.upperBytes`
  pre-pass, corrected the RFC §8 `MAY`-vs-`MUST` misquote that had justified the tier, gave
  `Base32` the same decoder (purely additive), and **excluded base64** with an assertion
  rather than a comment. Three ADDED `basen` requirements. Gate `722 → 698` (−24). The
  library-division question — whether a case-folding pre-pass belongs in `codec` — was
  answered **no** and recorded at `tasks.md` §6.5: `upperBytes` is a concrete alphabet
  operation and `codec` ships no concrete format (`[S3]`); what it supplies is the
  `Normalizer`/`decodeNormal` mechanism, which both bases now use.

- `basen-radix` — **ARCHIVED 2026-11-15** as
  `openspec/changes/archive/2026-11-15-basen-radix/` (59/59). Adds the
  missing rung in `basen`: a radix-generic
  `digitVal`/`toNat`/`ofNat` over `Nat` plus `numeralIso` per radix over the `Normal`
  quotient, for bases **2, 4, 8, 10, 16, 32, 64**, and ties all seven block isomorphisms
  to that fold.

  **Session 3 landed 2026-11-15** (`../lean-basen` `11b67b9`…`bae490a`, this repo `829c3bb`):
  the seven ties, the seven radix instances from one source, the mutation sweep, the D5
  docstring, the dispatch-sentence reconciliation, the allowlist change and every
  re-derived constant. Gate **`722 = 670 + 52`** at 29 jobs; defs `161 = 150 + 11`;
  sandboxed bench green.

  **§8 landed 2026-11-15** (`../lean-basen` `bb63ff8`…`c1fcb66`, this repo `046e857`…
  `0079e03`). Three post-implementation reviewers had audited the landed change against
  `README.md`/`PAPER.md`/the spec and found **13 MUST / 17 SHOULD / 14 NITPICK = 44**
  (`tasks.md` §8, reports at `reviews/post-impl-*.md`). All are now **closed or refuted**,
  and the three headline findings were the repo's oldest defect class — _my own work being
  wrong_: a false docstring about the b64 tie (`"Zg=="` is accepted by the block and
  unreadable by the fold), seven `:= rfl` theorems added to satisfy the def-coverage proxy
  rather than to state laws, and `Axioms.lean`'s header paragraph stale by 189 theorems
  beside a sentence claiming it cannot be. Gate **`716 = 664 + 52`** at 29 jobs, defs
  **`159 = 142 + 17`**. Read §8 as **history** now — its reports are the evidence base for
  the defect class, not a backlog.

  Its `design.md` has four decisions that are **settled, do not re-litigate**: D2 the
  codomain is the **quotient**; D4 zero is the **single zero digit**; D5 `numeralIso` does
  **not** go through the `B32`/`B64` tail spine; D6 the block isos are **kept and tied by a
  canonicity-filtered implication**, not deleted and not "proved equal".

- `basen-nat-iso` — **RETIRED 2026-11-13 into `basen-radix`**, deleted at 0/18. It was the
  base-10-only slice of the same layer: same quotient argument, same "a number is its
  canonical numeral", same leading-zero policy. Landing both would have put two `Nat`
  codecs in one package with two quotient stories and two zero conventions.
  `basen-radix/tasks.md` §6.1 tabulates where each of its three requirements went; nothing
  in its analysis was lost. **Do not reopen it.**

- `codec-audit-round-six` — **archived** 2026-11-07 as
  `openspec/changes/archive/2026-11-07-codec-audit-round-six/` (32/32 tasks, both
  gates green). Authored 2026-11-07 from the seventh review round (three read-only
  workers; reports `/tmp/r7/{A,B,C}.md`, merged ledger `/tmp/r7-SYNTHESIS.md`).
  33 findings (`R7-nn`): 5 MUST / 12 SHOULD / 16 NITPICK, plus **10 refuted**, and
  **two more refuted while fixing them** (its §9 now records both). Read its archived
  `tasks.md` as history; do not reopen it. Four things worth carrying forward:
  - **Zero soundness defects.** 502-constant sweep: no `Classical.choice`, no
    `sorry`. Every MUST was a false claim _about_ the mathematics.
  - **§1 found 26 footprint claims, not the 11 reported** — an environment walk
    catches what a per-family `#print` sweep misses. The gate now **prints** the
    count, which is how the next finding below was possible: round seven widened the
    arm's enumeration predicate (`getPrefix` → `isPrefixOf`) and its attribution rule,
    after which the printed count went **9 → 145** and seven further mis-claims fell
    out (`codec-audit-round-seven` GC-01). The lesson: an arm that reports no count
    cannot be told from an arm that reads nothing.
  - **§6.6's port reproduced §1's trap.** `basen`'s new footprint arm was green on
    **6 of 52** claim sites until the attribution rule was fixed (a claim that names
    a _different_ declaration right beside it was being dropped). It then found two
    real under-strong claims. **Mutating a new check is not optional.**
  - **Two reviewer figures refuted** (`[S1]`'s "should be 21": the walk returns 19,
    only the decomposition was wrong; R7-14's "both CHANGELOG SHAs resolve nowhere":
    both resolve in `basen` and are ancestors of HEAD) — and a third refuted during
    §2.3 (the suggested `nativeDecideCount` fix left block comments uncounted; a
    naive total read 18 against a true 12).
- `codec-audit-round-five` — **archived** 2026-11-07 as
  `openspec/changes/archive/2026-11-07-codec-audit-round-five/` (46/46 tasks, all
  three repos gated). Authored 2026-11-07 from the sixth
  adversarial review round (three read-only workers; reports `/tmp/r6/{A,B,C}.md`,
  merged ledger `/tmp/r6-SYNTHESIS.md`). 38 findings: 7 MUST / 15 SHOULD / 16 NITPICK,
  plus **26 refuted** — a third of what the reviewers set out to falsify turned out
  sound, and those are recorded in its §9 so they are not re-derived. The proof it
  needed was inlined in its Appendix A and verified to compile, so no `/tmp`
  dependency remains. Do not reopen it; read its archived `tasks.md` as history.
- `codec-audit-round-four` — **archived** 2026-11-07 as
  `openspec/changes/archive/2026-11-07-codec-audit-round-four/` (52/52 tasks). 37
  findings (`R5-nn`): §1 refuted `LengthDet → RelAligned` and proved the four-way
  independence diagram, §2–§3 landed three advertised-but-absent laws, §5–§6 corrected
  the necessity/uniqueness docstrings and ported the def-coverage gate to `basen`.
  Do not reopen it; read its archived `tasks.md` as history.
- `codec-audit-round-three` — **archived** 2026-11-06 as
  `openspec/changes/archive/2026-11-06-codec-audit-round-three/` (56/56 tasks). It
  came from the third audit (three read-only reviewers; reports in `/tmp/r3-*.md`):
  §1 made law coverage structural, §2 fixed prose. The pre-archive scenario diff found
  **no live scenario dropped** (every MODIFIED requirement was a strict superset or
  identical) and `codec/law-coverage` was created with its `## Purpose` carried
  across. Do not reopen it; read its archived `tasks.md` as history.
- A **round-four audit** (three read-only reviewers, 2026-11-05; `/tmp/r4-*.md`) ran
  on top of that and its findings are **applied and pushed** — see the archived
  ledger's "Round-four audit" section in
  `openspec/changes/archive/2026-11-06-codec-audit-round-three/tasks.md` for what was
  fixed, what was refuted, and what is open.
  Its two structural additions are worth knowing before touching a gate: both
  `Axioms.lean` headers are now **asserted** by a `headerNumbers` `run_cmd` (a stale
  count is a build failure), and the template finally enforces `warningAsError`.
  Round three then went further: codec's `Axioms.lean` gained a **third** check
  (definition coverage, §1.8) and its footprint _distribution_ table became
  **generated** by `scripts/gen-axioms.lean` (§1.9) — so in codec the counts are
  asserted and the distribution is emitted, and the two must not be confused when
  updating the header.
- `codec-audit-round-two` — **archived** 2026-11-05 as
  `openspec/changes/archive/2026-11-05-codec-audit-round-two/` (42/42 tasks, all
  gates green, three spec deltas synced and verified). Do not reopen it; read its
  archived `tasks.md` as history.

### How `lean-basen` closed (history — the archived ledger has the detail)

§6.1 (proof gate), §6.2 (base64 `Zh==`/`Zm9=` whole-input rejection) and §6.3b
(base32 `MZ======`) all landed and gated, and the two post-audit items closed:
**§6.4** closed the gate's coverage of the then-current theorem set (91/404 ->
all of it; the count has moved since — read `../lean-basen/Axioms.lean`'s header,
not this file), and **§6.5** removed
every `set_option linter.… false` rather than deferring it. **§6.10** closed:
the ecosystem is on Lean 4.35.0. The `lean-toolchain` pins
now match what builds (`v4.35.0`), the lockfiles are nixpkgs `1d06008`
(2026-11-03), and `basen`'s `codec` pin was bumped in the same change — **read `basen`'s `flake.lock`, never a SHA here**. The bump cost **one line**
in `Codec/Packed.lean` — `basen` needed no source changes — because the
toolchain itself was a cache substitution. Two traps from that bump:

- **A single law was toolchain-dependent, and is now simply shorter.**
  `Codec/Packed.lean`'s `decodeFullArraySearch_cons`: 4.35.0 closes the goal at
  the `conv`+`rw` that 4.34.1 left open, so the old `simp only`/`split`/
  `injection` tail became dead. The provenance is worth knowing because the
  naive fixes were _wrong_: plain deletion is green on 4.35.0 but **red on
  4.34.1**, and `try`-wrapping fails the other way. While both toolchains were
  supported it carried a `first | (tail) | skip` guard; now that the ecosystem
  is pinned to 4.35.0 the guard is gone and the proof is **one line**. Verified
  non-vacuous by mutating an arm of the statement (it then fails with
  `unsolved goals`) — do that check whenever a proof collapses to one tactic.
- **A `lake build` segfault after a bump means stale build state.** Right after
  the bump, `lake build bench` aborted with `unsupported IRType` (exit 139);
  `rm -rf .lake` and the same command is green. So before diagnosing a crash as
  a toolchain or lakefile problem, clean the build dir.

**The one scoping lesson worth keeping, because it cost sessions.** §6.2 was for
a month recorded as "repeatedly blocked on `Suffix`/`splice` index bookkeeping
in the `blocks = []` branch" — and that was **wrong**. Measured: for the 4-byte
`Zh==` input, `decodeRepeat b64BlockElem …` yields **one** decomposition,
`blocks = []`, `t.remaining = 4`, because a base64 full block consumes exactly 4
bytes and a 4-byte input cannot populate `blocks` at all. There was no `cons`
branch to kill and no `splice` work; the `ZgAAAA`-shaped difficulty belonged to
that 8-byte input. The landed proof keeps a two-line `omega` for the `cons`
branch anyway — it must not depend on a `#eval` about one literal — and it
closed in one session.

### Where the work is going (a pointer, not a ledger)

The roadmap **lives in `openspec/`**. Five audit rounds have landed and each one found
a different layer, which is worth holding in mind because each next round confirms the
pattern: round one the gate's _existence_, round two the gate's _mechanism_, round three
the gate's _universe_ (theorems, not definitions), round four the universe's
_completeness_ (definitions, and one refuted predicate claim), round five the
universe's **filter** — the classifier that decides what enters it had no audit, so it
was silently removing `Iso.prod` from the check.

The lesson that generalises: **a gate is only as strong as its narrowest unaudited
step.** Every round so far has closed the step the previous round's fix introduced. When
you add a check, ask what removes things from _its_ input, and whether that removal is
recorded.

The next **format port** (another `lean-*` repo) is still an owner decision; this
file does not guess it. When one is chosen, author it as a new change under
`openspec/changes/` — the archived `lean-basen` ledger is the model for shape, not
a template to resume.

### Traps that have actually cost sessions here

- **`List.range (n + 1)` starts at `0`, not `1`, and reading it as `1 .. n` produced a
  FALSE premise in three documents at once.** `manyUpTo n p` is
  `choice ((List.range (n + 1)).map (fun k => count k p))`, so `count 0 p` is a member at
  **every** `n`; `count 0 p` decodes the empty list **in place**, so
  `ConsumesByte (manyUpTo n p)` is false at every `n` and **no** bound repairs it. A spec
  scenario, a design decision and a task all said "false at `n = 0`, true for `1 ≤ n`"
  and asked for a witness carrying that hypothesis — and proving it at any `n` would have
  made the build derive `False`. Found 2026-11-29 by **attempting the proof the plan
  asked for**, which is the argument for implementing before re-reading the design. The
  general rule: **when a plan hands you a hypothesis, check the hypothesis is not the
  thing that is wrong.**

- **`omega` is not broken; a tactic refusing a FALSE goal is a tactic working.** A session
  burned hours on "`omega` cannot handle `<` on `Nat`", from goals like
  `example (n : Nat) (h : (0:Nat) < n + 1) : False := by omega`. That goal is **false** —
  `0 < n + 1` holds for every `n` — and `omega` correctly refused it;
  `example (n : Nat) : (0:Nat) < n + 1 := by omega` passes. **If a tactic refuses, check
  the goal's truth value before checking the tactic.** The same session then reported a
  theorem as "proved and compiling" that had been lost in an edit: **`grep` for a
  declaration before claiming it exists**, never reason from a scratch file you remember.

- **A gate's projection classifier reads the body's HEAD, so it mis-reads a structural
  recursion written to the equation compiler.** A theorem spelled
  `∀ (ps : List _), … | [], _ => … | p :: ps, h => …` elaborates to a body rooted at
  `List.brecOn`, which `isBareProj` took for a projection constant — so the arm demanded
  the theorem be **allowlisted**, i.e. removed from the gated universe. Two lessons:
  **write such theorems with `by induction`** (a body the classifier reads correctly, and
  no gate change needed), and **when an arm fires on a new declaration, decide whether
  the arm or the classification is wrong** — here the arm was right to fire and the
  classification was wrong. `CodecAxioms.isValueRecursion` states the exclusion; measured,
  it hides **0 of 14** real projections.

- **Removing a `bvar`/`fvar` leaf from a projection predicate looks correct and is
  refuted by the validity arm.** `isProjOfHyp` admits bare `bvar`/`fvar` leaves; they look
  like they would admit `fun x => x` (which `isProjConst` already rejects), but what they
  actually admit is the **selection** `fun hal => hal.1`. Dropping them cost five
  declarations their classification in one build: `CandAligned_fst`, `CandAligned_at`,
  `packedCands_mem`, `Iso.apply_eq_some_of_unapply`, `Iso.unapply_eq_some_of_apply`.
  **Every gate predicate has a two-sided arm for a reason — mutate it and let both arms
  speak before changing it.**

- **A "total fallback = the input" is the natural total endofunction and it can be
  semantically wrong.** `normF b ds := (trimFor b ds).getD ds` reads as the obvious way to
  totalise an `Option`-returning normaliser, and it makes **`[]` a fixed point** while
  `trimFor b [] = none` (the empty input names no number, D4) and `toNat b [] = some 0` (a
  by-product of the fold's base case). The `Iso` law's backward direction then demands
  `[] = ofNat b 0 = "0"`, which is false. Measured 2026-11-15 in `basen-radix`: **the fix
  is to make the fallback a canonical value the codomain actually contains**
  (`ofNat b 0`), which is what makes every fixed point a numeral
  (`fixed_is_numeral`). The general question: _if a fixed point of `norm` were the raw
  fallback, would it still be in the image of `apply`?_ If not, the fallback is wrong.

- **"`x.head? ≠ some 0`" does not exclude `x = []`** — `[]`'s head is `none`, which
  _satisfies_ it. A lemma whose empty case needs to be ruled out by a non-zero-head
  hypothesis must carry `x ≠ []` **separately**. Cost a session-half of failed attempts in
  `basen-radix` 2.2b′ because every route to closing the empty branch from `hne` alone is
  doomed: `none ≠ some 0` is a **true** statement and carries no contradiction.

- **`if_true`/`if_false` are deprecated in Lean 4.35.0** — the spellings are
  `ite_true`/`ite_false`. And `have := (inWin_eq_true hw).1` **loses the upper bound**, so
  every `omega` goal shaped `N + (c - N)` fails on it; keep the pair
  (`have hw := inWin_eq_true hw`). Both cost compile cycles in `basen-radix` 2.2b.

- **A digit-window proof closes per arm at a LITERAL radix, not generically.**
  `digitVal`'s `if`-chain does not reduce under `split`/`simp` at a variable radix — but a
  **literal** radix makes `unfold digitVal; simp` collapse it to one `inWin` test, after
  which `ite_eq_left`/`ite_eq_right` + the two window bounds + `omega` close the arm. The
  final step is `UInt8.toNat.inj` with `byteOfDigit_toNat_eq` (in range, so **no** `% 256`).
  Restating each arm as one `hbody` equation is what removes the need for `split` entirely;
  an earlier plan expected `split` to work and it does not.

- **`codec`'s spec lives here; `basen`'s spec lives here too, but `basen`'s code does not.**
  `../lean-basen` has **no `openspec/` directory** — `ls openspec` there fails. So a `basen`
  change's _planning artifacts and spec delta_ belong in **this** repo while its _edits_
  belong in that one, and the two are **separate git repositories with separate histories**.
  A session that commits one and not the other leaves a half-landed change, and a session
  that runs `openspec` in `../lean-basen` gets "no project" rather than a useful error.
  Measured 2026-11-13 while authoring `basen-radix`; the split is deliberate (one spec for
  the ecosystem, one code repo per package), not an oversight.
- **A new `BaseN/*.lean` that is not imported by `BaseN.lean` is never compiled**, so its
  laws exist as source text and reach no gate. `lake build`'s job count is the tell: it must
  **rise** when a module is added. This is the same "a check that reports nothing" shape as
  the gate arms — an unbuilt module and a module with no theorems look identical.

- **A name-based classifier is the gate's weakest step, and it fails _silently by
  construction_.** `isDerivedDefName` drops a `def` by its last name component; the name
  then leaves the universe, so the coverage check cannot report it — a dropped `def` and
  a `def` that was never written are indistinguishable to the check. Round six measured
  it already dropping `Iso.prod`, the paper's own `×`, out of a green gate. The theorem
  side solved this with `partition` (every dropped name needs a reasoned allowlist
  entry); the def side had nothing until `round-five` §1 added
  `derivedDefDeclinationAudit` + `derivedDefPatternAudit`.

  **The question is now a build precondition, not a thing to remember.** "What removes
  things from this check's input, and is that removal recorded?" used to be advice a
  reviewer had to recall; since `codec-gate-denominators` it is the rule every arm is
  written against and every arm is checked by — see **"Adding a gate arm"** below. Read
  that section before writing a `run_cmd`; read this bullet for why it exists.

  **The trap is the pattern, not any one instance** — it fired **fourteen** times across
  rounds five to ten: a name list, a prefix filter, a `(…).length` sink, an attribution
  rule, an un-decomposed `skipped`, a predicate matching `Expr.proj` where Lean emits
  `And.left`, two copies of one predicate, and a guard testing the wrong variable. The
  full tabulation is in `openspec/changes/codec-gate-denominators/proposal.md`; read it
  before concluding a check is sound. The four instances `codec-gate-denominators` itself
  closed are in that change's `tasks.md` §1 and §3.

- **A `Prop`-valued structure field is not a law.** `Iso.law`, `Normal.fixed`,
  `Normalizer.idem` are projections (`fun … => self.1`), and gating them measures the
  structure's shape. `round-five` §2.2 moved all three into the allowlist group whose
  reason already covered them (`propProjections`), because the file had been gating
  three of the six and allowlisting the other three. The same file allowlists
  `MeasureDecreases.dec` and friends for
  exactly that reason, so the taxonomy has to be applied uniformly — if you find one
  field gated and its twin allowlisted, that is a defect, not a judgement call.

- **`#print axioms` reporting _no axioms_ does not mean "restatement".** It is neither
  necessary nor sufficient: `decodeWholeOneBytes_eq` _is_ an identity and reports
  `[propext, Quot.sound]`, while the three Layer-2 `*_spec`s report no axioms and are
  load-bearing referents for the C contract. To test for a restatement, `#print` the
  body. (Round six deleted the diagnostic that claimed otherwise.)

- **A completeness claim must come from an environment walk, never `grep '^def'`.**
  `grep` misses multi-line signatures (`Iso.prod`, `Iso.ofTotal`) and cannot see through
  an alias, and the sentence built on it then reads as an enumeration it is not. Two of
  round six's MUSTs are exactly this (`[S1]`'s "exactly two others", `[S3]`'s "every
  `Codec` value is one of these fifteen").

- **Never subtract two committed performance figures from different sessions.** This
  project has recorded **three** successive defects of that shape. `README` derived
  "~25 ns/step" from `52.4 − 27.4` where `52.4` appeared nowhere else in the document
  and the adjacent table gave 26.4/23.6 — three bullets below a sentence forbidding
  precisely that subtraction. Quote the table, name the run.

- **`Suffix`/`splice` bookkeeping is _not_ where §6.2 died — check the input
  length before reaching for it.** The old version of this bullet asserted six
  sessions were lost to `splice` in the `blocks = []` branch. Measured
  2026-11-05, that branch is **trivial** for the actual 4-byte `Zh==` input
  (`decodeRepeat` returns exactly one decomposition, `blocks = []`), because a
  full base64 block is 4 bytes. Reach for `Suffix`/`splice` API reading only if
  a `#eval` of the decomposition shows a non-empty `blocks`; do not assume it.
- **`decodeFull` is not `decodeFullB64`.** The fixed-width bases use the `Run`
  combinator (unfolds with `WellFounded.fix_eq` + `decodeFullStep.eq_def` +
  `simp`); the padded bases use a `filterMap` composition that same recipe gets
  **stuck** on. Use `cases h : decodeFullB64 s` + `decodeFullB64_some` instead —
  the library never unfolds that recursion, and none of its own rejection
  theorems do either.
- **A §3.5 pad-bit rejection is a `decide`, not an induction** — but the recipe
  does **not** transfer verbatim between bases. For base32,
  `b32BlockDecodeLenient` matches an **8-binder** list, and both `split` (its
  internal simp) and `simp_all` blow the simp step limit; `unfold … ; decide` on
  the whole closed goal is what works. Base64's 4-binder version does close with
  `split` + `decide`. See §6.3b's note in the ledger.
- **A base32 twin transfers the proof _shape_, never the constants.** Base64's
  `Zh==` needs `b64BlockUnapply [0x66] = some Zg==`; base32's `MZ======` needs
  `MY======`, because the two bases pad at different widths. Re-`#eval` every
  literal before writing the proof — `decide` will catch it, but only if you let
  it.
- **`../lean-basen` pins `codec` through `flake.lock`.** If it predates something
  this repo added, the fix is a targeted `nix flake update codec` + `lake update
codec` — a `bad import` means a stale pin, never a wrong import.
- **`huniq` is a hypothesis by design for any codec other than `Codec.byte`**
  (`Codec.huniq_not_derivable` machine-checks that it does not follow from
  unambiguity + productivity). Do not reopen it as unfinished work.

### Traps specific to the current ledger (round three)

These cost time _this_ session and are the ones §1/§2 will run into. Read them
before starting §1.

- **The `Classical.choice` leak in §1.2 is the trap to carry into §1.5+ — carry a
  `Nat` equation into an induction and a proof _compiles clean and leaks_.**
  Proving `Rel (count k p) xs s ↔ xs.length = k ∧ …` by induction on `k` with
  `xs.length = k` in context makes every `cases xs` a dependent match; the result is
  `[propext, Classical.choice, Quot.sound]` with **no compiler error**, only
  `#print axioms` shows it. Bisected: every ingredient was `[propext]`-only alone and
  the leak appeared only when the recursive call carried the equation. **The fix:
  recurse on the _list_ and let the length be `xs.length` derived from the term**
  (`relRepeatToCount`). Applies to every `count`/length-shaped law still to come.
- **Never let `simp`/`simpa` discharge a dependent `Fin`/`Array`/`List` index bound —
  it leaks `Classical.choice`.** Proven this round: the same pointwise transport of
  `arrayToBytes (bytesToArray s)` is `[propext, Classical.choice, Quot.sound]` with
  `by simpa using hi` and `[propext, Quot.sound]` with the bound written as
  `Nat.lt_of_lt_of_eq i.isLt (bytesToArray_size s)`. It compiles clean either way, so
  only `#print axioms` catches it. Also: `Array.getElem_mk` and
  `Array.getElem_eq_getElem_toList` **do not exist** in 4.35.0 — the bridge is
  `Array.getElem_toList` then `List.getElem_ofFn`.
- **A rewrite under a dependent `decode d h (size) (cast …)` argument is not a `rw`,
  a `subst` or a `generalize`.** All three fail (motive-does-not-typecheck /
  dependent-elimination / occurrence-not-captured). Prove a helper with **abstract**
  arguments instead — `(k : Nat) (hk : k = n) (a : Bytes k) (ha : a = cast …
hk.symm s)` — and `subst hk; subst ha`.
- **A `simp only` set that does not fire leaves `sorryAx`, not an error.** For
  `seqRight`'s composite `Iso`, `Option.some.injEq` does not match the
  `(some (y,u)).bind … = some x` shape, and an attempt that dropped the `simp`
  entirely still compiled. `injection … with h; subst h` is what closes it.
  `seqLeft`'s shape _is_ `simp`-dischargeable, so the recipe does not transfer
  between the two halves of the same family. Always `#print axioms` a new law family.
- **`unfold <def>` does not reduce a `match`-`def` at a variable argument.**
  `count` (matches on `n`) and `relRepeat` (matches on the list) both stay opaque, so
  `Rel_iso`/`Rel_seq`/`relRepeat_cons` cannot fire. State the recursion equation as
  its own `rfl` lemma (`count_succ`) or `cases` on the matched argument first.
- **A gate whose _prose_ quotes counts needs the counts asserted, or the prose rots
  while the gate stays green.** Both `Axioms.lean` files had a header table that was
  stale by a full regeneration (`292` vs `310` in codec; `446 / 437 / 9` vs
  `483 / 437 / 46` in basen — the `9` was a genuine authoring error, not drift),
  because `partition`/`gateCoverage` compare set _membership_ and never read prose.
  Both files now carry a `headerNumbers` `run_cmd` asserting the table's numbers and
  their sum. **When you regenerate, the header check fires — update the table and the
  `expected*` constants together.** Do not weaken it to a `logInfo`.

  **Several sets of "basen's numbers" have floated around the ecosystem; only the
  gate is current — do not grep for them, read the gate output.** The history above is
  `446 / 437 / 9`; round four found the prose paragraph still saying `440 / 437 / 483`
  and **fixed it by computing it** — `headerNumbers` now derives the `BaseN` pin count,
  asserts the three `Codec.*` pin names exist, and asserts the total, so the paragraph
  cannot rot behind a green table again. As of `round-six`'s archive the gate prints
  `490 = 444 + 46` theorems with `447 = 444 BaseN + 3 Codec` pins, `137 = 122 + 15`
  defs, and a footprint distribution of `381 + 48 + 15 = 444` that is itself
  asserted (it had rotted to `377 / 48 / 15 = 440` behind a green table).
  **Quote the gate, never a number written in a file.**

  **And in `lean-codec` that sentence is now a check, not advice** (`codec-drift-closure`
  §2.2/§2.4). `README.md`'s block of gate output is **generated** by
  `scripts/gen-readme-gate.sh` and `checks.gate-lines` fails the build if it disagrees
  with a fresh build; the README's two stated value counts are **asserted** by
  `scripts/count-values.lean` under `checks.values`. Both exist because the prose had
  already gone stale: the README block was **3 of 14 lines** out of date at the start of
  that change, while the gate it quotes stayed green. So: if you need a gate number, run
  the gate; if a document must state one, generate it through a script and a check, or
  delete it in favour of a pointer.

- **The gate catches your own new laws, by design — regenerate, do not investigate.**
  Every law added in §1 fails `lake build` with `not pinned by this gate` until
  `scripts/gen-axioms.lean` is run. That is §1.1 doing its job, not a regression.
- **A `def` with no law used to be invisible to every gate — §1.8 closed that, but
  only as a _mention proxy_.** `Axioms.lean`'s theorem partition is `thmInfo` only,
  so a public `def` was in neither `gatedNames` nor `generatedAuxAllowlist` — not
  "un-gated", _outside the partition_ — which is why `btake`, `maybe`, `manyUpTo`,
  `seqRight`, `seqLeft`, `between` shipped with zero theorems while the gate was
  green. There is now a third `run_cmd` requiring every public `def` to be mentioned
  by some gated theorem's **type** or listed in `definitionSurfaceAllowlist` with a
  reason, and the header asserts the counts (`140 = 115 + 25`). Read it as the proxy
  it is: it cannot be satisfied by _silence_, and it **can** be satisfied vacuously.
  When you add a `def`, still grep for a theorem mentioning it before believing the
  law is worth having.
- **"Free theorem" claims used to live in `Codec/Combinators.lean` and were false at a
  variable `n`; §1.7 rewrote them.** The docstring claimed the derived combinators'
  characterizations were definitional consequences and that
  `decode_spec`/`bidir`/`roundtrip` "hold unconditionally via `Codec.Sound`". Those
  three are **structural inductions on the `Codec` value** and `count n p` is
  `iso` of `seq p (count (n-1) p)`, so the case cannot close — no such law exists for
  any of the eight derived values, and that is a fact about the derivation's shape,
  not a backlog item. Do not reintroduce the claim.
- **`List.ofFn` equality is not `rfl` across two different functions.** In the
  base32 §3.5 work, `List.ofFn sb₁ = List.ofFn s₀` needed `congr 1; funext i;
exact hsb_eq i.1 i.2`. `cases`/`decide` on the whole goal also works when the
  inputs are literals.
- **`Iso` projections of structure fields defeat `unfold`/`split`.** A structure
  literal's `.apply` does not reduce under `split`; use
  `simp only [<the def>] at h` to expose it first. This is why the `Unambiguous`
  counterexample proofs use `simp only [uniqSeqBo, uniqSeqBt, Rel_alt, Rel_pure,
Rel_iso] at hx hy` rather than unfolding.
- **A `have := …` whose name collides with a definition shadows it.** `have := h …`
  named it `this`; naming it `RelAligned` or `hcon` collided. Use a name that is
  not a declaration.
- **Do not trust a reviewer's arithmetic without re-deriving it.** Round three
  reported `Axioms.lean`'s footprint table as wrong (197 vs 195); re-derived it was
  correct — their parser truncated at the `?` in `attach_getElem?_corr`. Design D1
  records this. A refuted finding is a result; relaying it unverified is the defect.
- **`native_decide` is banned for laws and does not appear anywhere in this repo.**
  Measured at `codec-gate-denominators`:
  `grep -c native_decide Bench.lean` → **0**, `grep -c native_decide Axioms.lean` → **1**
  (the prose line announcing the ban at `Axioms.lean:12`), and `grep -rln` over `*.lean`
  returns **`Axioms.lean` only**. So the token exists in exactly one file and in exactly
  zero proofs — `Bench.lean`'s checks are `example`s closed by `rfl`. An earlier revision
  of this bullet said it was "fine in the bench" and "appears only in `Bench.lean`", both
  false; `codec-audit-round-eight` corrected them, and this change re-measured rather than
  trusting that correction. Never introduce it into `Codec/`.

  (`codec-gate-denominators` task 4.4 was authored believing this bullet still said the
  token appears in `Bench.lean`. It did not — the correction had already landed. The
  measurement above is recorded so the next reader does not have to re-derive whether the
  task or the file was stale: **the task was**, and it is answered rather than closed
  unexamined.)

### Rules about this file

- **Direction lives in exactly two places: this file and `openspec/`.** No
  `HANDOFF.md`, no `NOTES.md`, no scratch tree. `openspec/lean-notes.md` is
  _lessons, not direction_ (the project half of the global `lean` skill); if an
  entry there reads like a task list, move it to the ledger.
- **History is not direction.** What landed, when, and what was measured belongs
  in the change's `tasks.md` and `CHANGELOG.md` — including archived changes,
  whose own `tasks.md` under `openspec/changes/archive/` is the reference. Do not
  re-teach landed work here.
- **Archive hazard.** A MODIFIED block **replaces** the live requirement wholesale,
  so any live scenario the delta does not restate is dropped at sync time. Two
  changes modifying the same requirement must archive dependency-first, with the
  order recorded in the later change's `tasks.md`. This has already fired twice:
  `lean-basen` / "The `basen` bases are `Codec` values", and
  `codec-audit-round-two` / `codec-audit-round-three` both rewriting
  `codec/axiom-gate`'s partition requirement. **Check the live spec's scenario
  count against the delta's before syncing** — `openspec validate` will not always
  catch a narrowed set, and round three authored its delta against the pre-sync
  text.

### Ecosystem shape (stable, not status)

Each verified format/protocol is its own git repo, initialized from
`lean-nix-flake-template`, prefix-dropped internally (`lean-basen` → `basen`/
`BaseN`; `lean-vbin` → `vbin`; …), depending on `codec` **by flake input +
`require codec from git` injection — never vendored**, and inheriting the
single-`Bytes n`-substrate and `[propext, Quot.sound]`-only discipline.

**Toolchain: all four Lean 4 repos are on 4.35.0** (2026-11-05):
`lean-codec`, `lean-basen`, `lean-nix-flake-template` and `../workflow` each pin
`lean-toolchain` `v4.35.0` and nixpkgs `1d06008`. Keep them in step —
`lean-basen` fetches `codec` by rev, so a `codec` bump means
`nix flake update codec` + `lake update codec` there.

**`../workflow` was the one exception and no longer is.** It used to pin a
`cauli/lean4` fork (`62b6a229`) with "Do NOT move this pin", because it was
compiling the kernel to WASM and needed emitted C to match a prebuilt link kit.
**That WASM path never worked and was removed 2026-11-05** — the link-kit
archives are `-m32` cross-compiled while the emitted `Kernel.c` is not (OOB crash
inside `l_Lean_Json_parse`), and rebuilding Lean to wasm32 to match hit an
`emscripten`/`lld-22` wall. The fork input and both packages that served it are
gone; it now uses nixpkgs `lean4` like everything else. **Do not reintroduce a
fork pin** without evidence the link kit is regenerated at a matching sha.

Two traps from the 4.35.0 bump: `lean-toolchain` is **inert** in these repos
(nothing reads it — check `lake build -v`), and a `lake build` segfault right
after a bump means stale `.lake` artifacts, so `rm -rf .lake` before diagnosing.

In `../lean-basen`, `codec` is a flake input threaded into `default.nix`, which
rewrites `require codec from git …` → a local `require codec from "./codec-src"`
path dependency, so the sandboxed `lake build` needs no network. (`lean-codec` is
public, so the `github:` input fetches anonymously — no token, no `--impure`.)

## Adding a gate arm

**Read this before you write a `run_cmd` in `Axioms.lean`.** Ten review rounds produced
zero soundness defects and **fourteen** instances of one defect class: _a check whose
input has a filter that nothing audits_. Each was fixed individually; the class survived
because no rule governed how a new arm is written. `codec-gate-denominators` makes this
the rule.

Every diagnostic arm **SHALL** report two quantities:

1. **denominator** — the universe its claim is about, and
2. **removals** — what it took out of that universe, **decomposed by cause**.

Both **SHALL be asserted** (`throwError` / an `expected*` constant), not merely `logInfo`'d.
A printed number rots silently; an asserted one fails the build. If a number must stay
printed-only, say so wherever the gate enumerates its own numbers.

**Why decomposed and not just counted.** Instance 14 was `skipped = 8`: the denominator
was present (`146 + 8 = 154`), but one total summed a survey paragraph with a claim that
had **no resolvable owner** — and the two claims carrying `decodeFull_spec`'s hypothesis
chain were in the second bucket. A single total cannot show that.

**Mutation-test the new assert before you commit.** Narrow the walk, widen a filter, or
add a name to the list you are guarding, and confirm the build fails _naming it_. A new
check that has not been mutated is not a check.

**And when you enumerate call sites, declarations or claim sites in prose — in a task, a
comment, or a docstring — get the count from a command and quote its output.** A short
list is a completeness claim that fails silently. Round nine's own enumeration of
`benchBurst` call sites was short by two.

### The third number: a vocabulary is a filter too

**A matcher's vocabulary is an input filter, and it SHALL be audited like any other.**
`codec-gate-denominators` installed the two-number rule for _filters_; round nine's
task 5.3a found the case it does not cover.

`CodecAxioms.footprintClaimPhrases` decides which docstring segments are footprint claims.
It recognised `` `[propext, Quot.sound]`-only `` but **not** `` `[propext, Quot.sound]` ``
without the suffix — so `Codec.blitBytes_spec`'s claim never became a claim site **at all**.
It was not checked, not skipped, and not out of scope: it did not exist. Measured, that
hole is **22 of 159** `thmInfo` docstrings containing a backticked axiom-list literal, and
the blind set includes `Codec.Bytes.ext_iff` and `Codec.findByte_spec` — both believed
audited.

So an arm whose input is selected by **matching against a list of spellings, patterns or
prefixes** SHALL report a **third** quantity:

3. **the denominator of the matcher itself** — how many items match a deliberately
   _broader_, independently-written predicate (for the footprint arm: "contains a
   backticked axiom-list literal"), against which the recognised count is reconciled.

The broader predicate must not be defined in terms of the list it audits, or the check
answers itself. Two counts that reconcile are the only evidence the vocabulary is
**complete** rather than merely **un-narrowed** — a list can be audited against shrinkage
and still be far too short, which is exactly what happened here for a whole round.

Mutation-test this too: delete one spelling and confirm the reconciliation fails naming it.

### A claim about the tree is a check too — and it is the one nobody audits

The fourteen instances above are all _code_. Round nine's review found a **fifteenth
class, one layer out**: a **sentence** that describes how a check works is a claim, and
nothing verified it. Five of round nine's six final findings were this shape.

**The rule, in two halves.**

1. **A number a reader cannot re-derive from a command will be wrong within one change.**
   Generate it, assert it, or delete it in favour of a pointer. A _quotation_ of an
   assertable output (the gate's own log lines, reproduced in a README) is a number, and
   round nine's went stale **six of ten values** in one commit while the gate it quoted
   stayed green. `codec-drift-closure` Group B exists to close this.
2. **A sentence that states a method — a scope, an ordering, a comparison, a path — is a
   claim about code.** Make it assertable or delete it. Two traps, both measured here:
   - **A scope word is only as good as its path.** "`grep -rn Normalizer Codec/` finds
     none" was false: `Bench.lean:61` constructs one, and `Codec/` is not the repo. Same
     shape in the census comment that claimed an `opaque` in `Codec.Bench` was "therefore
     walked" — `Axioms.lean` imports `Codec`, never `Bench`.
   - **Assert the effect, not the rule.** "Ordered longest-match-first" is a rule that was
     _false of the correct list_ (a strict length monotonicity fails on it). What is true
     and sufficient is the effect: a segment containing exactly phrase _p_ classifies to
     _p_'s label. That assertion catches a reorder; the rule assertion would have rejected
     the right list.

**And the meta-lesson, which is why this file keeps a lessons section at all: a fix is the
most likely source of the next drift.** Round nine's five review passes each found defects
in the previous pass's fixes, and **three were introduced by the fix for the previous
defect**. Mutation-testing an arm is not optional, and neither is re-reading the sentence
you wrote about it in the same commit.

### A reader arm: "missing" must be a failure, and the matcher must be adjacent

`docs-truth-closure` closed the class this file had described but not fixed: **a count in
a document that nothing reads.** `codec`'s `headerNumbers` asserted constants and read no
file (`grep -c 'IO.FS.readFile' Axioms.lean` → `0`), so its "Current state" table said
`427 = 345 + 82` against an environment of `447 = 365` for a whole change; `basen`'s read
its prose but asserted no block count. Each repo had the half the other lacked.

Two rules came out of it, and both are cheap to apply:

- **A figure the arm cannot find is a build failure, not a skip.** A `String.splitOn` that
  matches nothing returns `[]`, and a loop over `[]` compares nothing and passes. Every
  extraction helper returns `Option` and every call site treats `none` as `throwError`.
  This is round nine's `blind` vocabulary hole in a new dress: an arm whose vocabulary
  silently does not match its document reads exactly like a green one.
- **Match the figure _adjacent_ to its label, not "the nearest `**N**`".** The first
  version of `figBefore` took the nearest bolded number before a marker, so on a
  deliberately deleted figure it reached **across a table boundary** to a neighbouring
  row's `**0**` and reported "the prose says 0, the environment has 447". Both are
  failures, but the second message does not say _the figure is gone_, and a matcher that
  can wander is a vocabulary that can match the wrong thing. Requiring the marker to
  follow the `**N**` **exactly** is what makes "deleted" mean "not found" — and only the
  mutation test (delete the figure, confirm the build says it could not find it) finds
  the difference.

### The padded range: the specific way a measurement claim goes wrong

Four times in one session, a range was written by taking one run's value and widening it
until it covered a second run's — **each time while fixing the previous occurrence**. A
range must contain its own derivation's endpoints, or it is not a range, it is two numbers
with a dash between them.

| written            | why it is wrong                                                  |
| ------------------ | ---------------------------------------------------------------- |
| `~20–22×`          | excludes run 2's own quotient `19.58`                            |
| `~19.6–22.0×`      | excludes **both** endpoints (`19.578`, `21.96`)                  |
| `~2.6–3.0 ns/step` | contains none of the committed cells `2.50 / 2.61 / 2.57 / 2.46` |
| `26.97–28.56`      | not a cell of any table; `28.56` excludes a committed `28.70`    |

**The procedure that catches it:** derive the interval **twice** — once from the medians
(what this repo quotes) and once from the full cell range — and say in the sentence which
one you are quoting. If those two disagree about which values are inside, the sentence is
not finished.

**`codec-drift-closure` added the third form, and it is the one that survives a code
review:** a range, a table or an **enumeration** whose parts do not sum to its stated
total. The author wants a total, so the parts are chosen to reach it. Met three times in
that change, twice in its own `tasks.md`:

| written                                                               | why it is wrong                                                                              |
| --------------------------------------------------------------------- | -------------------------------------------------------------------------------------------- |
| `447 + 1 + 3 + 10` presented as a classification of 461 matched lines | the rows were picked to sum to 461, and 447 of them had never been read                      |
| `13 + 4 + 2 = 19` (round six)                                         | a **correct total with wrong parts**; only the sum was wrong                                 |
| a historical triple with no run behind it                             | `git log -S` finds the commit that _wrote the sentence_, not a run that produced the numbers |

**The rule:** when you write a table, print the sum **and** the denominator next to each
other and check they are the same number. When a count is historical, quote the lesson and
leave the figure to git history — a number nobody can re-derive reads as measured and is
not, which is worse than an absent number.

**And the fourth form, new here: the pointer whose stated method does not reach its
target.** `grep 'recorded at each law'` matches only the README paragraph that told you to
run it, so the reader loops. Before writing "see `X`" or "grep `Y`", **run it** — the
check is one command and the failure mode is a reader who concludes the claim was false
when only the directions were.

## Verification recipe

Every command below names **its own repository**. They are different flakes with
different `checks` sets — never run one tree's recipe in the other.

### In `lean-codec` (this repo)

```bash
nix develop --command lake build            # runs the gate; FAILS on `sorry`
nix develop --command lake build bench      # the bench lane (links ByteSlice.c + CRef.c)
nix develop --command openspec validate --all   # after ANY spec or task edit
nix build .#checks.aarch64-darwin.formatting   # THE markdown/nix format gate
nix build .#checks.aarch64-darwin.bench        # builds AND runs the bench (§1.9)
nix build .#checks.aarch64-darwin.gate-lines   # README's quoted gate block vs a fresh build
nix build .#checks.aarch64-darwin.values       # README's stated value counts, re-derived
nix build .#checks.aarch64-darwin.reviews      # reviewer ids reconcile both directions
nix build .#checks.aarch64-darwin.mirror       # gen-axioms.lean's mirrors are not drifted
nix build .#checks.aarch64-darwin.weaknesses    # the [Wn] census: 7 once, grouped 3/2/2
```

**`gate-lines` and `values` are the two `codec-drift-closure` added, and they exist because
the prose in this repo has already gone stale while every gate stayed green.** If you move
an asserted count, `gate-lines` fails and the fix is
`nix develop --command scripts/gen-readme-gate.sh --write` — _regenerate_, never hand-edit
the block. The build is canonical; a hand-written quotation of an asserted output is what
went 3-of-14 wrong.

**`nix fmt` is not the format gate here — `checks.…formatting` is.** `nix fmt` in this
dev shell has no `prettier`, so it formats `*.nix` only and prints "0 changed" for
markdown it never touched; every "`nix fmt` clean" in this file's history and in the
archives covered Lean and Nix and **not markdown**. Use the flake formatter, which is
treefmt with the sandboxed prettier: it **caches per tree** (pass `--clear-cache`
after an out-of-band edit) and it reads the **git tree**, so an uncommitted fix cannot
turn it green. `codec-audit-round-eight` lost a build cycle to this and found a
pre-existing red with it (`185eebd`).

`openspec` above needs **this** repo's `openspec/` root; `nix flake check` is
likewise a **per-repo** command (this flake's `checks` are
`formatting`/`lean`/`openspec`, which `../lean-basen` does not have) — never
"run it once for the ecosystem".

**`lake build` enforces zero-`sorry`.** `lakefile.lean`'s `codec` lib carries
`moreLeanArgs := #["-DwarningAsError=true"]`, so `sorry`'s
`declaration uses 'sorry'` warning becomes an **error** and the build exits
non-zero naming the declaration. `default.nix`'s `check` runs that same build, so
`nix build '.#checks.…'` is the gate, not an observation. Verified load-bearing:
stubbing `Codec.roundtrip` to `sorry` fails the build with
`error: Codec/Sound.lean:441:8: declaration uses \`sorry\``.

Because the flag is on the _library_ rather than on one consumer, every path that
compiles the library's **modules** inherits it, including the sandboxed `check` —
there is no separate lint to drift from the compiler.

**`bench` was the exception and no longer is** (`codec-audit-round-nine` §1.8). A
`lean_exe` is a **separate root**: `-DwarningAsError` on `lea_lib codec` rides on the
modules _that lib compiles_, and `Bench.lean` is in neither `codec` nor `Axioms`, so a
`sorry` in its own theorems (`foldNorm_idem`, `foldNz`) was a **warning** and the lane
still went green. An earlier revision of this paragraph listed `bench` among the
inheriting paths — an over-read of how the flag propagates, corrected here and enforced
by the flag now being set on `lean_exe bench` itself. Verified load-bearing in that
direction too: stubbing `foldNorm_idem` to `sorry` now fails with
`error: Bench.lean:53:8: declaration uses \`sorry\``. **The general lesson: a flag on a
library does not reach an exe root, and "every path that compiles the library" is not
the same set as "every path that compiles the repo's Lean".**

`nix build '.#checks.aarch64-darwin.lean'` is the same build, sandboxed — it is a
**long** build: detached with `nohup … > /tmp/x.log 2>&1 &`, then poll. Never
foreground it. To check one law by hand (in-repo):

```bash
printf 'import Codec\n#print axioms Codec.roundtrip\n' > /tmp/c.lean
nix develop --command lake env lean /tmp/c.lean    # expect [propext, Quot.sound]
```

### In `../lean-basen` (its own `nix develop`)

```bash
nix develop --command lake build         # library + Axioms.lean: zero sorry/warnings
nix develop --command lake build bench   # the bench lane (fast dev loop)
nix build '.#bench'                      # same lane, sandboxed — BUILDS AND RUNS it
```

`packages.bench` builds the lane; **`checks.bench` runs it and can fail the
gate.** The split is the useful thing to understand, because the two halves are
different kinds of check and only one of them was reachable before
(`codec-audit-round-nine` §1.9):

- **The `example`s are build-time.** They are closed by `rfl`, so `lake build bench`
  already checks them — and since §1.8 the exe root carries `-DwarningAsError`, so a
  `sorry` in `Bench.lean` is an error too.
- **The value checks are run-time.** `seam boundaries OK`, `seam aliasing OK`, the two
  `count step` round trips, the three `... value + bridge OK` lines, the C-reference
  cross-check and — since §1.3 — **the `benchBurst` non-invariance assertions** only
  execute when the binary runs. Nothing in the repo reached them, so a broken C
  reference or an invariant burst row could not fail CI.
- **`checks.bench` therefore builds _and_ runs the binary**, fails on a non-zero exit,
  and `grep -q`-pins each value-check line plus a final `done`, so a _deleted_ check is
  a build failure rather than a shorter log. `packages.bench` stays as it was — its
  `installPhase` runs the binary only as a smoke test that it starts and exits 0, and an
  earlier revision claiming it "verifies the vectors" is the sentence `basen`'s
  `default.nix` records as false of the code (`codec-audit-round-six` R7-16).

**`basen`'s rule and `codec`'s differ here, deliberately, and the difference is the
checks' nature.** `basen`'s bench is a **package, not a `checks` entry** because all of
its checks are build-time `example`s — evidence, not proof — so it must not be able to
fail the proof gate. `codec`'s bench has runtime value checks, and a value check that
cannot fail the gate is not a check. Do not port one arrangement to the other repo
without first asking which kind of checks it has.

Do not treat a green `lake build bench` as having verified anything at run time, though
it does cover the build-time checks. `nix build '.#bench'` still only proves the lane
builds and links in the sandbox.

`Axioms.lean` is a `@[default_target]` lib, so `lake build` runs its `#guard_msgs`
gates; a `Classical.choice` regression fails the build. To check one law by hand:

```bash
printf 'import BaseN\n#print axioms BaseN.Base64.decodeFullB64_reject_arity\n' > /tmp/c.lean
nix develop --command lake env lean /tmp/c.lean    # expect [propext, Quot.sound]
```

**Since §1.0 it also has a _mechanism_, not just blocks.** `lake build` now prints
**eight** lines and fails if any disagrees with the environment (the fifth, the
`native_decide` count, was added by `codec-audit-round-five` §4.3; the sixth, stated
footprints, by `codec-audit-round-six` §6.6; the first two, the def classifier's removals
and its pattern list, by `codec-audit-round-five` §1). This block was **`six` lines and
`490 = 444 + 46` for three changes** while the gate printed eight — a quotation of an
asserted output is a number, and it drifts exactly like a hand-written one:

```
info: basen axiom gate: 0 definitions dropped by the name classifier, all reason-recorded (52 listed)
info: basen axiom gate: 10 def-name patterns, each matching a recorded declaration
info: basen axiom gate: 704 pinned + 60 allowlisted = 764 of 764 public theorems (0 explicit exclusion(s))
info: basen axiom gate: 764 public theorems partitioned, 704 pinned and 60 allowlisted
info: basen axiom gate: header numbers verified (764 = 704 + 60); prose paragraph says 707 pins = 704 BaseN + 3 Codec
info: basen axiom gate: 187 public definitions covered, 169 mentioned and 18 allowlisted (mention proxy)
info: basen axiom gate: native_decide stated count verified (12 uses in Bench.lean, all bench-lane, none in the gate)
info: basen axiom gate: stated footprints verified against the environment (45 claim site(s))
Build completed successfully (31 jobs).
```

**Quote the gate, never this block** — the numbers above are pasted from the
`basen-consumer-surface` §4 landing commit (`../lean-basen` `d1fd3dd`) and `basen` has no
`checks.gate-lines` equivalent to regenerate them (that guard exists in `lean-codec` only).
They read `533 = 484 + 49` / `145 = 130 + 15` for a long time before that session; treat
any figure here as a snapshot and re-run `lake build` for the current one.

So a new `BaseN` law fails the build until it is pinned, and a stale pin fails too.
Two traps, both hit in §1.0: a probe theorem must be **inside** `namespace BaseN.*`
or it is outside the gated universe and the gate stays green; and a `lake build`
that reports `Replayed Axioms` after you edited an imported module is reading a
stale `.olean` — delete `.lake/build/lib/lean/{BaseN/…,Axioms}.olean` before
believing a green result.

### The rail for a cross-repo import failure

`bad import 'Codec.Normal'` (or any core module) from `../lean-basen`'s
**sandboxed** build does **not** mean a bad import: the flake's `codec` pin
predates that module. Check `../lean-basen/flake.lock` →
`nodes.codec.locked.rev` against `git log --oneline -1 -- Codec/Normal.lean` here,
then `nix flake update codec` (targeted — not all inputs) and `lake update codec`
in `../lean-basen`. Never "fix" it by editing the importing Lean file.

- **Axiom discipline.** Every law stays `[propext, Quot.sound]`-only, zero
  `Classical.choice`, zero `sorry`. `#print axioms Codec.roundtrip` is the check;
  `../lean-basen`'s `Axioms.lean` is a `@[default_target]` lib so `lake build`
  enforces its `#guard_msgs` gates. **In _this_ repo the gate is enforced too**
  (`moreLeanArgs := #["-DwarningAsError=true"]` in `lakefile.lean`): a `sorry`
  fails `lake build` instead of warning. What is _not_ machine-enforced here is
  the `Classical.choice` half — that is what `#print axioms` is for, run per law
  family rather than by the build.
- **The `Bytes n` spec substrate is single.** `Bytes n := Fin n → UInt8` is both
  the proof substrate and its own scalar-read run-model. The packed (`Array UInt8`)
  and byte-slice (`ByteArray`) carriers are proved-equal or trust-seam
  _implementations on top of it_ — the laws never leave `Bytes n`.
- **Two proof layers are never conflated.** Layer 1 (packed carrier + refinement
  theorems) is proven and is the only layer in the axiom gate. Layer 2
  (`byteSlice`/`blitBytes`/`findByte`/`commitRemainder`, `@[extern]` into
  `Codec/ByteSlice.c`) is a **named runtime trust contract, excluded from the gate**.
  `#print axioms <seam>` reporting "no axioms" is **by construction** and says
  **nothing about the C** — `@[extern]` swaps only emitted C; the kernel sees the
  Lean body. "No axiom" is never "no trust."
- **All codecs are pure Lean.** C is only generic bulk byte movement
  (`memcpy`/`memchr` shapes). **No per-format C, no C that parses digits, numbers,
  fields, or format structure.** That is a hard design rule.

  **`Codec/`'s directory holds exactly one file that is not part of the library:**
  `Codec/CRef.c`, the bench reference parser. It _does_ parse bytes (and says so in
  its own header), so it is deliberately outside that design rule — it is
  **bench-only**, has **no `@[extern]`** in the library, is **not in the axiom gate**, and
  is not reachable from any `Codec` module. It exists as the honest yardstick for the
  performance claims (`AGENTS.md`, "Speed" below). Do not add a second such file **to
  `Codec/`**, and do not move or delete this one: `lakefile.lean`'s `moreLinkObjs` and the
  `.c` path in `default.nix` both name it.

  **The rule is one bench-only reference parser per _package_, not one in the
  ecosystem** (amended by `basen-varint-performance` D1, landed with the second file).
  A format's yardstick belongs beside the format, and `[S3]` puts every concrete format
  in its own package, so a single reference in `Codec/` could only serve a format core
  does not ship. The two instances, each named in its own package's `AGENTS.md` and
  `README.md`:

  | file                 | package      | what it measures                               |
  | -------------------- | ------------ | ---------------------------------------------- |
  | `Codec/CRef.c`       | `lean-codec` | `decodeWhole Codec.byte` — one value per byte  |
  | `BaseN/CRefVarint.c` | `lean-basen` | `varintValue` — an LEB128 value and its length |

  **The four invariants are unchanged and apply to every such file:** bench-only; **no
  `@[extern]` in the library** (the declaration lives in the bench, exactly as
  `cRefByteMany` does in `Bench.lean`); **not in the axiom gate**; and **not reachable
  from any library module**. Each of them parses bytes and is deliberately outside the
  pure-Lean design rule above — they exist to be measured against, never used.

- **Speed: get as close to hand-written C as achievable. No threshold — how close is
  close enough is a judgement call, not a pass/fail bar, and a distance from C is not a
  weakness.** Attribute every gap to named causes. Current figures and the verdict live in
  `README.md`'s stamped table and `[W6]`; quote them only with that table's vintage, and
  only from the run that produced them. **The history of wrong figures is in `README.md` and
  the archived ledgers — do not re-narrate it here.**

  Rules that have each cost a session (the numbers that taught them are in the README):

  - **A number is sourced because the lane, run, prints it** — not because a lane exists.
    Run the lane in the same session and paste its output.
  - **A burst is a range, never a point:** quote the median and the spread, not the min.
  - **Warm ≠ cold.** A compute floor comes from a burst; throughput from the interleaved
    lane. Never present one as the other.
  - **Never derive "× off C" from `memcpy`** for a per-element codec — that is a category
    error. The honest reference is `Codec/CRef.c`, a hand-written parser.
  - **Never subtract two committed figures from different sessions.** An internal
    inconsistency between two committed numbers _is_ a legitimate check.
  - **Before timing anything, read the MEASUREMENT RULES** (`tasks.md` 6.1b): naive timing
    reliably yields a wrong number (dead-code elimination, loop hoisting, cold-start means).

  The named causes a faster decoder must attack (detail in `[W6]`, not restated here): the
  per-step `List` from `decodeArray`, `packedCands`' per-step `attach.map` rebuilding proof
  terms, and the accumulator. The indexed `Array` read is _not_ the problem.

- **Varint is a third measured quantity, and it is a different lane** —
  `basen-varint-performance` §2–§3. `../lean-basen` now carries its own C reference
  (`BaseN/CRefVarint.c`, the second bench-only reference parser; see the rule above) and
  its own burst lane (`Bench.lean`'s `burstLane`, a deliberate second copy of
  `benchBurst` — `basen` builds only `codec`'s _library_, never its `Bench.lean`).
  Two things about it are easy to misattribute:

  - **It is not a restamp of either existing quantity.** It measures a different
    function (LEB128 decode, not `decodeWhole Codec.byte`) in a different repo.
    Quoting it beside the `decodeFull`/`idealCursor` cells would be the category error
    this section already warns about.
  - **The single pass is _faster_ than the C reference**, measured in 6 of 6 runs
    (e.g. 137 / 117 / 91 ns/op for `varintValue` / C / `varintValueAt` at `n = 5`).
    That is the opposite of the Lean-vs-C ordering above, and it is real: varint's fold
    makes four traversals, so the C's one pass plus its `lean_object` allocation still
    wins — and the single pass removes the traversals, so it wins over both. **Ordering
    is the claim; absolute cells move ~1.5× between runs** on a 10-core host at load
    ~1.9, and the figures above are one session's lane (`basen`'s `Bench.lean`), not a
    table in this repo. `basen` has no performance table, so there is nothing to stamp
    — the lane and the CHANGELOG entry are the record.

- **The packed cursor is `Nat`, not `USize`.** A `System.Platform.numBits = 64`
  premise would break the `[propext, Quot.sound]`-only gate. `commitRemainder` is
  `USize`-indexed (matching `byteSlice`) so there is no `Nat ↔ USize` roundtrip;
  the conversion is the caller's, once.
- **No unbounded `many` `Codec` value.** It is derived, not a constructor — verified
  un-implementable: the definition-order cycle `Codec → Productive → Rel → Codec`, and
  the mutual-inductive escape fails the universe check. Unbounded repetition is the
  already-proved `relRepeat`/`decodeRepeat`/`encodeRepeat` triple, exposed as a **run
  value**. See the archived `basen-rfc-conformance-theorems`'s `design.md`
  §D0/D7 under `openspec/changes/archive/`.

## Lean proof ergonomics (learned the hard way)

- **A `omega` that closes a _disjunction_ goal leaks `Classical.choice`** — this is
  trap shape 2 below arriving in a new dress, and it cost a `basen` proof in round
  six. Proving `hexToNibble N ≤ 15 → (48 ≤ N ∧ N ≤ 57) ∨ (65 ≤ N ∧ N ≤ 70)` by ending
  each branch with `omega` reported `[propext, Classical.choice, Quot.sound]`;
  building the disjunct explicitly (`Or.inl ⟨h2, h1⟩` / `Or.inr ⟨h4, h3⟩`) and letting
  `omega` close only the _contradiction_ branches gave `[propext, Quot.sound]`. A
  `split`-based rewrite **also** leaked, because `split` on a `Nat ≤` condition takes
  the classical decidable instance. `by_cases` itself was fine — the leak is in what
  closes the goal. Always `#print axioms` a new disjunction-shaped law.

- **A `run_cmd` arm's own `if` is a removal step with no allowlist** — the seventh
  review's central finding. `codec`'s stated-footprint arm filtered with
  `nm.getPrefix == \`Codec` (immediate children only) while the six arms beside it
used `` (`Codec).isPrefixOf name ``; that silently removed **139 public
  declarations before the docstring was read**, and hid a live false claim
  (`Codec.Bytes.ext_iff` said `[propext, Quot.sound]`-only, measures `[Quot.sound]`).
  Round five's lesson was "ask what removes things from a check's input"; the clause
  it was missing is **"and check the `run_cmd`'s own filter, not only the library's
  classifier — the arm's `if` is a removal step too."** The arm now prints its
  claim-site count, because **an arm that reports no count cannot be told from an arm
  that reads nothing**.

- **A one-sided attribution rule discards real claims.** The same arm had only
  "a docstring naming a different declaration is not claiming its own", so a law whose
  docstring cites its own ingredients had its claim thrown away. The fix is
  **proximity**: split the segment at the claim marker, take the last backticked
  resolvable name in the _prefix_, and attribute to it; no name means it is self's
  own. Sites went **9 → 145** and six mis-claims fell out. `basen` had the fix (round
  six §6.6) and `codec` did not — **when you fix one arm, port it to its twin.**

- **A `_prop` projection is not a law, and a name list cannot enforce that.** Seven
  public theorems have bodies that are a bare `Expr.proj` (`fun … => self.k`). Six
  were allowlisted; `Codec.Suffix.hle` was **gated as a law** while the prose said
  "all six are classified the same way". `propProjections` is a name list, so the
  only durable fix is a **structural** arm that walks the environment and flags any
  `thmInfo` whose value is a projection — which is what now exists.

- **A pattern list that audits itself is the only one that can fire.** `basen`'s
  `isDerivedDefName` carried six dead entries (`rec`, `brecOn.go`, `mk`, `prod`,
  `sizeOf`, `sizeOf_spec`), including `prod` — the entry `codec` deleted for silently
  dropping `Iso.prod`. The first draft of the audit arm hardcoded its own copy of the
  pattern list, so re-adding `"prod"` left the build green. Make the classifier and
  its audit read **one** list, then mutate: re-add a dead pattern and confirm the
  build fails naming it.

- **`String.trim` does not exist** in this toolchain (`trimAscii` returns a `Slice`),
  `String.join` takes only a `List String` (no separator — use `String.intercalate`),
  `String.Pos.byteIdx` is not projectable, and `ID.run` is `Id.run`. Each of these
  cost a compile cycle in rounds six and seven.

- **A docstring that states a claim in _history_ re-fires the claim.** Writing
  "this used to say `[propext, Quot.sound]`-only" makes the footprint arm read the
  historical phrase as a live claim. Describe the history without reproducing the
  claim spelling ("used to state two different footprints two sentences apart").

- **`Classical.choice` trap — three verified shapes.** All three are silent (`#print
axioms` on the enclosing theorem is the only check) and all three happened here:
  1. **Dependent `cases`/`match` on a list whose _equation_ sits in context**
     (`bs.length = 1 ∨ bs.length = 2`, `ds.length = k`) — leaks even when every
     cited lemma is `[propext]`-clean. Fix: restate the hypothesis numerically
     (`1 ≤ bs.length`, `bs.length ≤ 2`) or derive the index from the term
     (`count ds.length …`) so the match stays non-dependent.
     **Bisection is goal-shaped, not universal.** Shrinking the body to
     `⟨_, rfl⟩` bisects a **sigma/`∃`** goal. On any other goal shape it does not
     typecheck at all (`⟨_, rfl⟩` is not a term there), so the prescribed
     bisection silently fails rather than isolating the leak. For a
     `decide … = true` goal, prefer rewriting the _proof shape_ — the disjunction
     form of shape 2 below is often the real culprit.
  2. **`decide_eq_true (by omega)` on a disjunction** — `omega` closes a disjunction
     by case analysis, which pulls in classical logic. `decide` alone is fine; the
     _disjunctive_ proof is not. Fix: build the disjunct explicitly
     (`decide_eq_true (Or.inl ⟨a, b⟩)`) and let `omega` close only the arithmetic
     leaf. Reproducer: a `decide ((48 ≤ n ∧ n ≤ 57) ∨ (65 ≤ n ∧ n ≤ 70)) = true`
     goal closed with `decide_eq_true (by omega)` reports
     `[propext, Classical.choice, Quot.sound]`.
  3. **A `match`/`if` on a `Bool` in the _goal_** — a dependent match: `cases b`
     fails with "Dependent elimination failed", and `subst h; rfl` fails with
     "not definitionally equal to `match true, ⋯`". Fix: split the claim into
     `_true`/`_false` lemmas, or `cases b <;> simp_all`.
- **`omega` and modulo.** It **cannot** use a modulo _hypothesis_
  (`n % 4 = 0`) or prove an existential from one; the equational form
  `n = 4 * k → n % 4 = 0` _is_ in its fragment. When it stalls, rewrite to the
  equational form and `rw [hn, Nat.mul_mod_right]`.
- **Never `git stash` / `git reset` / `git checkout -- <file>` to "start clean"** —
  it has destroyed verified work here. If a proof will not compile, stub **that one
  theorem** to `sorry`, get the build green, and iterate on a scratch file **inside the
  repo** (see "Scratch work lives in the repo" below) against the built library. Commit
  per law-family so a revert is never tempting — and see "Commit early, commit often"
  below, which makes that a mandate rather than advice.

## Scratch work lives in the repo, never in `/tmp` (MANDATORY)

**`/tmp` is not under git history.** Anything written there — a probe, a spike report, a
backup of a green file, a subagent's output — is unversioned, unreviewable, and gone at
the next reboot or cleanup. Work has been lost here by treating `/tmp` as a workspace,
and a snapshot in `/tmp` is not a recovery plan: it is a copy with no history, no author,
and no diff.

**Do not do working work in `/tmp`.** Concretely:

- **Scratch Lean files that import the library go in `scratch/` in the repo**, which is
  gitignored (so they never enter a commit, the flake snapshot, or the format gate). Use
  `scratch/probe.lean`, `scratch/mwe-<topic>.lean`; reference them as `scratch/…` in
  notes. `/tmp` is acceptable **only** for a file that is never part of the record and is
  reproduced by a command in the same session — and even then, if what it produced is
  evidence, paste the evidence into `tasks.md`, not a path to it.
- **A report worth keeping goes in `openspec/`** (a change's `design.md`, `tasks.md`, or
  `openspec/lean-notes.md` for a lesson). A reviewer's or worker's report that only lives
  in `/tmp/r7/A.md` is a citation to a file that will not exist for the next reader.
  Quote the finding in place; do not link to `/tmp`.
- **Never back a file up to `/tmp` and call it a safety net.** The safety net is a
  **commit**: work committed per law-family is recoverable, diffable, and reviewable, and
  `git checkout`/`git stash` then has nothing to destroy. If a file is in a state worth
  preserving, `git add <file> && git commit` — not `cp` to `/tmp`.

Scratch files still must not be `sorry`-carrying modules under `Codec/`: anything that
imports into the library's build is a law, and a law needs a proof. `scratch/` is for
probes that `import` the built library, never for modules the library imports.

## Commit early, commit often (MANDATORY)

**A long-running edit must never live only in the working tree.** The commit is the
recovery mechanism; everything else is a hope. This is a mandate, not a preference,
because it has already cost a session: work was lost to a `git checkout` that a commit
would have made harmless.

**Commit at every one of these boundaries**, even when the next step is obviously the
surrounding task:

- **per task section** (`§1`, `§2`, …) once its gate is green — not once per change;
- **per gate arm** when a change adds or reworks several (they are independently
  reviewable and independently revertable);
- **before any command that can rewrite the working tree** — `git checkout`,
  `git restore`, a regeneration script, a mass reformat. Those are exactly the moments
  where uncommitted work is at risk, so commit _first_, then run it;
- **before switching approach**, so an abandoned direction is still recoverable.

The commit message says **what landed and what it was measured against** (the gate line
that went green, the mutation that failed), because that is what makes the commit useful
when bisecting later. A commit per task section with a real message is also what makes
`git log` a readable ledger of a change's progress — which is the point of committing at
all rather than one squash at the end.

This does **not** license `git add -A`: stage individual files and print the staged set
(see "Git conventions"). Committing often and committing narrowly are the same
discipline, not competing ones.

## Standing preference (the owner's bias — apply it without being asked)

**Always take the most correct solution, not the most convenient one.** This is a
standing instruction, not a per-session choice. Concretely:

- When a plan's stated lemma turns out to be **false**, prove the true statement
  and fix the plan. Do not narrow, weaken, or paper over it to keep the plan. Do
  not stop and offer "the weaker option" as an alternative.
- Prefer the formulation that is actually true and sufficient, even when it is
  more work, an extra case split, a stronger hypothesis, or an extra file.
- If a choice is between _correct_ and _cheap_, take correct. If between two
  correct options, take the one that is more honest about its preconditions.
- Pause and ask only when the requirement itself is genuinely ambiguous or when
  doing the correct thing would be **outside the change's declared scope** — never
  merely because the correct path is harder.
- Record findings and refutations where the next reader will look (`tasks.md`,
  module docstrings), rather than silently diverging from the plan.

## Pause signal (MANDATORY)

**Always play an audible alarm when you pause.** Every time you stop and hand
control back to the owner — end of session, blocked on a question, waiting for a
decision, or presenting options — play an alarm first, then write the summary.
This is a **mandate**, not a nicety: the owner steps away while a long task runs
and relies on the sound, not on watching the terminal, to know when to come back.
A pause with no alarm is a defect in the session — the owner may sit idle for
minutes before noticing your output.

Play one for ~5 seconds (macOS):

```bash
for i in 1 2 3 4 5 6 7 8; do afplay /System/Library/Sounds/Sosumi.aiff 2>/dev/null & sleep 0.35; done; wait
```

- **Play it first, then write prose.** The alarm must arrive _before_ the summary
  it announces. Playing it after the last line defeats the purpose — by then the
  reader has already been waiting.
- **Do not skip it because the pause feels brief.** A one-line "which option?"
  question is exactly the kind of pause this exists for.
- **Do not skip it because it might be noisy.** That judgement belongs to the
  owner, not the agent.
- If `afplay` is unavailable, fall back to terminal bells (`printf '\a'`) in a
  loop, and say which fallback was used.

## OpenSpec workflow

This repo uses OpenSpec (spec-driven). Changes live under `openspec/changes/`;
planning artifacts (proposal / spec delta / design / tasks) are written before
implementation. See `.pi/prompts/opsx-*.md`.

**Consider every open change when forming or validating a plan.** Before authoring
a new change's spec deltas — and before validating any plan, new or in-flight — run
`openspec list --json` to see _all_ active (`in-progress`, `complete`-not-yet-
archived) changes, read their deltas under `openspec/changes/<name>/specs/**`
alongside the main `openspec/specs/**`, then run `openspec validate --all`.

**The MODIFIED-block hazard.** Two changes that each clarify the _same_ requirement
can add _different_ scenarios to the same block; whichever syncs/archives first
leaves the other's MODIFIED block stale, and a MODIFIED requirement **replaces the
whole block**, so a later `openspec validate` flags the dropped scenario. Reconcile
such overlaps at planning time — carry every scenario into each delta's MODIFIED
block — rather than discovering the collision during archive.

**Archive ordering.** When two changes MODIFY the same requirement, archive the
dependency first and re-run `openspec validate --all` after **each** archive. Record
the required order in the later change's `tasks.md`.

## Git conventions

- Commit **individual files**, never `git add -A` or broad globs. Print the exact
  staged set (`git diff --cached --name-only`) before committing.
- A pre-commit hook runs `nix fmt` and **rejects** the commit if it reformats a
  staged file; re-`git add` and commit again. That is normal, not a failure.
- `lake-manifest.json` is gitignored (the library shouldn't pin deps);
  `flake.lock` **is** tracked, for reproducibility.
- New files matter to Nix: `src = ./.` snapshots only **git-tracked** files _through
  the flake_, so an untracked `Codec/*.c` breaks the sandboxed bench build from a clean
  clone. A bare `nix-build` / `import ./default.nix` takes the whole directory,
  untracked files included — the unqualified sentence was false for that path
  (`codec-audit-round-seven` H-04, the same defect R7-30 fixed in the template).
  (The dev-loop command is `lake build bench`, which links the `.c` from the
  working tree and does not care about `git`. `nix build '.#bench'` exists —
  `flake.nix`'s `packages.bench` — as the sandboxed/CI equivalent, and it is a
  **long** build: `nohup`, never foreground.)

## Skills

- Global Lean theorem-proving skill: `lean4` (official).
- Our supplement (project layout, proving-over-primitives, `partial`/coinduction
  lessons, the `Classical.choice` and `omega`-modulo traps above): global skill
  `lean`. It holds **only the generic half** — keep it that way.
- **`openspec/lean-notes.md` is this project's half of that skill.** It is the
  domain-specific record (`Codec`, `Bytes n`, `relRepeat`, `Suffix`, the Layer-2
  seams) that used to live in the skill's Append; the skill points here. Read it
  when a proof involves this library's own primitives, and add to it — not to the
  global skill — when the lesson only makes sense knowing this library. It holds
  **lessons, not direction**. **Do not add a new entry to both files**, and do not
  quote a duplicate count from memory.

  **`AGENTS.md` said "57 of its entries are also still in the skill, which `tasks.md`
  7.4 tracks closing" — and both halves were wrong.** Task 7.4 closed on 2026-11-02 in
  `codec-review-remediation`: it measured **8** word-for-word duplicates (not 57) and
  corrected the two _note files_' headers. It did not touch this sentence, so the
  "57" and the "still open" survived four weeks in the file that documents the
  rule against exactly this. Re-measured 2026-11-29 (twice: once after a session that
  briefly added three generic entries here that belonged only in the skill, and again at
  the end of the session that added three library entries here and two generic ones to
  the skill): **246** entries here, **102** in `SKILL.md`, **6** matching on a
  whitespace-normalised 400-character body — unchanged across both measurements, and
  close to the 2026-11-02 reading of 8. All three counts are lower bounds. **There is
  no open task to close here**: the split is done, and the skill genuinely holds its own
  generic half (the alternative, a repo-single-home and a skill of one pointer, is not
  wanted).

- Lean PR/convention/proof/MWE skills: `lean-pr`, `lean-bisect`, `lean-proof`,
  `lean-mwe`, `mathlib-build`, `mathlib-pr`, `mathlib-review`, `nightly-testing`,
  `lean4-setup` (all under the `leanprover` skill family).
- Nix: the `nix` skill; `devenv`/`devenv-migration` only for actual devenv work.
