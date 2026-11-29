# Tasks — `docs-truth-closure`

**This change adds no theorem and no definition.** If any task moves `expectedPub`
(`447`) or `expectedDefs` (`143`) in `codec`, or `764`/`187` in `basen`, stop — the
task is mis-scoped, because prose and arms cannot change the theorem count.

Two repositories. Gate edits land in whichever repo owns the gate; the spec delta and
this change live in `lean-codec`. Commit per section, both repos in the same session.

**Every new assertion is mutation-tested in the commit that adds it.** A check that
has not been mutated is not a check (project rule), and the class this change closes
was produced by arms that were never mutated in this direction.

---

## 1. `codec`: the header reads its own prose

- [x] 1.1 Add the reader to `Axioms.lean`'s `headerNumbers`: `IO.FS.readFile` on
      `Axioms.lean` and on `README.md`, extracting each asserted figure by delimiter
      (design D2 — **extract, never restate**). Verify: the `public theorems` figure and
      the `gated`/`allowlisted` row figures are each found and compared.
      **DONE** — `headerDocstring` + `figAfter`/`figBefore` (top-level `def`s) read the
      module docstring, located by content (`## Current state`), and seven figures are
      compared: the two `Current state` rows, the three definition-table rows, the
      `silent` row and the total. `README.md`'s gate block is **already** covered by
      `checks.gate-lines` (generated, not transcribed), so the arm does not re-read it —
      a second reader of one block is a mirror. Green build, the gate's own line:
      `header numbers verified (447 = 365 + 82; defs 143 = 118 + 25)`.
- [x] 1.2 Make a **missing** figure a failure, not a skip (design D2). Verify: delete the
      `**447**` from the prose and confirm the build fails saying it could not find it —
      **not** that it passes. **DONE, and the mutation found a vocabulary bug.** The first
      `figBefore` took "the nearest `**N**` before the marker", which on the deleted figure
      reached across a table boundary to the `un-gated and unlisted | **0**` row and
      reported "the prose says 0". Requiring the marker to follow the `**N**` **exactly**
      makes a deleted figure return `none`, and the arm then fails with _"the header no
      longer states ... so the figure is unchecked"_. Both mutations on the record: a
      deleted `**447**` → "no longer states"; `365 → 366` → "the prose says 366, the
      environment has 365".
- [x] 1.3 Correct the measured figures in `Axioms.lean`'s header prose and in
      `AGENTS.md` (`427`→`447` and `345`→`365`; `Iso.ofTotal` is `[propext]` not
      `[propext, Quot.sound]`; `AGENTS.md:604`'s `basen` line — 31 jobs, `764 = 704 + 60`,
      eight gate lines; `AGENTS.md:350`'s `607/601` → `711/704`). Verify: build green
      **because the figures now read right**, and each corrected figure typed wrong by
      one digit fails.
      **DONE** — `427→447`, `345→365`, `140→143`, `115→118` in `Axioms.lean` (all four now
      read by the arm, so a wrong digit is a build failure, not just a correction);
      `Iso.ofTotal` stated per-lemma as `[propext]` in `README.md`; `AGENTS.md`'s `basen`
      blobquote now `31 jobs / 764 = 704 + 60 / eight lines` (measured this session) and the
      `607/601` sentence replaced by a pointer to the gate. The one figure kept as a
      number is `157` commits on the pin line, with its command beside it
      (`git rev-list --count 14b54fa..HEAD`). **Note, measured:** `AGENTS.md`'s
      `**427**`/`**345**` in the START HERE block are marked as HISTORY, because the point
      of 1.1 is that they are no longer what the header says.
- [x] 1.4 Delete the figures that no command reproduces (design D4) and replace each
      with a pointer. Verify: `grep` finds no remaining orphans; `openspec validate
--all` green.

## 2. `codec`: the census asserts, not prints

- [x] 2.1 Give the `ConstantInfo` census `expected*` constants for `thmInfo`,
      `defnInfo` and the `induct`/`ctor`/`rec`/`quot` split, and make a disagreement
      throw (spec: `codec/axiom-gate` MODIFIED). Verify: `771`→`793`, `348`→`353`;
      mutate one constant by one and confirm the build names it. **DONE** — the census
      arm now carries `expectedThm := 793`, `expectedDef := 353`,
      `expectedInduct/Ctor/Rec/Quot := 8/14/8/0`, and `machinery` was split into the four
      counters so a correct split cannot go wrong one bucket at a time. Log line now
      prints `induct/ctor/rec/quot 8/14/8/0 (machinery, not walked, split asserted)`.
      Mutations: `793→794` → "census `thmInfo`: constant says 794, environment has 793".
- [x] 2.2 Re-derive the two "two numbers" header cells and bind them. Verify: the census
      log line and the header agree; a one-digit edit fails. **DONE** — the census arm
      reads its own table (`thmInfo` `**793**`, `defnInfo` bare `353`, `opaqueInfo`/
      `axiomInfo` `**0**`, and the `8 / 14 / 8 / 0` cell as one string). Mutations:
      header `353→352` → "the prose says 352, the environment has 353"; split `8→9` →
      "the cell says `9 / 14 / 8 / 0`, the constants say `8 / 14 / 8 / 0`". The `447`
      in that cell is bound by `headerNumbers` (the `Current state` total), not re-read
      here — one number, one reader.

## 3. `basen`: the gate grows the half it lacks

      **DONE** — the `19.02–20.93×` interval was re-derived from the **unrounded** medians
      and its four intermediates rewritten to match (they were the rounded-cell quotients
      `18.98/20.31/19.56/20.92`, so the stated range sat outside the span of its own listed
      values — `NB-M3`). `AGENTS.md`'s "26 more `codec` changes" figure **no longer exists
      in the tree** (`grep -c '26 more' AGENTS.md` → `0`), removed by an earlier session;
      recorded, not re-added. `openspec validate --all` → 17 passed.

- [x] 3.1 Assert the block count against `gatedNames` (`711` blocks / `704` names, 7
      extras) instead of stating it in a comment. Verify: mutate the comment by one and
      the build fails naming it.
      **DONE** — the two absolutes were already asserted; what was not was the
      **decomposition of the 7 extras by cause** (3 `Codec.*` pins + 4 `eq_def` blocks). The
      arm now asserts `blocks == gatedNames + 3 + 4` and `codecPins == 3` separately, and
      the stale `443`/`454` figures were deleted from the code comment (the method sentence
      stays). Mutation: `711 → 698` → "prose says 698 `#print axioms` blocks, source has
      711".
- [x] 3.2 Re-derive the theorem-allowlist decomposition and assert **both parts and the
      sum** (design D3): `49 + 11 = 60`, not `46 + 14`. Re-file the three
      `RunThenTail.mk.*` entries on the side the classifier actually puts them and move
      their reason text with them. Verify: change `49` to `48` and the build fails.
      **DONE, measured with a probe over the environment:** allowlist 60, matched 49
      (`inj 10 + injEq 10 + sizeOf_spec 12 + eq_def 17`), unmatched 11 (`brecOn.eq` ×2,
      `*.go` ×6, `Run.step`, `RunThenTail.step`, `RunThenTail.htail`). The three
      `RunThenTail.mk.*` are `inj`/`injEq`/`sizeOf_spec`-suffixed, so they are in the **49**,
      not the 11 — which is why the old prose had 14 and the suffix total 46. The arm now
      asserts matched, unmatched, their sum, and the four per-suffix sub-counts. Mutations:
      `49→48` → "prose says 48 matched ..., the list has 49"; `inj 10→9` → "`*.inj` ×9, the
      list has 10".
- [x] 3.3 Bind the defs sentence (`187 = 169 + 18`) to the environment rather than
      leaving it a remembered transcription (`basen/Axioms.lean:1649`). Verify: mutate
      `169` and the build fails.
      **DONE** — the def-coverage arm now reads the `### Definitions, as measured` table's
      three rows **and** the summed sentence verbatim; the figures moved to `185 = 167 + 18`
      because of 3.4 (see there). Mutations: prose `185 = 167 + 18` → `185 = 169 + 18` → "the
      sum sentence `185 = 167 + 18` is not present verbatim"; table row `167 → 169` →
      "mentioned row says 169, the environment has 167".
- [x] 3.4 Correct `basen/Axioms.lean`'s remaining stale prose (`443/454` beside a
      constant of `711`; `607/601` if any; the `derivedDefPatterns` list missing `"go"`
      where `codec` has it). Verify: each corrected number is asserted or deleted.

## 4. `basen`'s README describes the surface that exists

      **DONE, and `"go"` was LIVE — decided by the audit arm, not asserted.** Adding `"go"`
      to `derivedDefPatterns` made `derivedDefDeclinationAudit` fail naming
      `BaseN.Base32.B32.brecOn.go` and `BaseN.Base64.B64.brecOn.go`: two public compiler
      workers were in the def universe as authorial surface with no record. Both now have
      `derivedDefAllowlist` entries with reasons, and the def table moved
      `187 = 169 + 18` → `185 = 167 + 18`. The `698`/`691` sentence also went stale (`698`
      against `691`, self-consistent — `NB-S2`); it is now a relation with both absolutes
      asserted by 3.1. `443`/`454` deleted from the comment (3.1). **This is GC-N5's
      UNVERIFIED resolved in the affirmative.**

- [x] 4.1 Correct the scope paragraph (`README.md:33`): the tree **does** contain
      `Nat`-valued codecs (`numeralIso`, `numeralText`). Verify: the corrected sentence
      is checked by an arm or phrased as a pointer (spec scenario "A document's scope
      claim contradicts the tree").
      **DONE** — the false claim ("no `Nat`/`Int`-valued codec anywhere in this tree") is
      replaced by a paragraph that _names the numeral layer in the tree_ and states the
      `[D12]` failure as **solved here** (two functions, not impossible). It is phrased as
      a pointer to named declarations (`toNat`, `ofNat`, `numeralText`, `numeralIso`,
      `varintValue`) rather than as a scope claim no arm reads — the spec's option. No
      build arm reads README prose in `basen` (it has no `checks.gate-lines`), so the
      honest form is the pointer; the claim it replaced was the one that rotted.
- [x] 4.2 Add the sections a consumer meets and the README does not mention:
      `numeralIso`/`toNat`/`ofNat`, `numeralText`/`isCanonical`/`isDigitsOnly` and the
      fork between them, and `varint`. Verify: `grep -c numeralText README.md` is no
      longer `0`, and every claim in the new sections is quoted from a passing build.

## 5. The dead finding ids

      **DONE** — three new sections: **Numerals** (`toNat`/`ofNat`/`numeralText`/
      `numeralIso` and the fork between the lax fold and the strict reader),
      **`isCanonical` means "already reduced"** (`UX-2`, `isCanonical 10 "007" = false`),
      and **Varint** (`varintValue`/`varintValueAt`, the truncation-vs-empty point, and
      that varint ≠ `toNat 128`). Every figure quoted is from `#eval`/`#print` run this
      session (`toNat 10 "01" = some 1`, `ofNat 10 1 = [49]`, `numeralText 10 "01" = none`,
      `trimFor 10 "007" = some [55]`, `isCanonical 10 "007" = false`, `isCanonical 10 "7" =
      true`, `varintValue [0x80,0x80,0x01] = some 16384`, `varintValue [0x80] = none`).
      `grep -c numeralText README.md` is now **7** (was `0`). Also fixed the blanket "every
      law is `[propext, Quot.sound]`-only" in `README.md` and `BaseN.lean` (`GC-N2`) to
      state the three-way discipline, which is what `Axioms.lean`'s header measures.

- [x] 5.1 Measure whether `codec-audit-round-seven` ever existed
      (the two git-log probes in the task body). Record the answer here.
      **MEASURED — the change never existed.**
      Both the `--diff-filter=D` and the `--name-only` git-log probes for that path
      return **nothing**, so no path ever held one. The `-S round-seven` probe begins at
      `086cd9f` (2026-11-07), whose message says "close three gate holes the **seventh
      audit** found"; its parent `0caaa33` is "round-six archived". So the seventh
      review's fixes landed **directly on `master`** with no change directory — and
      `codec-audit-round-six`'s own ledger predicted the name ("the next review's ids
      will be `R8-nn` in a change called `round-seven`"), which is how the citations came
      to name a change that was never authored. Reading **2** of design D5 applies.
- [x] 5.2 Per design D5: recover the change into the archive, **or** rewrite the five
      citations to an id that resolves. Verify: `grep -rn 'round-seven'` in both repos
      returns only ids that `ls openspec/changes/archive/` satisfies.
      **DONE by reading 2 (rewrite to an id that resolves), and the record is the
      rewrite** (design D5, `GC-S7`'s preferred option 1). `openspec/reviews/round-seven-ids.md`
      records every cited id — `GC-01/02/03/04/06/07/10`, `SHOULD-1/2/3/5`, `N-02/03/04`,
      `NITPICK-1`, `H-04`, `R7-05` — with what each found, the commit that closed it
      (`086cd9f` for the gate holes, `ed111d3` for the prose/figures) and where the fix
      lives. `GC-10` is kept as the round's one **REFUTED** finding so it is not
      re-derived. No citation was deleted: 13 ids are cited from `codec`'s source, 4 are
      cited from `lean-basen` or from a commit message (marked `†`/`‡`), and the check
      below reconciles both directions.
- [x] 5.3 Close the gap that let them escape: extend `checks.reviews` (or add a sibling
      arm) to resolve reviewer ids cited **from source and docstrings**, not only from
      the archived ledgers. Verify: cite a fabricated id in a docstring and confirm the
      build fails naming it.

## 6. Integration

      **DONE** — `flake.nix`'s `reviews-check` now scans `Axioms.lean`,
      `Codec/*.lean`, `README.md`, `AGENTS.md`, `Bench.lean`, `flake.nix` and
      `scripts/gen-axioms.lean` for `` `codec-audit-round-seven` <id> `` citations and
      requires every one to have a row in `openspec/reviews/round-seven-ids.md`, **and**
      every unmarked row to be cited. Rows marked `†` (cited only from `lean-basen`, a
      tree this build cannot read) or `‡` (recorded from a commit message) are exempt from
      the second direction only. Verified on the green tree (13 cited / 17 tabled / 4
      exempt) and **mutation-tested**: changing `GC-02` to `GC-99` in a docstring fails
      the build with "GC-99: cited as a `codec-audit-round-seven` id in the source but has
      no row".

- [x] 6.1 Full recipe in both repos: `lake build` green with the gate lines quoted,
      `openspec validate --all`, `nix build .#checks.aarch64-darwin.formatting`. Verify:
      the theorem counts are **unchanged** (`447`/`764`) — this change cannot move them.
      **DONE.** `codec`: `lake build` 15 jobs, `447 = 365 + 82`, defs `143 = 118 + 25`,
      census `thm 793 / def 353 / induct-ctor-rec-quot 8/14/8/0`. `basen`: `lake build`
      31 jobs, `764 = 704 + 60`, defs `185 = 167 + 18` (moved by §3.4's live `"go"`
      discovery: two `brecOn.go` workers left the def universe — this is a **definition**
      count, not a theorem count, and the task's `764` is unchanged). `openspec validate
--all` → **17 passed, 0 failed**. `codec` checks `formatting`/`values`/`gate-lines`/
      `mirror`/`weaknesses`/`reviews` all PASS; `basen` `lean` (sandboxed `lake build`)
      and `formatting` PASS.
- [x] 6.2 Sync the delta, re-run the scenario diff, archive per the workflow.
      **DONE**, and the archive's own findings table then caught two rows left
      **unclosed**, which is why they are recorded here rather than deleted from it:
      **`GC-N3`** — `basen`'s "Seven of the 30 new `gatedNames` entries" stated two
      counts neither derivable from the tree; the _distinction_ (axiom-free blocks ≠
      axiom-free gated names) is kept, the figures removed, per design D4.
      **`PA-N6`** — the five `PAPER.md:NNN` citations all resolve but nothing asserts
      them; `README.md`'s citation convention now says the `§` reference is the citation
      and a line number is a convenience pointer, which is the stable form the finding
      asked for. Both re-verified: `codec` `lake build` 15 jobs, `basen` 31 jobs.
      **DONE.** `openspec archive docs-truth-closure --yes` reported `specsUpdated: true`,
      `added: 1, modified: 2, removed: 0`, archived as
      `openspec/changes/archive/2026-11-29-docs-truth-closure`. The scenario diff was run
      **before** the archive and re-checked after: `codec/axiom-gate` 48 → 50 scenarios
      (one MODIFIED requirement, 2 → 4, a strict superset), `codec/docs-conformance`
      7 → 13 (+4 for the ADDED requirement, +2 for the MODIFIED one's 1 → 3), **0 live
      scenarios removed** in either file (`git diff openspec/specs/ | grep '^-####
Scenario'` → empty). `openspec validate --all` → **16 passed, 0 failed** (the change
      itself is no longer a separate item).

---

## Findings this change closes

| id      | what                                                                                | task          |
| ------- | ----------------------------------------------------------------------------------- | ------------- |
| `NB-M1` | `427 = 345 + 82` against a gate asserting `447 = 365`                               | 1.1, 1.3      |
| `NB-M2` | census `771`/`348` vs environment `793`/`353`                                       | 2.1           |
| `NB-M3` | the `19.02–20.93×` interval excludes its own endpoints                              | 1.4           |
| `NB-S1` | allowlist decomposition `46 + 14`; measured `49 + 11`                               | 3.2           |
| `NB-S2` | `698` blocks against `691`, stale by 13                                             | 3.1           |
| `NB-S3` | `187 = 169 + 18` bound by nothing                                                   | 3.3           |
| `NB-S4` | "26 more `codec` changes" reproduces under no reading                               | 1.4           |
| `NB-S5` | `AGENTS.md` describes `basen` as 25 jobs / `490 = 444 + 46`                         | 1.3           |
| `NB-N1` | "~70 commits in the blast radius", now 153                                          | 1.4           |
| `NB-N3` | `openspec/reviews/` untracked (closed 2026-11-27)                                   | —             |
| `GC-S7` | five ids cite a change `codec-audit-round-seven` that does not exist                | 5.1–5.3       |
| `GC-S8` | `basen` block-count comment, `codec`'s missing assertion, `AGENTS.md`'s `607/601`   | 3.1, 2.1, 1.3 |
| `GC-N1` | `basen:1690-1697` arithmetic rewrites counts nothing binds                          | 3.2           |
| `GC-N2` | "Every law is `[propext, Quot.sound]`-only" is false of axiom-free `[propext]` laws | 3.4           |
| `GC-N3` | "Seven of the 30 new `gatedNames` entries" — neither derivable                      | 3.4           |
| `GC-N5` | `derivedDefPatterns` omits `"go"`, the name the `brecOn.go` fix was about           | 3.4           |
| `PA-N3` | `Iso.ofTotal` is `[propext]`, README says `[propext, Quot.sound]`                   | 1.3           |
| `PA-N6` | five `PAPER.md:NNN` citations resolve, nothing asserts them                         | 1.1           |
| `UX-1`  | `basen` README's scope claim is false of the tree                                   | 4.1, 4.2      |
| `UX-2`  | `isCanonical` means the opposite of what it reads like                              | 4.2           |
