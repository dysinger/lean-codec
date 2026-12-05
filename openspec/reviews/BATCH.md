# The review-remediation batch — six changesets, and the order they land in

Six OpenSpec changesets were authored on 2026-11-28 from the five adversarial reviews in
this directory (`VERIFICATION.md` is the check on those reviews). Together they address
**all 27 MUST findings** and the tractable SHOULD/NITPICK findings; each carries a
"Findings this change closes" table with the id-to-task mapping, so a reader can start
from a finding and reach a task.

## The changesets

**Status 2026-12-04: #1 `docs-truth-closure`, #2 `codec-consumer-surface` LANDED and
ARCHIVED** (`openspec/changes/archive/2026-11-29-docs-truth-closure/`, 17/17; and
`openspec/changes/archive/2026-12-04-codec-consumer-surface/`, 34/34). The next change in
this order is **#5 `gate-universe-closure`** — see "The order" below for why its position
after the first two is the recorded one.

> **Numbering note.** The table's `#` column is the authoring order, not the landing order.
> The landing order is the numbered list under "The order, and why it is not the table's
> order", and it is `docs-truth-closure`, `codec-consumer-surface`,
> `gate-universe-closure`, `paper-attribution-closure`, `performance-honesty`,
> `codec-diagnostics-and-split`. Two changes not in this table also landed in between
> (`basen-consumer-surface`, `codec-manyupto-consumesbyte`); the latter could only archive
> after `codec-consumer-surface` because both ADDED the same requirement. **`openspec list
--json` remains the sole authority on what is open.**

**Status column added 2026-12-04** so the table cannot be read as "six things to do":

| #   | change                        | axis                                        | adds proofs? | gate constants    | status                 |
| --- | ----------------------------- | ------------------------------------------- | ------------ | ----------------- | ---------------------- |
| 1   | `docs-truth-closure`          | a number or sentence nothing reads          | no           | **must not move** | ✅ archived 2026-11-29 |
| 2   | `codec-consumer-surface`      | the six missing definitions `lean-ip` needs | **yes**      | move              | ✅ archived 2026-12-04 |
| 3   | `paper-attribution-closure`   | claims about `PAPER.md` nothing checks      | no           | **must not move** | open 0/15              |
| 4   | `performance-honesty`         | figures no lane produces                    | no           | must not move     | open 0/22              |
| 5   | `gate-universe-closure`       | what the gate cannot see; spec vs code      | **yes**      | move              | **open 0/21 — NEXT**   |
| 6   | `codec-diagnostics-and-split` | failure has no position; files too large    | **yes**      | move              | open 0/26              |

## The order, and why it is not the table's order

**Read the ordinals as positions in the ORIGINAL six, not as "how many remain".** As of
2026-12-04 steps 1 and 2 are **ARCHIVED**, so step 3 is the **next one to start** and
steps 4–6 follow it. A session that reads "third" as "two archives to go" will look for
work that is already done. Marked per step below.

1. **`docs-truth-closure` first.** ✅ **ARCHIVED 2026-11-29** (17/17). It makes each `Axioms.lean` header arm read its own
   prose. Every later change moves gate constants, and this is the change that makes the
   move visible instead of silently stale. Landing it first means 2, 5 and 6 move numbers
   **with a check watching**, and it is also the cheapest (prose and arms, no proofs).
2. **`codec-consumer-surface` second.** ✅ **ARCHIVED 2026-12-04** (34/34). It is the one that unblocks the next library. It
   also _changes_ the numbers that 1 has just made checkable, which is the intended order.
3. **`gate-universe-closure` third — ◀ START HERE.** Position 3 of the original six, and
   the **next change to begin** (0/21). Same repos' gates, and it changes one behaviour (the
   padded base32 block). It must not share a commit with a count change, which is why it
   comes after 1 rather than beside it.
4. **`paper-attribution-closure` fourth.** Independent of the gate; it reuses the
   reader-arm machinery 1 installs, so it is cheaper after 1 than before.
5. **`performance-honesty` fifth.** Independent, but it stamps tables, and a stamped table
   should be taken against a tree whose numbers are already true.
6. **`codec-diagnostics-and-split` last.** It touches every large file. A diff that size
   must not sit under another change's corrections.

**Overlap note (the archive hazard).** 1, 4 and 5 each MODIFY requirements in
`codec/axiom-gate`; 1 and 3 each MODIFY `codec/docs-conformance`; 2 and 6 each MODIFY
`codec`'s "Nondeterministic (backtracking) decoding". Every delta restates the live
scenarios in full and `openspec validate --all` was green before commit — which is the
check that catches the drop, but the **order above is what keeps each delta authored
against a synced spec rather than against a stale one**.

## What is deliberately not in this batch

- **~~`UX-9`~~ — DECIDED BY MEASUREMENT, SCHEDULED, NOT DEFERRED.** The earlier text here
  called it "a decision that may need its own change"; that was avoidance. The reviewer's
  proposed `mapInput` was implemented and measured (`scratch/ux9-*.lean`, three
  `decide`-closed facts): **it is provable and is still the wrong fix** — it widens the
  accepted _value_ set and normalises every `seq` branch. The correct solution is `Normal`
  applied at the **field**, and it closes in `codec-consumer-surface` §6 (five tasks, one
  spec requirement). Evidence: `UX-9-DECISION.md`.
- **A spec-versus-environment checker.** Five spec defects are fixed by hand in 5; a checker
  over prose is a vocabulary, and a vocabulary is a filter that needs its own denominator.
  The reason is recorded rather than the work attempted.
- **A slice-decoder benchmark lane** (`PF-09`'s deeper half). New measurement
  infrastructure, not a number correction; recorded as `performance-honesty`'s open question.
- **Optimisation.** It is worth writing only after `performance-honesty` makes the numbers
  trustworthy, and it should cite that change's re-laned table.

## The honest gap

The audit ran five reviewers on five axes. A sixth — **proof style, docstring quality and
the gate's own maintainability** — was measured only for file size and TODO hygiene
(`codec-diagnostics-and-split` §4–§7 and its last table entry). It was **not** audited
thoroughly, and this batch therefore does not claim to close it. Saying so is the point:
a batch that claimed complete coverage of an axis nobody reviewed would be the defect this
batch exists to fix.
