# Tasks — `codec-manyupto-consumesbyte`

**This change adds proofs, so the gate discipline is complete:** every new public
declaration needs its `#guard_msgs` footprint block **and** its `gatedNames` entry **in
the same commit**, and `expectedPub`/`expectedGated` and the header table move with them.

Current gate, read from the build rather than from this line: **`447 = 365 + 82`**, defs
`143 = 118 + 25`.

**Every new law is `#print axioms`-checked and must be `[propext, Quot.sound]`-only.**

One repository: everything here is `lean-codec`.

---

## 1. The gate hole (`P1`), which §2's proof would otherwise be hidden by

- [x] 1.1 Add `CodecAxioms.isValueRecursion` to `Axioms.lean` and use it at the **root**
      of `isBareProj`, excluding `brecOn` / `recOn` / `rec` / `casesOn` / `fix` / `below`.
      Verify: `lake build` green; `Codec.seqConsumesByte` and every other existing
      declaration keep its classification (the validity arm is the check).
- [x] 1.2 Mutation-test 1.1: remove the exclusion and confirm the **completeness** arm
      fails naming the `brecOn`-rooted theorem. **VERDICT: it does not fire, and that is
      the honest result.** After §2.1 wrote `choiceConsumesByte` as a `by induction`,
      `scratch/mut-brecon.lean` reports **0** theorems reclassified by the exclusion —
      it is **dead code** on today's tree, and §1.3/the arm's docstring say so rather
      than claiming a mutation test that does not fire.
- [x] 1.3 Record the measured safety envelope in the arm's docstring: 260 bodies match
      the six names, 14 bare projections exist, **0** are hidden. Verify: the numbers are
      the ones the probe printed, and the docstring says which command produced them.
- [x] 1.4 Record the **refuted** alternative in the same docstring — dropping the
      `bvar`/`fvar` leaves from `isProjOfHyp` — with the five names the validity arm
      rejected it on. Verify: the note says "refuted by the validity arm", not "considered".

## 2. The three facts that are true

- [x] 2.1 Add `choiceConsumesByte` to `Codec/Combinators.lean` beside `Rel_choice` — the
      witness `decodeWholeOne`/`decodeWhole` need for an alternation. Verify: it compiles,
      `#print axioms` is `[propext, Quot.sound]`-only, and `decodeWholeOne` applies to a
      `choice`-built codec that previously needed a hand-written witness (show it in
      `scratch/`).
- [x] 2.2 Add `not_optionalConsumesByte` (and state that `maybe` is the alias, so no
      second theorem is owed). Verify: `[propext, Quot.sound]`-only, and the docstring
      says _why_ it is false rather than only that it is.
- [x] 2.3 Add `countZero_decode` — `decode (count 0 p) s = [([], Suffix.id m s)]` — the
      antecedent of 2.4. Verify: `[propext, Quot.sound]`-only, and its docstring says it
      is a **definitional restatement** (`simp only […]; rfl`), not a law, because
      AGENTS.md's rule about `rfl` theorems applies.
- [x] 2.4 Add `not_manyUpTo_consumesByte` (`¬ ConsumesByte (manyUpTo n p)` for all
      `n`). Verify: `[propext, Quot.sound]`-only, **green**;
      and record in the docstring that `List.range (n + 1)` starts at `0`, which is the
      one-character difference that produced the false `1 ≤ n` premise.
- [x] 2.5 State the consequence at `manyUpTo`'s definition: no `ConsumesByte` at any
      `n`, so `decodeWholeOne`/`decodeWhole` are unreachable for it; a whole-input
      bounded repetition wants `count n p` or a run value. Verify: the docstring says so
      **beside** the existing shortest-first ordering warning, and names both alternatives.
- [x] 2.6 Pin 2.1–2.4 (blocks + `gatedNames`) and re-derive every gate constant.
      Verify: `lake build` green; the header table, the census, the footprint counts and
      the vocabulary counts all move together; delete one `gatedNames` entry and confirm
      the build fails naming it.

## 3. The documents that carried the false premise

- [x] 3.1 ~~Correct `codec-consumer-surface`'s spec delta~~ — **DONE**, in this change's
      authoring session: the scenario _"A bounded repetition's witness has a lower bound,
      stated"_ is now _"…has no witness at any bound"_, and the requirement's prose gained
      the no-repair case. Verify: `grep -c "1 ≤ n" specs/codec/spec.md` in
      `codec-consumer-surface` returns only the corrected paragraph's explanation.
- [x] 3.2 ~~Correct its `design.md` D1~~ — **DONE**: D1 now records the correction, the
      measurement and the consequence. Verify: it names `not_manyUpTo_consumesByte`.
- [x] 3.3 ~~Correct its `tasks.md` 1.2 and the `UX-5` row~~ — **DONE**: 1.2 asks for the
      `¬` theorem, and `UX-5b` is a new row. Verify: `openspec validate --all` is clean.

## 4. Archive

- [x] 4.1 **Land `codec-consumer-surface` FIRST, this change SECOND.**
      Both deltas ADD a requirement of the same name (the `ConsumesByte`-derivability
      one). `codec-consumer-surface` §1 adds
      `choiceConsumesByte`/`not_optionalConsumesByte`; this change adds
      `not_manyUpTo_consumesByte` and the corrected `manyUpTo` scenario. Archiving this
      change first would create the live requirement, after which
      `codec-consumer-surface`'s ADDED block would **fail validation** against a spec
      that already has it.
      **RESOLVED 2026-12-04** in `codec-consumer-surface` §7.4. Measured: `diff` of the
      two deltas' shared block is **identical** for the first four scenarios, and this
      change adds two (`A projection-shaped gate does not hide a structural recursion`,
      `A removal that is measured is reported`), so this change's text is the **union**.
- [x] 4.2 **Land `codec-consumer-surface` §1 against THIS change's spec text.** §1's
      own spec delta must be re-pointed at the text this change lands (the corrected
      `manyUpTo` scenario, not the `1 ≤ n` one). Concretely: when §1 is implemented,
      `codec-consumer-surface/specs/codec/spec.md`'s version of the requirement must be
      **replaced** by the text this change ships, and the union of scenarios checked by
      hand — this delta has 6, §1's has 4, and the union is what the live requirement
      must carry.
      **DONE 2026-12-04.** No hand-merge was needed: the shared block was byte-identical
      (`diff` clean, lines 5–57), so **this change's** 6-scenario text was appended to
      `openspec/specs/codec/spec.md` verbatim, and the 4-scenario ADDED block was removed
      from `codec-consumer-surface/specs/codec/spec.md`.
- [x] 4.3 Sync and archive §1, then sync and archive this change; run
      `openspec validate --all` after **each** archive. Verify: after both,
      `openspec/specs/codec/spec.md` carries the requirement **once**, with every
      scenario from both deltas present, and validation passes.
      **DONE — but as `skip_specs`, not as a second archive.** Once the union text went
      live via §1, this change had **no** remaining delta, and `openspec` correctly
      refuses a change with zero deltas. Setting `skip_specs: true` is the honest
      encoding: the spec behaviour this change asked for **is live**, and this change's
      remaining content is the implementation proof. `openspec validate` reports
      `skip_specs is set … zero deltas accepted`. Live spec checked: the requirement
      appears **once**, with all **6** scenarios.
- [x] 4.4 If the ordering in 4.1/4.2 turns out to be impossible (e.g. §1 lands with its
      old text), archive this change's delta **into §1's** rather than as a second
      ADDED — a MODIFIED block against a requirement §1 created, with the scenario
      count checked against the live text first, per `AGENTS.md`'s archive hazard.
      **Not needed** — §1 had not been synced (the requirement was absent from the live
      spec), so the union landed cleanly as one ADDED. Recorded because a future reader
      will otherwise re-check whether the MODIFIED route was taken.

## Findings this change closes

| id      | what                                                                                       | task    |
| ------- | ------------------------------------------------------------------------------------------ | ------- |
| `UX-5b` | `manyUpTo` has no `ConsumesByte` at any `n`; the `1 ≤ n` premise was false                 | 2.4     |
| `P1`    | `isBareProj` classified a `List.brecOn`-rooted structural recursion as a bare projection   | 1.1–1.4 |
| `P2`    | two of the session's own claims were wrong (omega "broken"; `…_of_pos` reported as landed) | 3.1–3.2 |

**`P2` is recorded rather than closed** because the correction is the record: `omega` is
sound, and it refuses `(0 : Nat) < n + 1 → False` because that goal is false. A tactic
refusing a false goal is a tactic working.
