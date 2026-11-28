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

- [ ] 1.1 Add the reader to `Axioms.lean`'s `headerNumbers`: `IO.FS.readFile` on
      `Axioms.lean` and on `README.md`, extracting each asserted figure by delimiter
      (design D2 — **extract, never restate**). Verify: the `public theorems` figure and
      the `gated`/`allowlisted` row figures are each found and compared.
- [ ] 1.2 Make a **missing** figure a failure, not a skip (design D2). Verify: delete the
      `**447**` from the prose and confirm the build fails saying it could not find it —
      **not** that it passes.
- [ ] 1.3 Correct the measured figures in `Axioms.lean`'s header prose and in
      `AGENTS.md` (`427`→`447` and `345`→`365`; `Iso.ofTotal` is `[propext]` not
      `[propext, Quot.sound]`; `AGENTS.md:604`'s `basen` line — 31 jobs, `764 = 704 + 60`,
      eight gate lines; `AGENTS.md:350`'s `607/601` → `711/704`). Verify: build green
      **because the figures now read right**, and each corrected figure typed wrong by
      one digit fails.
- [ ] 1.4 Delete the figures that no command reproduces (design D4) and replace each
      with a pointer. Verify: `grep` finds no remaining orphans; `openspec validate
    --all` green.

## 2. `codec`: the census asserts, not prints

- [ ] 2.1 Give the `ConstantInfo` census `expected*` constants for `thmInfo`,
      `defnInfo` and the `induct`/`ctor`/`rec`/`quot` split, and make a disagreement
      throw (spec: `codec/axiom-gate` MODIFIED). Verify: `771`→`793`, `348`→`353`;
      mutate one constant by one and confirm the build names it.
- [ ] 2.2 Re-derive the two "two numbers" header cells and bind them. Verify: the census
      log line and the header agree; a one-digit edit fails.

## 3. `basen`: the gate grows the half it lacks

- [ ] 3.1 Assert the block count against `gatedNames` (`711` blocks / `704` names, 7
      extras) instead of stating it in a comment. Verify: mutate the comment by one and
      the build fails naming it.
- [ ] 3.2 Re-derive the theorem-allowlist decomposition and assert **both parts and the
      sum** (design D3): `49 + 11 = 60`, not `46 + 14`. Re-file the three
      `RunThenTail.mk.*` entries on the side the classifier actually puts them and move
      their reason text with them. Verify: change `49` to `48` and the build fails.
- [ ] 3.3 Bind the defs sentence (`187 = 169 + 18`) to the environment rather than
      leaving it a remembered transcription (`basen/Axioms.lean:1649`). Verify: mutate
      `169` and the build fails.
- [ ] 3.4 Correct `basen/Axioms.lean`'s remaining stale prose (`443/454` beside a
      constant of `711`; `607/601` if any; the `derivedDefPatterns` list missing `"go"`
      where `codec` has it). Verify: each corrected number is asserted or deleted.

## 4. `basen`'s README describes the surface that exists

- [ ] 4.1 Correct the scope paragraph (`README.md:33`): the tree **does** contain
      `Nat`-valued codecs (`numeralIso`, `numeralText`). Verify: the corrected sentence
      is checked by an arm or phrased as a pointer (spec scenario "A document's scope
      claim contradicts the tree").
- [ ] 4.2 Add the sections a consumer meets and the README does not mention:
      `numeralIso`/`toNat`/`ofNat`, `numeralText`/`isCanonical`/`isDigitsOnly` and the
      fork between them, and `varint`. Verify: `grep -c numeralText README.md` is no
      longer `0`, and every claim in the new sections is quoted from a passing build.

## 5. The dead finding ids

- [ ] 5.1 Measure whether `codec-audit-round-seven` ever existed
      (`git log --all --diff-filter=D -- '*round-seven*'`, `git log --all -S
    'round-seven'`). Record the answer here.
- [ ] 5.2 Per design D5: recover the change into the archive, **or** rewrite the five
      citations to an id that resolves. Verify: `grep -rn 'round-seven'` in both repos
      returns only ids that `ls openspec/changes/archive/` satisfies.
- [ ] 5.3 Close the gap that let them escape: extend `checks.reviews` (or add a sibling
      arm) to resolve reviewer ids cited **from source and docstrings**, not only from
      the archived ledgers. Verify: cite a fabricated id in a docstring and confirm the
      build fails naming it.

## 6. Integration

- [ ] 6.1 Full recipe in both repos: `lake build` green with the gate lines quoted,
      `openspec validate --all`, `nix build .#checks.aarch64-darwin.formatting`. Verify:
      the theorem counts are **unchanged** (`447`/`764`) — this change cannot move them.
- [ ] 6.2 Sync the delta, re-run the scenario diff, archive per the workflow.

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
