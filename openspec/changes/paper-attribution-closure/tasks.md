# Tasks — `paper-attribution-closure`

**No proof and no definition changes.** The theorem counts are `447`/`764` before and
after; if any task moves them, the task is mis-scoped.

**The rule this change exists to obey:** a false attribution is worse than a missing
theorem, because a theorem's absence is discoverable and a wrong attribution is cited as
settled. Every task below is a correction of _what is attributed_, not of _what is true_.

`lean-codec` only, except task 4 (a `basen` record addition). Commit per section.

---

## 1. `[W3]` — the refutation is `codec`'s, and the paper is not credited

- [ ] 1.1 Measure and record: `grep -c huniq PAPER.md` and
      `grep -n 'huniq\|productive' PAPER.md`. Verify: the output is pasted here, and it
      shows the paper makes no such conjecture.
- [ ] 1.2 Rewrite `[W3]` (`README.md:1093-1103`): delete "the paper conjectured `huniq`
      derivable and Lean refutes it"; state that `PAPER.md` has no `huniq` and that
      `codec` needs one, proving it does not follow from the properties the paper does
      impose. Verify: the new sentence attributes nothing to the paper that `PAPER.md`
      does not contain.
- [ ] 1.3 Correct the citation to the theorem whose docstring carries the claim
      (`huniq_not_derivable_full`, not `huniq_not_derivable`, per
      `Codec/Sound.lean:1567-1573`). Verify: `#print axioms` clean; the cited theorem's
      docstring states what `[W3]` says it states.

## 2. `[D9]`/`[D10]` — filed in the package that owns them

- [ ] 2.1 Measure: `grep -rn 'ServesDigits\|IsRadix\|numeralIso' Codec/` → expect 0.
      Verify: recorded here.
- [ ] 2.2 Add a departures section to `../lean-basen/README.md` (or `CHANGELOG.md`, the
      file the decision names) carrying `[D9]`/`[D10]` with their text unchanged except
      for the owning package's name. Verify: the entries are true of `basen`.
- [ ] 2.3 Replace them in `codec`'s `README.md` with a one-line pointer to `basen`'s
      record. Verify: `codec`'s departures list contains only `codec` entries; the
      pointer resolves.

## 3. `[S6]` and `[D7]` — the obstruction is termination

- [ ] 3.1 Re-run the escape: confirm the mutual-inductive construction elaborates
      (`scratch/`, from `reviews/paper-adherence.md`'s `pa_probe24`). Verify: it compiles;
      `[S6]`'s "fails the universe check" is therefore false.
- [ ] 3.2 Re-run the termination obstruction (`pa_probe18`): confirm the paper's `driver`
      is rejected by the termination checker at `step = some`. Verify: the error is pasted
      here.
- [ ] 3.3 Rewrite `[S6]` and `[D7]` **together** (design D3) to state the termination
      obstruction in both places, with a cross-reference, and to record that the
      mutual-inductive escape elaborates. Verify: neither anchor now states a false
      impossibility, and the two agree.

## 4. The arm

- [ ] 4.1 Add the citation arm (design D4): for each anchor claiming a paper citation,
      assert the quoted passage occurs in `PAPER.md`, and that the cited declaration's
      docstring carries the claim. Verify: it passes on the corrected text.
- [ ] 4.2 Make a **missing** quote a failure (design D4). Verify: delete the quoted phrase
      from `PAPER.md` in a scratch copy (or point the arm at a copy) and confirm the build
      fails naming the anchor — **not** that it passes.
- [ ] 4.3 Assert the five `PAPER.md:NNN` line citations resolve (design D5): each line
      number is within the file and the cited line contains the quoted fragment where one
      is given. Verify: shift `PAPER.md` by one line and confirm the build names the
      citation.
- [ ] 4.4 Mutation-test the arm both ways: remove a quote from the README and confirm the
      arm still passes (it no longer claims a citation); restore it wrong and confirm it
      fails. Verify: recorded.

## 5. Integration

- [ ] 5.1 Full recipe: `lake build` in both repos, `openspec validate --all`,
      `nix build .#checks.aarch64-darwin.formatting`. Verify: green; theorem counts
      **unchanged** (`447`/`764`).
- [ ] 5.2 Sync the delta, re-run the scenario diff, archive.

---

## Findings this change closes

| id      | what                                                                                                                                                                 | task     |
| ------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------- | -------- |
| `PA-M1` | `[W3]` attributes to the paper a `huniq` conjecture `PAPER.md` never makes (`grep -c` → 0), and cites a theorem for a claim its own docstring says it does not carry | 1.1–1.3  |
| `PA-M2` | `[D9]`/`[D10]` are `lean-basen` departures filed in `codec`'s "every place `codec` departs"                                                                          | 2.1–2.3  |
| `PA-S2` | `[S6]`'s "mutual-inductive escape fails the universe check" is falsified by ten lines                                                                                | 3.1, 3.3 |
| `PA-S3` | `[D7]` omits the decisive reason: the paper's `driver` does not terminate                                                                                            | 3.2, 3.3 |
| `PA-N6` | five `PAPER.md:NNN` citations resolve; nothing asserts them                                                                                                          | 4.3      |

## Related findings filed elsewhere, not here

| id                                 | why not here                                                                                                                                                                                                                                            |
| ---------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `PA-N3`                            | `Iso.ofTotal`'s footprint is a measured count → `docs-truth-closure`                                                                                                                                                                                    |
| `PA-S1`                            | `[D6]`'s reason vs `Codec.lean`'s header — both are _reasons for a choice_, and the measurement shows the header is right; folded into `[D6]`'s rewrite in a later docs pass, recorded in `paper-attribution-closure`'s archive notes so it is not lost |
| `PA-S4`                            | `[D4]`↔`[S3]` cross-reference gap; a reading fix, not an attribution defect — same later pass                                                                                                                                                           |
| `PA-S5`                            | `[S3]`'s two unreconciled totals — a count, so `docs-truth-closure` §1.4                                                                                                                                                                                |
| `PA-N1`, `PA-N2`, `PA-N4`, `PA-N5` | wording only; each is a sentence that is true and awkward. Recorded in the report, deliberately not scheduled: a change that exists to fix false claims should not spend its budget on true clumsy ones                                                 |
