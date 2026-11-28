# Tasks — `performance-honesty`

**No proof and no definition changes.** Theorem counts are `447`/`764` before and after.

**The hard constraint, stated once at the top because it is the way this change fails:**
the reviewer's numbers were taken at **host load 32–51** and are **not** replacement
stamps. Every stamped figure here is either re-run on an idle host, or committed with its
load stated. Rereading a loaded run as a stamp is the defect this change exists to close.

`lean-codec` §1–§3 and §5; `lean-basen` §4. Commit per section, both repos in one session.

---

## 1. `codec`: figures that no lane prints

- [ ] 1.1 `AGENTS.md`'s `137 / 117 / 91 ns/op` triple: `grep -rn '137\|per-step' Bench.lean`
      and `grep -n 'ns/op' Bench.lean` to confirm no lane prints it. Record the output.
      Verify: the grep shows one unit and no division.
- [ ] 1.2 Replace the triple with a quotation of the lane (design D1) and delete the
      per-step derivation, or move it beside the row it derives from. Verify: every
      remaining figure is one `grep` finds in a lane's output.
- [ ] 1.3 Re-derive the four non-reproducing intervals the reviewer named
      (`4.0–6.4`, `1.8–1.92`, `~3–4`, the encode ratio `1.9×`) from their own tables.
      Verify: each endpoint is a cell of the table that states it, or the interval changes
      to the values.
- [ ] 1.4 The `19.02–20.93×` interval (`README.md:2096`): its four listed intermediates are
      `18.98 / 20.31 / 19.56 / 20.92` — the range must contain them or be stated as the
      unrounded derivation. Verify: both derivations agree on what is inside, and the
      sentence says which one it quotes.
- [ ] 1.5 Delete the cells that no lane emits (`packedCands (per step)`'s `430–650`,
      the `32 MiB/s` encode figure that contradicts the 66–73 the program prints) and mark
      them `see note` as three rows above already are. Verify: `grep` for each cell returns
      only the note.

## 2. `codec`: the ratios and the yardstick

- [ ] 2.1 Restate the `10.22–11.31×` headline as the per-byte quantity (design D3), with
      both divisions shown (`10674/4096`, `14113/512`, then `/8`). Verify: a reader can
      follow the arithmetic to `1.3–1.4×` without leaving the paragraph.
- [ ] 2.2 Label the steps-to-steps form as "one decode against eight passes", so it is not
      available to be read as per-byte work. Verify: the sentence states both operands.
- [ ] 2.3 Add the paragraph (from `artifacts/PF-readme-proposed-edits.patch`, reviewed and
      **not** applied unexamined) that states what the `3.2×` measures: Lean-vs-a-decode-to-list,
      and that a slice decoder is the consumer's real comparison. Verify: `CRef.c`'s
      honesty is not impugned — it is a fact about what the number prices.
- [ ] 2.4 Re-price the three named causes (design D5): each is priced by a row, or demoted
      to a hypothesis with its test named. Verify: no cause is stated as priced without a
      row that prices it.
- [ ] 2.5 Record the slice-decoder lane as a **follow-on open question**, not as work in
      this change. Verify: `design.md`'s Open Question and a pointer in the README agree.

## 3. `codec`: the bench's vintage is checked

- [ ] 3.1 Add `bench-vintage` as a flake check (design D4): the table's stamped vintage
      SHALL be at least as new as the last change to the modules it measures. Verify: it
      passes today; move the vintage back by one commit and it fails naming both.
- [ ] 3.2 If the sandbox cannot read `.git`, **fail closed**: require the vintage in a
      committed file the sandbox reads, rather than silently passing (design D4). Verify:
      the check cannot pass without reading the stated vintage.
- [ ] 3.3 Re-run the bench on an **idle** host (record `uptime` before and after) and
      restamp the tables, or state the load and cite this change. Verify: every stamped
      table carries its load or its idle-ness, and the vintage check passes.
- [ ] 3.4 Mutation-test each changed measurement for **non-invariance** (the repo's own
      rule): a row whose measurement cannot vary with the call index is a `measure`
      defect. Verify: recorded per row changed.

## 4. `basen`: the varint lane

- [ ] 4.1 Correct `BaseN/Bench.lean:946-950`: the buffer is **five** bytes with an `0x05`
      terminator, not nine; and either add the per-step print or drop the "printed both
      ways" claim. Verify: the comment's buffer matches the literal, and every unit claimed
      is printed.
- [ ] 4.2 Hoist `CRefVarint.c`'s output allocation out of the timed window (design D2), or
      bring the Lean side's in — one of the two, not a caveat. Verify: both sides' output
      materialisation is on the same side of the window.
- [ ] 4.3 Measure and **print** the harness floor (`burstLane` with `fun _ => 7`) beside
      the rows it affects. Verify: the floor appears in the lane's output.
- [ ] 4.4 Re-run and restate the varint comparison: keep the fold-vs-single-pass result
      (robust at ~1.45× across six runs) and restate or withdraw the C comparison. Verify:
      no conclusion is drawn from a gap below the printed floor.
- [ ] 4.5 Correct `lean-basen/CHANGELOG.md`'s conclusions accordingly; quote the lane.
      Verify: every figure is one the lane printed in the run this change made.

## 5. Integration

- [ ] 5.1 Full recipe in both repos: `lake build`, `lake build bench`, `openspec validate
    --all`, `nix build .#checks.aarch64-darwin.{formatting,bench,gate-lines}`. Verify:
      green, with the counts quoted.
- [ ] 5.2 `checks.gate-lines` regenerated if any quoted gate line moved. Verify: green
      without hand-editing.
- [ ] 5.3 Sync the delta, re-run the scenario diff, archive.

---

## Findings this change closes

| id      | what                                                                                                               | task            |
| ------- | ------------------------------------------------------------------------------------------------------------------ | --------------- |
| `PF-01` | `benchVarint`'s `ns/op` figures are not what the adjacent comment says; `AGENTS.md` quotes a triple nothing prints | 1.1–1.2, 4.1    |
| `PF-02` | `CRefVarint.c` allocates inside the window; the Lean side does not                                                 | 4.2             |
| `PF-03` | `packedCands`' proof-term rebuild is called "priced" and has never been priced                                     | 2.4, 1.5        |
| `PF-05` | the `10.22–11.31×` headline compares one decode against eight passes                                               | 2.1–2.2         |
| `PF-06` | `"~3–4×"` is the padded-range defect in the bullet that documents it                                               | 1.3             |
| `PF-08` | the encode throughput cells have no lane, and the one that exists contradicts them                                 | 1.5             |
| `PF-09` | the C reference is honest but the wrong yardstick for the consumer                                                 | 2.3, 2.5        |
| `PF-10` | the `packedCands` burst lanes are cross-lane with the rows priced against them                                     | 2.4             |
| `PF-11` | `Bench.lean` is 19 days behind the tree                                                                            | 3.1–3.3         |
| `PF-12` | the varint lane cannot separate its three rows                                                                     | 4.3–4.5         |
| `PF-13` | `benchBurst` keeps one call per burst, so `ns/op` is a windowed mean                                               | 4.3, 3.4        |
| `PF-15` | the ~190 ns harness floor is invisible and dominates small-`n` rows                                                | 4.3             |
| `PF-17` | three cells quote a program the bench no longer is                                                                 | 1.5             |
| `PF-18` | `README:2121` calls a 2-candidate decode `49.55–51.04 ns/step`                                                     | 1.3             |
| `PF-19` | `encodeArray`'s docstring shows `s₁ ++ s₂` as if free                                                              | 2.4             |
| `NB-M3` | the `19.02–20.93×` interval excludes its own intermediates                                                         | 1.4             |
| `PF-04` | the per-step `decodeArray` list is billed at ~20× its size                                                         | 2.4             |
| `PF-07` | the cell-derived interval's upper end is a cross-run pair                                                          | 1.3             |
| `PF-14` | the `TEMPORARY` ISO 8601 lane is documented only in a raw output file                                              | 1.5             |
| `PF-16` | the 55 MB binary and the 15-minute default run                                                                     | 3.4 (note only) |
