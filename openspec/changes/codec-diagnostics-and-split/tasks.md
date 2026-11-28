# Tasks — `codec-diagnostics-and-split`

**Last in the batch.** It touches every large file; a diff that size must not sit under
another change's corrections.

**The gate discipline is complete for every new declaration**, and for the splits the gate's
constants must be **unchanged** — a move renames nothing, so `447`/`764` and the footprint
distribution are identical before and after. **Recording that diff is the first task of each
split**, because "a pure move is invisible to the gate" is a claim to test.

`lean-codec` §1–§6; `../lean-basen` §2, §7. Commit per section, both repos in one session.

---

## 1. `codec`: the diagnostic face

- [ ] 1.1 Add `ParseError { cursor : Nat, byte : Option UInt8 }` and
      `decodeWholeOneBytes? : (… ) → Except ParseError α`, derived from `decodeArray`'s
      candidate list (design D1). Verify: `#print axioms` clean; it is a fold over the
      existing list, not a new recursion.
- [ ] 1.2 Prove the agreement with `decodeWholeOneBytes` in both directions (spec scenario).
      Verify: `[propext, Quot.sound]`-only; the `Except.error`/`none` split is the statement.
- [ ] 1.3 Prove the cursor is the **furthest reach**, not the first failure (spec scenario).
      Verify: a probe with two candidates failing at different offsets reports the further.
- [ ] 1.4 Pin 1.1–1.3 and re-derive the constants. Verify: green; delete a `gatedNames`
      entry and confirm three arms name it.

## 2. `basen`: the rejection reason

- [ ] 2.1 Add `inductive Reason | notInAlphabet | leadingZero | blank | tooLong | overflow`
      and `readNumeralDigits?` over `readNumeralDigits`. Verify: `[propext, Quot.sound]`-only.
- [ ] 2.2 Prove `readNumeralDigits?_toOption` — the enumerating reader's `.toOption` is the
      existing reader (design D3). Verify: both directions; this is what makes the enum the
      same function.
- [ ] 2.3 **A vocabulary is a filter**: write one probe per constructor, so a constructor no
      input reaches is visibly dead (design D3). Verify: six probes, six constructors, six
      distinct results; paste them.
- [ ] 2.4 Pin 2.1–2.2 and re-derive. Verify: green.

## 3. `codec`: the naming convention

- [ ] 3.1 Apply the convention of design D4 across the decoder family in **one** commit,
      with the old names kept as aliases. Verify: `#check` on every old name resolves; no
      theorem's statement changes.
- [ ] 3.2 Rename `decodeFullArray` → the head-marked name and state the commitment in its
      docstring. Verify: the trap is visible at the point of choice, not only in the README.
- [ ] 3.3 Document the `?`-means-`Except` departure (design D2), since it inverts Lean's
      convention. Verify: stated where a consumer meets the family.

## 4. Split `Codec/Sound.lean`

- [ ] 4.1 Record `lake build`'s gate output **before** the split. Verify: pasted here.
- [ ] 4.2 Split at the soundness/uniqueness seam (design D5), re-exporting from `Sound.lean`.
      Verify: build green.
- [ ] 4.3 Record the gate output **after** and diff it against 4.1. Verify: identical —
      `447`, the footprint distribution, every count. A difference means the split was not a
      move.

## 5. Split `Codec/Packed.lean`

- [ ] 5.1 Before/after gate diff as in 4.1–4.3.
- [ ] 5.2 Extract the whole-input entry points (including §1's diagnostics) to
      `Packed/Whole.lean`. Verify: green, identical gate output.

## 6. Split `Codec/Combinators.lean`, and move the alphabet helpers

- [ ] 6.1 Before/after gate diff as above.
- [ ] 6.2 Extract the `ConsumesByte`/`Rel` laws to `Combinators/Laws.lean`. Verify: green,
      identical gate output.
- [ ] 6.3 Move `upperBytes`/`isBlank` and the pre-pass helpers from `basen` to `codec`'s
      ASCII surface with re-export (design D6). Verify: `basen`'s imports unchanged and it
      still builds; no declaration renamed.

## 7. Factor `BaseN/Base32.lean` and `Base64.lean`

- [ ] 7.1 **Measure the duplication first**: `diff` the two files and count identical hunks
      per region. Record the number — the design does not assume how much is shared.
- [ ] 7.2 Before/after gate diff.
- [ ] 7.3 Extract the shared block/tail machinery to `BaseN/Padded/Block.lean`, bottom-up,
      building after each extraction so an import cycle appears at once rather than at the
      end. Verify: green at every step; identical gate output at the end.
- [ ] 7.4 If the measurement shows the shared part is small, **do less**: record what was
      measured and factor only that. A factoring that invents an abstraction over two
      coincidentally-similar files is worse than two large files.

## 8. Integration

- [ ] 8.1 Full recipe in both repos: `lake build`, `lake build bench`, `openspec validate
  --all`, `nix build .#checks.aarch64-darwin.{formatting,bench,gate-lines}`. Verify:
      green, counts quoted.
- [ ] 8.2 Re-run the `lean-ip` probes from `openspec/reviews/api-consumer-fit.md`'s appendix
      and count the glue. Verify: recorded; compare with `codec-consumer-surface` §6.2.
- [ ] 8.3 Sync the delta, re-run the scenario diff, archive.

---

## Findings this change closes

| id      | what                                                                                                   | task                                 |
| ------- | ------------------------------------------------------------------------------------------------------ | ------------------------------------ |
| `UX-8`  | failure is a bare `Option`; no diagnostic can be built on it                                           | 1.1–1.4, 2.1–2.3                     |
| `UX-6`  | two decoders both named `decode…` disagree, one a trap                                                 | 3.1–3.2                              |
| `UX-15` | `decodeFullArray`/`decodeOne` are live traps reachable by autocomplete                                 | 3.2                                  |
| `UX-11` | `manyUpTo`/`decodeTakeWhile` return the empty run first, so `.head?` is wrong for both                 | 1.1 (the same `.head?` discipline)   |
| `UX-12` | `RunThenTail.decodeFull` takes `head?` with no multiplicity bound                                      | `gate-universe-closure` §5           |
| `UX-17` | three definitions on the wrong side of the two-repo split                                              | 6.3                                  |
| `UX-18` | the same `Nat` means three different things across three modules                                       | 3.3 (documented with the convention) |
| `UX-19` | `decodeFull` is four functions in two repos at three semantics                                         | 3.1–3.2                              |
| `UX-20` | `byteConsumesByte` and friends are not where a consumer looks                                          | 6.2                                  |
| `UX-21` | the `ℕ`-in-the-type convention is unstated                                                             | 3.3                                  |
| `UX-22` | the axiom discipline does not extend to what a consumer must prove                                     | 2.3 (the vocabulary probes)          |
| `CS`    | `Sound.lean` 1984, `Packed.lean` 1934, `Combinators.lean` 1537, `Base32.lean` 4080, `Base64.lean` 3522 | 4–7                                  |

## Deliberately not scheduled, with the reason

- **`UX-9`** (the pre-pass's read side does not compose with its write side) — **DECIDED BY
  MEASUREMENT and scheduled**, not deferred: it closes in `codec-consumer-surface` §7, which
  lands the field-level `Iso` over `Normal` plus the `upperByte` move it needs. §6.3 here
  finishes the move. The decision and its three `decide`-closed probes are in
  `openspec/reviews/UX-9-DECISION.md`. Recorded here only so a reader of this change knows
  where it went.
- **`UX-13`** (`varintValue` cannot distinguish truncated from empty) — this is `UX-8`'s
  pattern applied to `basen`'s varint; §2's enum is the mechanism, and extending it to
  varint is a follow-on once the mechanism has settled.
- **`UX-14`** — closed by `codec-consumer-surface` §3.3 (the "start here" docstring).
- **Proof-style and docstring-quality findings** (the axis this batch's sixth reviewer would
  have covered, and which did not run) — **not yet audited**. Recorded as the honest gap in
  this batch rather than invented: three of five reviewers ran on the first dispatch and the
  code-cleanliness axis was measured directly for size and TODO hygiene only.
