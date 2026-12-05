# Tasks — `gate-universe-closure`

**This change adds laws**, so the gate discipline is complete: every new declaration needs
its `#guard_msgs` block **and** its `gatedNames` entry in the same commit, and the constants
move.

**§4 is a behaviour change and lands alone** — it must not share a commit with a count
change, because a bad guard and a bad count together are indistinguishable in the diff.

`lean-codec` §1–§2; `../lean-basen` §3–§5. Commit per section, both repos in one session.

---

## 1. `codec`: the census is asserted

- [ ] 1.1 The `ConstantInfo` census (`Axioms.lean:43,44,50`): give `thmInfo`, `defnInfo`
      and the `induct`/`ctor`/`rec`/`quot` split each an `expected*` constant and throw on
      disagreement (spec: `codec/axiom-gate` MODIFIED). Verify: mutate each constant one at a
      time and confirm the build names it.

      **RE-MEASURED 2026-12-04, do not use the old pair.** This task used to say
      `thmInfo 771`→`793`, `defnInfo 348`→`353`. Those `from` values were a measurement of a
      tree two changes old; the gate now prints **`thmInfo 819`, `defnInfo 365`** (quoted from
      the census line, `lake build`). **Do not paste either figure** — run the gate and read
      the `constant kinds` line, which is the only current source. The `→` targets were a
      prediction and were never derivable from a command; treat "the number moves by the
      declarations this change adds" as the check, not an arithmetic target.

- [ ] 1.2 Bind the two "two numbers" header cells to the census they restate. Verify: a
      one-digit edit to either fails.

## 2. `codec`: a name filter reports what it removes

- [ ] 2.1 Add the `isInternalDetail` per-pattern census on **both** sides (spec ADDED): the
      theorem count, the def count, per pattern, plus the count of patterns matching
      nothing — all asserted. Verify: the `basen` figure (1025 theorems / 165 defs) is
      measured, not transcribed.
- [ ] 2.2 Make the audit read the **unfiltered** walk (design D2, `GC-N7`). Verify: the
      audit's universe grows as expected; it now reports what the filter removed.
- [ ] 2.3 Mutation-test both: widen a pattern and confirm the build names the pattern and
      its new count; add a dead pattern and confirm the "matches nothing" assertion fires.
      Verify: recorded with the two failure messages.
- [ ] 2.4 Document what the 1025 are, since a reader comparing them to 704 gated will
      otherwise assume the gate covers a tenth of the library (spec scenario). Verify: the
      header says it.

## 3. `basen`: the same census, and the composition the spec promises

- [ ] 3.1 Port 2.1–2.3 to `basen/Axioms.lean`, including the missing `"go"` pattern
      (`GC-N5`). Verify: `basen`'s pattern list matches `codec`'s where the namespaces
      agree, and the difference is documented.
- [ ] 3.2 Re-derive the allowlist decomposition and assert **both parts and the sum**
      (design, `NB-S1`): `49 + 11 = 60`. Re-file the three `RunThenTail.mk.*` entries on
      the side the classifier puts them, moving their reason text. Verify: change `49`→`48`
      and the build fails.
- [ ] 3.3 Prove `decodeHexFold ∘ encodeHex = some` (design D3), as `decodeHexFold_encodeHex`
      plus its `upperBytes` helper. Verify: `[propext, Quot.sound]`-only; the spec scenario
      "The conforming decoder inverts the encoder" is now discharged.
- [ ] 3.4 Pin 3.1–3.3 and re-derive the constants. Verify: green, block count and def count
      both asserted.

## 4. `basen`: the padded block (ALONE — behaviour change)

- [ ] 4.1 Re-measure: `b32BlockApply "MZTA===="` → `some [102,102]`; `decodeFullB32` one
      block → `some`, two → `none`; and `decodeRepeat b32BlockElem`'s decomposition is
      `[(\[], t)]`. Verify: pasted here.
- [ ] 4.2 Attempt option (a) (design D4): a guard in `decodeFullB32` rejecting a lone
      padded block, plus a rejection law. Verify: it rejects that shape and **accepts every
      input `encodeB32` can emit** — prove that, do not sample it.
- [ ] 4.3 If (a) cannot be stated without weakening `decodeFullB32_char_via_type`, switch to
      (b): state the acceptance and prove the law that says so. Record the reason here.
      Verify: the characterization law is still true under whichever option landed.
- [ ] 4.4 Update the spec scenario so the accepted language is stated (spec ADDED). Verify:
      the one-block and two-block cases are both predicted by the stated rule.
- [ ] 4.5 Pin the new law(s). Verify: green. **This commit contains no count correction.**

## 5. `basen`: the `arity` field gains its law

- [ ] 5.1 Re-measure that both `RunThenTail` equality laws are green under an arbitrary
      `arity` (flip `1`→`2` and observe which proof breaks). Verify: recorded.
- [ ] 5.2 Add the law: a decoded tail's length is within `arity` (spec MODIFIED). Verify:
      `[propext, Quot.sound]`-only; flipping `arity` now breaks the **law**, and the
      message says so, rather than breaking an unrelated proof.
- [ ] 5.3 Correct the `_members`/cross-list attribution in the spec (design D6). Verify: the
      spec credits each law with what it catches; a scenario names the mutation each refuses.

## 6. Integration

- [ ] 6.1 Full recipe in both repos: `lake build`, `openspec validate --all`, formatting.
      Verify: green, gate lines quoted, counts moved and asserted.
- [ ] 6.2 Re-run the cross-list mutations from the archived `basen-consumer-surface` §3
      record and confirm each still fails naming the law it did. Verify: recorded.
- [ ] 6.3 Sync the delta, re-run the scenario diff, archive.

---

## Findings this change closes

| id      | what                                                                                     | task     |
| ------- | ---------------------------------------------------------------------------------------- | -------- |
| `GC-M1` | `basen`'s spec promises `decodeHexFold (encodeHex bs) = some bs`; no such theorem exists | 3.3      |
| `GC-M2` | a lone `=`-padded base32 block is accepted as data; nothing states it                    | 4.1–4.4  |
| `GC-S1` | `isInternalDetail` removes 1025 theorems / 165 defs, unreported                          | 2.1, 3.1 |
| `GC-S2` | `RunThenTail.arity` constrained by no law                                                | 5.1–5.2  |
| `GC-S6` | the spec credits `_members` with a mutation only the cross-list law sees                 | 5.3      |
| `GC-N5` | `derivedDefPatterns` omits `"go"`, the name the `brecOn.go` fix was about                | 3.1      |
| `GC-N7` | the audit's own filter is the hidden one it audits                                       | 2.2, 3.1 |
| `NB-S1` | the allowlist decomposition is `49 + 11`, not `46 + 14`                                  | 3.2      |
| `NB-S2` | "698 blocks against 691" — stale by 13                                                   | 3.1      |
| `GC-N1` | `basen:1690-1697`'s arithmetic rewrites counts nothing binds                             | 3.2      |

## Filed elsewhere, noted so they are not lost

- `GC-S3` (`numeralText` has no consumer) — `codec-consumer-surface` §6.2.
- `GC-S4` (`trimFor_isCanonical`'s docstring states a different law) — **this change's §5
  does not cover it**; it is a docstring-versus-statement defect of the same shape and is
  recorded here for `codec-consumer-surface`'s §5, where `isReduced`'s rename touches the
  same declaration.
- `GC-S5` (`decodeFull_spec`'s converse hypothesis) — a design question about whether the
  hypothesis is inhabited where a caller needs it; recorded, not scheduled, because it is not
  a false claim.
- `GC-S8`, `GC-N2`–`GC-N4`, `NB-S3`–`NB-S5` — `docs-truth-closure`.
