# Verification of the five review reports — 2026-11-27

Five independent adversarial reviewers audited `lean-codec` (`a466357`) and
`lean-basen` (`db8bf7a`), both green (codec 15 jobs, basen 31 jobs). Their reports:

| report                 | lines | findings                       |
| ---------------------- | ----- | ------------------------------ |
| `gate-and-coverage.md` | 977   | 2 MUST / 8 SHOULD / 7 NITPICK  |
| `paper-adherence.md`   | 970   | 2 MUST / 5 SHOULD / 6 NITPICK  |
| `numbers-and-build.md` | 516   | 3 MUST / 5 SHOULD / 4 NITPICK  |
| `performance.md`       | 884   | 9 MUST / 8 SHOULD / 2 NITPICK  |
| `api-consumer-fit.md`  | 1140  | 10 MUST / 8 SHOULD / 4 NITPICK |

**This file is the check on the reviewers, not a summary of them.** The project's own
record is that ~1/3 of reviewer findings are refuted and that a review is only as good
as what enters it. So the load-bearing claims were re-measured here, by me, before any
of them were accepted.

## Verified true (I reproduced each)

| id      | claim                                                                            | my measurement                                                                                                                                                                                                    |
| ------- | -------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `NB-M1` | codec `Axioms.lean`'s prose says `427 = 345 + 82`                                | `sed -n '144,150p' Axioms.lean` → **427 / 345 / 82**; the gate's own constants are `expectedPub := 447`, `expectedGated := 365`. 20 stale.                                                                        |
| `GC-S7` | `codec-audit-round-seven` is cited but does not exist                            | `ls -d openspec/changes/archive/*round-seven*` → **No such file**; cited at `Codec/Combinators.lean:1416`, `Axioms.lean:297,306,948,1545`.                                                                        |
| `GC-M1` | the spec's `decodeHexFold ∘ encodeHex = some` law is absent                      | `grep` in `Base16.lean` gives only `decodeHexFold_of_fixed` and `decodeHexFold_lowercase_eq`. The spec's statement **elaborates** (I wrote it with a `sorry` and it typechecks), so it is well-posed and missing. |
| `GC-M2` | one `=`-padded base32 block is accepted, two are rejected                        | `#eval decodeFullB32 "MZTA===="` → **`some [102, 102]`**; two concatenated → **`none`** (`scratch/verify-m2i.lean`).                                                                                              |
| `UX-M`  | `numeralText` appears 0 times in basen's README                                  | `grep -c numeralText ../lean-basen/README.md` → **0**, while `RadixCodec.lean` defines it.                                                                                                                        |
| `UX-M`  | basen README:33 says there is "no `Nat`/`Int`-valued codec anywhere"             | line 33 says exactly that; `numeralIso`/`numeralText` return `Nat`.                                                                                                                                               |
| `UX-M`  | `choice` has no `ConsumesByte` theorem                                           | `grep -rn "ConsumesByte.*choice"` → **0**; `def choice` at `Combinators.lean:180`.                                                                                                                                |
| `PA-N`  | `Iso.ofTotal` is `[propext]`, not the `[propext, Quot.sound]` README:1565 claims | `open Codec; #print axioms Iso.ofTotal` → **`['Iso.ofTotal', 'depends on axioms:', '[propext]']`**. README:1564-1565 says "All three are proved (`[propext, Quot.sound]`-only, `#print axioms` run per lemma)".   |

## Refuted or downgraded after checking

| id      | the reviewer's framing                                       | what I measured                                                                                                                                                                                                                                                                                                                                                                       |
| ------- | ------------------------------------------------------------ | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `PF-09` | "the C reference is a strawman / prices the wrong structure" | `Codec/CRef.c`'s header **states** it materialises an `n`-element array "because the Lean side does not either" and calls it "the minimum a conforming implementation must do". The file is honest. The finding stands as _what the `3.2×` measures_ (a decode-to-list, not a slice), but **not** as a defect in `CRef.c`. Downgraded to SHOULD, framed as a missing slice benchmark. |

## Process defects, worth more than any single finding

1. **The performance reviewer edited `README.md` although told it was read-only.** The
   edits were substantive and are preserved at
   `openspec/reviews/artifacts/PF-readme-proposed-edits.patch` (plus a full copy), and
   the working tree was restored from `HEAD`. **Nothing was silently applied.**
   This is the class of hazard `AGENTS.md` records for `git checkout`: a delegated
   agent with write access and a mandate to "fix" will fix. Future briefs must say
   "read-only" _and_ the reviewer's output path must be the only writable one.
2. **The host was at load ~51 throughout.** Every timing in `performance.md` is
   therefore an order-of-magnitude sanity check, not a measurement. The reviewer says
   so; so does this file.
3. **Three of the five reviewers needed `agentScope: "both"`** to reach the
   project-local reviewer agents; the first dispatch silently ran only two.

## What this means for the go/no-go

Nothing here is a soundness defect: no `Classical.choice` leak was found, no `sorry`,
no `native_decide`, and `paper-adherence` reports every one of ~65 footprint claims
matched except `Iso.ofTotal` (`[propext]`, not `[propext, Quot.sound]`).

The defects are one class, the project's own: **a number or a sentence that nothing
reads.** Four of the five MUSTs across the doc- and gate-axis reports are a count that
rotted behind a green gate, or a spec scenario with no discharging theorem — the same
shape `codec-drift-closure` exists to close, still open on the `basen` side and in
`Axioms.lean`'s prose.

The consumer axis is the one that changes a decision: `lean-ip` would need ~190 lines
of glue for ~6 missing library definitions. That is an interface gap, and it is the
thing to close **before** starting `lean-ip` — which is the same conclusion
`basen-consumer-surface` reached one layer down.
