# Round seven's findings, and what closed each one

**Why this file exists.** The source and `README.md` cite findings as
`` `codec-audit-round-seven` GC-04 ``, `R7-05`, `SHOULD-2` and so on. There is **no
`codec-audit-round-seven` change** in `openspec/changes/archive/` and never was — its
commits landed **directly** after `codec-audit-round-six` was archived on 2026-11-07,
in `086cd9f` (the gate holes) and `ed111d3` (the prose and figures), with no change
directory authored between them. So every citation of that change resolved to nothing.

`codec/docs-conformance` requires "A reviewer finding is resolvable from the
repository", and `checks.reviews` enforces it — but only over the **archived ledgers**
it is told to read, and these ids are cited from **source and docstrings**, which that
check did not scan (`GC-S7`). This file is the missing record: one row per cited id,
with what it found, the commit that closed it, and where the fix lives. `checks.reviews`
now reads it (`docs-truth-closure` §5.3).

**The numbering is off by one and that is not a typo.** `codec-audit-round-six` is the
sixth audit _change_, and its ledger states plainly: "the change is `round-six` and the
ids are `R7-nn`. The next review's ids will be `R8-nn` in a change called `round-seven`."
That change was never written; the seventh review's fixes went straight onto `master`.
So `R7-nn` (in `round-six`'s ledger) and `GC-nn`/`N-nn`/`SHOULD-n`/`NITPICK-n` (here)
are the **seventh review round**, and `codec-audit-round-eight`'s `R8-nn` are the
**eighth**.

| id          | what it found                                                                                                                                                                                                                                          | closed by                     | where the fix lives                                                       |
| ----------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ | ----------------------------- | ------------------------------------------------------------------------- |
| `GC-01`     | the stated-footprint arm filtered with `nm.getPrefix == Codec` (immediate children) while six sibling arms use `isPrefixOf`, silently removing 139 public declarations before the docstring was read and hiding a false claim on `Codec.Bytes.ext_iff` | `086cd9f`                     | the footprint arm's prefix predicate; `Axioms.lean`                       |
| `GC-02`     | `Codec.Suffix.hle` is a `Prop`-field projection gated as a law while its six siblings were allowlisted; the prose said "all six"                                                                                                                       | `086cd9f`, `217b7e5`          | `propProjections`'s seventh entry, and `scripts/gen-axioms.lean`'s mirror |
| `GC-03` †   | `basen`'s `derivedDefPatterns` carried six dead entries, including `"brecOn.go"` (a name's last component is `go`, never `brecOn.go`)                                                                                                                  | `086cd9f` (ported)            | `lean-basen`'s `derivedDefPatterns` and the def-classifier audit          |
| `GC-04`     | `propProjections` had no **completeness** arm, so a projection added to nothing was un-gated; the arm below now walks the environment for bare `Expr.proj` bodies                                                                                      | `086cd9f`, `217b7e5`          | `Axioms.lean`'s `propProjections` completeness check                      |
| `GC-06`     | `codec`'s `exclusions` had no staleness arm (`basen` gained one in round six), so an exclusion naming a deleted theorem was invisible                                                                                                                  | `086cd9f`                     | `Axioms.lean`'s `exclusions` staleness arm                                |
| `GC-07` †   | a `def` that gains a gated law must leave `definitionSurfaceAllowlist`, or the reason beside it silently becomes false; the allowlist could only ever grow                                                                                             | `086cd9f` (ported to `basen`) | the `both` arm in `lean-basen`'s def-coverage check                       |
| `GC-10` ‡   | **REFUTED.** A reviewer proposed printing `mentioned.length`; measured 311, not 115, because `mentionedByGated` is every constant used, not the public-def subset. The subtraction was kept and the reason recorded                                    | `086cd9f`                     | `Axioms.lean`'s def-coverage commentary                                   |
| `SHOULD-1`  | `README`'s `[S4]` gave `Iso.foldr`'s type as an erasure that is not a valid one; now a `#check`                                                                                                                                                        | `ed111d3`                     | `README.md`                                                               |
| `SHOULD-2`  | `[S2]` cited `[D6]`'s typeclass-to-value move, but the paper's `print` is a top-level function over a newtype, never a class method                                                                                                                    | `ed111d3`                     | `README.md`                                                               |
| `SHOULD-3`  | `sepBy`'s obligation count, overclaimed by the previous round's own fix                                                                                                                                                                                | `ed111d3`                     | `README.md`, `Codec/Combinators.lean`                                     |
| `SHOULD-5`  | the porter paragraph said the laws are unconditional; scoped to the soundness family with the uniqueness hypotheses named                                                                                                                              | `ed111d3`                     | `README.md`                                                               |
| `N-02`      | `arrayRead`'s cold "11–12 ns/step" removed: one read per call divided by `n` implies ~45,000 ns for a read the burst measures at ~65                                                                                                                   | `ed111d3`                     | `README.md`'s performance section                                         |
| `N-03`      | "`decodeArray` step`12" removed: priced below the`idealCursor`loop (15) it must contain — the arithmetic impossibility`Bench.lean` names                                                                                                               | `ed111d3`                     | `README.md`                                                               |
| `N-04`      | `1.9×` over `fastEncodeRepeat` was measured over the slow route; corrected to `1.6×`                                                                                                                                                                   | `ed111d3`                     | `README.md`                                                               |
| `NITPICK-1` | `[D4]`'s caption was an _instantiation_, not `ignore` itself                                                                                                                                                                                           | `ed111d3`                     | `README.md`                                                               |
| `H-04`      | a sentence about what a `nix` snapshot contains was unqualified, and false for the bare `nix-build` path (same defect `R7-30` fixed in the template)                                                                                                   | `ed111d3`                     | `AGENTS.md`                                                               |
| `R7-05` †   | `basen`'s def-table sum check read `a - b + b ≠ a`, false for every pair of `Nat`s — dead code that read exactly like the live theorem-side sum beside it                                                                                              | `codec-audit-round-six`       | `lean-basen`'s def-coverage arm                                           |

**Markers.** `†` = cited only from `lean-basen`'s source (`codec`'s build cannot
read that tree, so `checks.reviews` accepts the row without a `codec` citation).
`‡` = recorded here from the closing commit's message only, with no live source
citation — it is the round's one **REFUTED** finding and it is kept so the
refutation is not re-derived. Every other row must be cited from `codec`'s own
source, in both directions.

**Ids cited from `lean-basen`** (`GC-03`, `GC-07`, and the `R7-nn` family) resolve
**here**, because `lean-basen` has no `openspec/` directory at all. That is why this
file is the single record and not one per repository.
