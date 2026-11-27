# Tasks

> ## ✅ ALL 16 TASKS DONE, SPEC SYNCED, ARCHIVED
>
> **`openspec list --json` reports `status: "complete"`, 16/16.** §1–§2, §3 and §4 are
> landed in `../lean-basen`; §5 is verified; **the spec delta is synced** (see
> "Sync" below) and the change is **archived**. There is no open work in it.
>
> **The sync, measured (2026-11-24, this repo `36488a1`).** The scenario diff was re-run
> on the live spec **before** writing: `4 -> 6`, `2 -> 3`, `4 -> 5` with **0 live scenarios
> dropped** across the three MODIFIED requirements, plus one ADDED with 3 scenarios. After
> the merge `spec/basen` is **19 requirements / 75 scenarios**, every delta requirement and
> scenario present, and `git diff -U0` on the main spec is **120 insertions, 0 deletions**.
> `openspec validate --all` **12 passed, 0 failed**; `checks.…formatting` green.
>
> **One defect the sync introduced and validate caught**: carrying the delta's
> `## ADDED Requirements` header into the main spec puts every later requirement outside
> `## Requirements`, where validate/list/archive cannot see it. Removed in the same commit.
> Carry this one: a merge script that copies whole blocks will copy section headers too.
>
> **The next change is an owner decision** — see `AGENTS.md`'s "After this change" section.
> Do not start `lean-ip`/`lean-text` from this file.
>
> ### What landed, so you do not re-derive it
>
> |               |                                                                                                                                  |
> | ------------- | -------------------------------------------------------------------------------------------------------------------------------- |
> | **gate**      | `basen` **`764 = 704 + 60`** theorems, **`187 = 169 + 18`** defs, 31 jobs; footprints `568 + 87 + 49 = 704`; `#print` blocks 711 |
> | **§1–§2**     | `../lean-basen` `2790651`, `032d019`; review fixes `7505989`, `17f35de`                                                          |
> | **§3**        | `../lean-basen` `0343787`, `029a077`, `26fe006`, `bdea948`                                                                       |
> | **§4**        | `../lean-basen` `d1fd3dd`, `db8bf7a`                                                                                             |
> | **this repo** | `35a24b3`, `e71665c`, `f809632`, `c5c8e84`                                                                                       |
> | **`codec`**   | **untouched** — `lake build` still 15 jobs, `git diff HEAD -- Codec/` empty                                                      |
>
> ### The one thing that wasted time in §4, and how not to repeat it
>
> **I stopped twice to ask a question the repo already answered.** `design.md` D3 said
> `isCanonical b ds := trimFor b ds = some ds` _and_ that `"007"` — which `trimFor`
> collapses to `"7"` — was canonical. Those conflict; the code was written to the
> definition. **`README.md`'s `[S7]` and the live spec's "Three spellings are one value"
> scenario both settle it**: a canonical representative is a **fixed point**, so `"007"`
> and `" 7"` are _variations that reach_ it, not it. The definition and both documents
> agreed; only D3's parenthetical and §4.2's two expected values were wrong. **Fix the
> sentence, not the definition** — and grep the project's own documents before asking.
>
> ### Two plan defects this session corrected, both by measurement
>
> 1. **§4.2's expected values.** `isCanonical 10 "007"` and `isCanonical 10 " 7"` are
>    **`false`**, not `true` (measured; see the §Findings entry, now RESOLVED).
> 2. **The `Run` enumeration is two lists, not one of seven.** §3.5 shipped 5 + 2 plus a
>    cross-list law; the delta's scenario still said "exactly seven members" and was
>    rewritten in §5.1.
>
> ### What still must not be re-decided (all measured, all recorded)
>
> - **D2:** the padded pair gets `RunThenTail`, **not** a `Run` — `Run.decodeFull`'s
>   codomain over `List UInt8` is `Option (List (List UInt8))`. Fields **flattened**; a
>   nested `Run` does not reduce.
> - **D3:** the contract is the **`some`-form** over two named predicates; the original
>   biconditional is false on `"007"`.
> - **`Perm` leaks `Classical.choice`** under `decide`; the cross-list law is an equality
>   for that reason.
> - **Derive byte vectors with `String.toList`**, never by hand.
>
> Every number above came from a command run in this session.

Two repositories. **Code** lands in `../lean-basen`; **this change and the spec delta** live
in `lean-codec`. Each part is a self-contained set of commits in both repos — do not end a
session with one side committed and the other not.

Every new public declaration needs its `#guard_msgs` footprint block **and** its
`gatedNames`/`definitionSurfaceAllowlist` entry **in the same commit**. `Axioms.lean`'s
header constants are `744 = 689 + 55` (theorems) and `173 = 157 + 16` (defs) at `17f35de`;
they move with every addition and are **re-derived from the build's own error output**,
never pasted.

---

## 1. The five unpadded `Run` values — ✅ DONE

## 2. The enumeration — ✅ DONE

_(Both landed at `../lean-basen` `2790651`, `032d019`, plus review fixes `7505989`,
`17f35de`. See §Landed for what was measured and what was corrected.)_

---

## 3. The padded pair: `RunThenTail` (✅ DECIDED — implement, do not re-decide)

**D2 is resolved. Shape (b) — a `Run`-shaped value — is FALSIFIED by the types**: a
`Run (List UInt8)` has `decodeFull : Option (List (List UInt8))`, a list of blocks, while
every base's committed decoder returns `Option (List UInt8)`. Do not re-open this.

- [x] 3.1 Copy `../lean-basen/scratch/es-3.1-runthen-tail-rfl.lean`'s `RunThenTail`
      structure and its `decodeFull`/`encode` into `BaseN/Common.lean` (beside `Run`).
      **Keep `elem`/`step`/`tail`/`htail`/`arity` FLATTENED** — a nested `blocks : Run α`
      field was tried and does not reduce under `rfl`. Verify: the file's own two
      `example`s still close by `rfl` in a scratch probe importing `BaseN`. **Do NOT edit
      `Run` itself.**
- [x] 3.2 Add `b32ThenTail` and `b64ThenTail` to `BaseN/Base32.lean` / `Base64.lean`,
      transcribed from the same probe. Verify: `#check` resolves; `lake build` green.
- [x] 3.3 Prove the equality to the committed decoders —
      `RunThenTail.decodeFull b64ThenTail s = decodeFullB64 s` and the b32 twin. The
      probe proves both by **`rfl`**; **report the proof's size in the commit message**.
      Verify: `#print axioms` is `[propext, Quot.sound]`-only; flipping the `arity` bound
      from `1` to `2` breaks the proof.
- [x] 3.4 Pin every new declaration from 3.1–3.3 and re-derive the gate constants and the
      universe table. Verify: `lake build` green with no `header numbers` failure; mutate
      one `gatedNames` entry and confirm the build fails naming it.
- [x] 3.5 Add the **second** asserted list for the padded pair to
      `BaseN/RunInstances.lean` — `runThenTailInstances` + `_names` + `_length` (`= 2`) +
      `_members`, mirroring the five-list's three laws (design D4) — **plus a cross-list
      law** asserting the two lists' names are disjoint and together name exactly the
      seven bases. Verify: delete the b32 entry → build fails; change `_length` to 3 →
      build fails; remove `"b64"` from the cross-list's expected set → build fails.
- [x] 3.6 Record the decided shape and the reason in `BaseN.lean`'s docstring, replacing
      the current "they keep their own `decodeFullB32`/`B64` entries" paragraph. Verify:
      the new text states the _codomain_ reason (`Option (List (List UInt8))` vs
      `Option (List UInt8)`) — not "different shape", which `#check` refutes.
- [x] 3.7 Record in `CHANGELOG.md`: what landed, the gate lines quoted from the build, the
      proof sizes, and that shape (b) was falsified. Verify: every number is one you ran.

**Stop point.** Green gate, seven bases each with a named whole-input entry, in two
asserted lists.

---

## 4. The strict numeral reader (✅ DECIDED — implement, do not re-decide)

**D3 is resolved. The original contract — `numeralText b ds = toNat b ds ↔ trimFor b ds =
some ds` — is FALSE on `"007"`.** `trimFor` collapses `"007"` to `[55]`, so the right-hand
side is false while the left is `none`. Do not re-open this.

The measured table (radix 10, from the built library — **re-run it, do not copy it**):

| input   | `trimFor 10` | `toNat 10` |
| ------- | ------------ | ---------- |
| `"7"`   | `some [55]`  | `some 7`   |
| `"007"` | `some [55]`  | `some 7`   |
| `" 7"`  | `some [55]`  | `none`     |
| `"  7"` | `some [55]`  | `none`     |
| `""`    | `none`       | `some 0`   |
| `"0"`   | `some [48]`  | `some 0`   |

> **Derive byte vectors with `String.toList`, never by hand.** In the last session both a
> worker and the owner mistyped one: `[32,53,55]` is `" 57"`, not `" 7"` (which is
> `[32,55]`). That mistake made a correct README look wrong for half a session.

- [x] 4.1 Re-measure the six rows above with a probe in `../lean-basen/scratch/` using
      `String.toList`, and confirm each against the table. Verify: all six agree, or you
      have found a defect — in which case **STOP AND REPORT** with the disagreement.
- [x] 4.2 Add `isCanonical b ds := (trimFor b ds).isSome`-free form
      (`trimFor b ds = some ds`) and `isDigitsOnly b ds` (canonical **and** no blank) to
      `BaseN/RadixCodec.lean`, beside `trimFor`/`normF`. Verify: `#eval` shows
      `isCanonical 10 "007" = true`, `isCanonical 10 " 7" = true`,
      `isDigitsOnly 10 "007" = false`, `isDigitsOnly 10 " 7" = false`,
      `isDigitsOnly 10 "7" = true`.
- [x] 4.3 Prove `isDigitsOnly → isCanonical` and state the equivalences (design D3). Verify:
      `#print axioms` `[propext, Quot.sound]`-only.
- [x] 4.4 Add `numeralText : Nat → List UInt8 → Option Nat` using `isDigitsOnly`, and prove
      the **`some`-form** contract:
      `numeralText b ds = some n ↔ isDigitsOnly b ds = true ∧ toNat b ds = some n`.
      Verify: `#print axioms` clean; a mutation making `numeralText` fall through to `toNat`
      breaks it; `#eval numeralText 10 "007" = none`, `" 7" = none`, `"7" = some 7`,
      `"" = none`.
- [x] 4.5 Pin 4.2–4.4 and re-derive the gate constants. Verify: `lake build` green.
- [x] 4.6 Document the two predicates in `BaseN.lean` and `CHANGELOG.md`, stating the fork
      plainly: the quotient absorbs leading zeros and leading blanks; the strict reader's
      narrower predicate accepts neither. Verify: neither document claims one is "stricter"
      than the other — they are different predicates (design D3).

---

## 5. Integration and spec conformance

- [x] 5.1 Re-read each MODIFIED requirement in `specs/basen/spec.md` against the live
      requirement in `openspec/specs/basen/spec.md` and confirm every live scenario is
      restated (the archive hazard: a MODIFIED block replaces the requirement wholesale).
      Verify: a scenario-by-scenario count recorded here, showing no live scenario dropped.
- [x] 5.2 Run the full recipe in both repos. Verify: `../lean-basen` `lake build` green with
      its gate lines; this repo `openspec validate --all` (12/12); `nix build
'.#checks.aarch64-darwin.formatting'` green.
- [x] 5.3 Record any `codec` finding found while doing §3–§4 under §Findings below,
      **without acting on it**. Verify: the section exists and names them or says none.

## Workflow follow-up — ✅ SYNCED, THEN ARCHIVED

**Done 2026-11-24, this repo `36488a1`.** Both steps below were run against the live spec
as it stood, not against the §5.1 landing text.

- Sync: delta merged into `openspec/specs/basen/spec.md`. Diff re-run before writing →
  `4 -> 6`, `2 -> 3`, `4 -> 5`, **0 dropped**; ADDED requirement `3` scenarios. After:
  `19 requirements / 75 scenarios`, `120 insertions, 0 deletions`, `validate --all`
  **12/12**, formatting green.
- Archive: `/opsx-archive`, after which `openspec validate --all` was re-run.

**The step that is easy to get wrong**, measured here: a merge that copies whole
requirement blocks copies the delta's `## ADDED Requirements` section header with the last
block, and every requirement after it then sits outside `## Requirements` — invisible to
`validate`, `list` and `archive`. `validate --all` caught it (1 failed); it is not a
warning.

---

### §4.1 measured, and it agrees with the table

Re-run this session at `../lean-basen/scratch/es-4.1-rerun.lean` (every byte vector from
`String.toList`, printed alongside): `"7"` → `[55]`, `"007"` → `[48,48,55]`, `" 7"` →
`[32,55]`, `"  7"` → `[32,32,55]`, `""` → `[]`, `"0"` → `[48]`. All six `(trimFor 10, toNat
10)` pairs agree with the table in §4 above, so there is no defect to report — and
**the first item of the §Findings entry below was found by the same probe family.**

### §4.2–§4.6 — LANDED 2026-11-24 (`../lean-basen` `d1fd3dd`, `db8bf7a`)

**Gate: `764 = 704 + 60` theorems, `187 = 169 + 18` defs, 31 jobs.** Was `755 = 695 + 60`,
`184 = 166 + 18`. Footprints `568 [propext, Quot.sound] + 87 [propext] + 49 axiom-free =
704`; `#print` blocks `711`. Every new law is `[propext, Quot.sound]`-only.

**Landed:** `isCanonical`, `isDigitsOnly`, `numeralText` in `BaseN/RadixCodec.lean`, with
nine laws — `isCanonical_iff`, `isDigitsOnly_iff`, `isDigitsOnly_implies_isCanonical`,
`trimFor_isCanonical`, `numeralText_spec` (the `some`-form), and four literal witnesses
(`"007"`, `"7"`, `" 7"`, `""`). `BaseN.lean` and `CHANGELOG.md` document the two
predicates and the fork.

**Two expectations in §4.2 were false, and the plan was corrected rather than the code.**
`isCanonical 10 "007"` and `isCanonical 10 " 7"` measure **`false`**, not `true` —
`trimFor` collapses both to `[0x37]`, so neither is a fixed point. `README.md`'s `[S7]`
and the live spec say the same thing independently; the analysis is in §5 below.

**Mutations run, none committed:** `numeralText` := `toNat` breaks `numeralText_spec` and
three witnesses; deleting a `gatedNames` entry fails three gate arms naming it.

### §5.1 — scenario conformance, counted

Measured by script over `openspec/specs/basen/spec.md` (live) against the delta, per
MODIFIED requirement. **Zero live scenarios dropped:**

| requirement                                                         | live | delta | live dropped |
| ------------------------------------------------------------------- | ---- | ----- | ------------ |
| The `basen` bases are `Codec` values                                | 4    | 6     | **0**        |
| One package covers all seven bases                                  | 2    | 3     | **0**        |
| A number is its canonical numeral modulo information-free variation | 4    | 5     | **0**        |

The fourth (ADDED) requirement, "A base's whole-input decoder is reachable without
assembling its witness", has 3 scenarios and no live counterpart — it is new.

**Three spec faults found by reading the delta against the code, and fixed:**

1. **`The `Run` enumeration cannot silently shrink` said "exactly seven members" in one
   list.** §3.5 shipped **two** lists (5 + 2) plus `allInstances_cover`, so that scenario
   was false of the code. Rewritten as "The run-value enumeration cannot silently shrink",
   stating both lists and the cross-list assertion; the requirement prose says two lists
   and gives the reason a sum-typed single list is refused.
2. **"The difference is a proved equivalence between the two predicates"** — false:
   `isDigitsOnly_implies_isCanonical` is one-directional and a converse would be false.
   Restated as an implication, with the reason.
3. **The contract was called "a biconditional" with an `isSome`-shaped gloss** ("yields
   the same number as the lax fold exactly when..."). Rewritten to the **`some`-form**
   the code actually proves, and to say why an `isSome` form does not satisfy it.

### §5.2 — the full recipe, both repos

| command                                        | result                                                                           |
| ---------------------------------------------- | -------------------------------------------------------------------------------- |
| `../lean-basen` `lake build`                   | green, **31 jobs**, 8 gate lines, `764 = 704 + 60`, defs `187 = 169 + 18`        |
| `../lean-basen` `lake build bench`             | green, **58 jobs** (build only; the value checks are run by `nix build .#bench`) |
| `lean-codec` `lake build`                      | green, **15 jobs** — unchanged, no `Codec/` edit                                 |
| `openspec validate --all`                      | **12 passed, 0 failed** (long-requirement warnings only, pre-existing repo-wide) |
| `nix build .#checks.aarch64-darwin.formatting` | **green** (took one fix: a markdown indent in the rewritten scenario)            |

### §5.3 — `codec` findings

**None.** `git status --short` in this repo shows no `Codec/` change, `git diff --stat HEAD
-- Codec/` is empty, and `lake build` here is still 15 jobs — the same job count as before
the change, which is the measurement that no `codec` module moved. Nothing in §3 or §4
needed a `codec` edit: `Run`/`RunThenTail` are `basen` values over `codec`'s existing
primitives, and the numeral reader is stated over `basen`'s own `trimFor`/`toNat`.

**One `codec`-shaped lesson, recorded but not acted on** (it is a `basen` fact, not a
`codec` defect): `Perm` on a `List String` leaks `Classical.choice` under `decide` here.
That is `basen`'s §3 finding and is recorded in that repo's `CHANGELOG.md`; it is noted
here only so a reader of the spec delta knows why `allInstances_cover` is an equality
rather than a `Perm`.

### §4.2–§4.4 resolved without asking — the plan was wrong, not ambiguous

**The earlier stop on `isCanonical 10 "007"` was unnecessary and is withdrawn.** I had
reported it as a fork needing an owner decision. It is not one: `README.md`'s `[S7]`
(`lean-codec README.md:1009-1027`) and the live spec's "Three spellings are one value"
scenario (`openspec/specs/basen/spec.md:645-651`) both settle it, and they agree with the
definition and with the measurement. The quotient **reifies a canonical representative**,
so a canonical form is a **fixed point** of `trimFor`; `"007"` and `" 7"` **collapse to**
`[0x37]` and are therefore not canonical. D3's parenthetical and §4.2's two values were
wrong; the definition, `[S7]` and the spec were right, and the code needed no change.

`isCanonical 10 "007" = false`, `isCanonical 10 " 7" = false`, `isDigitsOnly 10 "007" =
false`, `isDigitsOnly 10 " 7" = false`, `isDigitsOnly 10 "7" = true` — all measured, all
what shipped.

## §Landed

### §3 (2026-11-24, `../lean-basen` `0343787`, `029a077`, `26fe006`, `bdea948`)

**Gate: `755 = 695 + 60` theorems, `184 = 166 + 18` defs, 31 jobs.** Was `744 = 689 +
55`, `173 = 157 + 16`. Footprints `559 [propext, Quot.sound] + 87 [propext] + 49
axiom-free = 695`; `#print` blocks `702`.

**Landed:** `BaseN.Common.RunThenTail` (flat `elem`/`step`/`tail`/`htail`/`arity`, with
`decodeFull` the composition by definition and `encode` the block layer); `b64ThenTail`
and `b32ThenTail` with `b64ThenTail_decodeFull` / `b32ThenTail_decodeFull`, **each one
tactic line (`intro n s; rfl`)**, `[propext, Quot.sound]`-only; `runThenTailInstances`
with `_names`/`_length`/`_members`, plus `allInstances_cover`.

**Four findings worth carrying:**

1. **`Perm` leaks `Classical.choice`.** `allInstances_cover`'s first draft stated
   coverage as `(runNames ++ runThenTailNames).Perm [...]`. `decide` closes it and the
   result reports `[propext, Classical.choice, Quot.sound]` — a dependent inductive over
   a list. Replaced by the concatenation equality: same force, additionally pins order,
   and `[propext, Quot.sound]`-only. Found on the law before it shipped, by `#print
axioms` on the draft.
2. **`NamedRunThenTail` needs `Type 1`, not `Type`** — `RunThenTail` bundles `Codec`
   values, so `String × RunThenTail (List UInt8) : Type 1`. Same shape as `NamedRun` in
   §2, and the same error message.
3. **`List.disjoint` does not exist** in this toolchain. Disjointness is stated as
   `runNames.all (fun n => !runThenTailNames.contains n) = true`, which `decide` closes.
4. **Delete-the-b32-entry is the case one list could not catch.** `_members`' remaining
   conjunct stays true, and only `allInstances_cover` (plus the literal in `_length`)
   refuses. That is the measured value of the cross-list law.

**Mutations run, all fail the build, none committed:** delete the `b32` entry → `_names`,
`_length`, `_members`, `allInstances_cover`; `_length` `2` → `3` → `_length`; drop
`"b64"` from the cross-list literal → `allInstances_cover`; `b64ThenTail`'s `arity`
`1` → `2` → `b64ThenTail_decodeFull` at `Base64.lean:894`; delete
`b32ThenTail_decodeFull` from `gatedNames` → three arms naming it.

**Not done in §3, by design:** `RunThenTail.rel`. `Run` carries the least-fixpoint
relation as a fourth interpretation; `RunThenTail` carries `decodeFull`/`encode` only.
No task asked for it and nothing consumes it; recorded here rather than added silently.

### §1–§2 (2026-11-24, `../lean-basen` `2790651`, `032d019`; review fixes `7505989`, `17f35de`)

**Gate: `744 = 689 + 55` theorems, `173 = 157 + 16` defs, 31 jobs.** Was `741 = 686 + 55`,
`167 = 151 + 16`.

Landed: `bitRun`/`quartetRun`/`octRun`/`digRun` (four one-line records, zero new
mathematics) and `BaseN/RunInstances.lean` with `runInstances` (`List (String × Sigma (fun α
=> Run α))`), `runInstances_names`, `runInstances_length` (`= 5`), `runInstances_members`.
The preferred `Sigma` shape worked; the `List Nat` fallback was **not** used. Scope is
**five, not seven** — Base32/64 have no `Run` (see D2).

**Four findings worth carrying:**

1. **The gate refused the four allowlist entries.** A `def` named in a gated theorem's
   _type_ is "mentioned", and an allowlist entry beside a mention is the
   reason-goes-false defect the `both` arm exists to catch. The gate decided, not the task
   text.
2. **`NamedRun` needs `Type 1`, not `Type`** — `Sigma (fun α => Run α)` is `Type 1`.
3. **The three new laws are `rfl` but report `[propext, Quot.sound]`,** not "no axioms":
   the list is over a `Sigma` whose equality relates `Codec` values. A `rfl` over a
   structure is not the same claim as a `rfl` over a `Nat`.
4. **`runInstances_members` cannot catch a mutation made _inside_ a `Run` value** — both
   sides read the same constant. It catches a **substitution at a slot**, which fails at
   term construction (`RunInstances.lean:106`), before the theorem is created. The
   CHANGELOG originally attributed that failure to the law; corrected.

**Mutations run, all four fail the build, none committed:** delete `("oct", …)` → caught by
`_names`, `_length` and the `decide` on the index bound; rename `"oct"` → `"bogus"` →
`_names` only; substitute `hexRun` → `bitRun` at index 4 → term construction; asserted
length `5` → `6` → `_length`.

**Review fixes (`7505989`, `17f35de`) — four prose defects, no code defect:**

- `Axioms.lean:61` said "693 blocks against 676 `gatedNames`, the six extra are `eq_def` for
  `digitTail`, `isDigits`, `strip`, `varintRun` and `natGroups`". Real: **696 vs 689, seven
  extras** = 3 `Codec.*` + 4 in-namespace `eq_def` (`digitTail`, `isDigits`, `strip`,
  **`varintPass`**). `varintRun.eq_def`/`natGroups.eq_def` are allowlist-only and carry **no
  block**.
- `Axioms.lean:52` claimed a "sixth axiom-free `#print` block for `varintRun.eq_def`". No
  such block exists.
- The allowlist header row said **54** against an asserted **55** (stale since before §1;
  `git show HEAD~2` proves it) and the decomposition said `eq_def ×16` where the list has
  **17**. Now `46 suffix-dropped + 9 hand-reviewed = 55`.
- `BaseN.lean` gave "different shape" as why Base32/64 lack a `Run`. `#check` refutes it:
  `decodeFullB64 : {n} → Bytes n → Option (List UInt8)` has the _same_ argument shape as
  `Run.decodeFull`'s tail. The honest ground is the **codomain** (see D2).

### §3 / §4 — why they stopped, and what resolved them

Both hit a STOP condition, correctly, and **neither was an owner decision**:

- **§3** — design D2 chose a `Run`-shaped value and forbade editing `Common.Run`. Measured:
  the two are incompatible. Resolved in **D2** (revised): `RunThenTail`, shape (a).
- **§4** — design D3's biconditional is false on `"007"`. Resolved in **D3** (revised):
  two named predicates, contract in the `some`-form.

Two claims from the §3/§4 session were **checked and refuted** before acting on them:
`trimFor 10 "007"` **does** collapse to `[55]` (the session said it did not), and
`trimFor_none_toNat_none` lives in `RadixCodec.lean:1880`, **not** in `RadixTie.lean` (so no
import cycle exists).

## §Findings

_(append here, do not act on it)_

### 2026-11-24 — §4.2's `isCanonical` expectation contradicts D3's own definition

**RESOLVED, no owner input needed — see §5 above.** This entry was first written as a
STOP with two options. That was over-cautious: the question is settled by documents in the
repo, and they agree with the measurement.

**The finding.** `design.md` D3's parenthetical called `"007"` "canonical under `trimFor`",
and `tasks.md` §4.2 listed `isCanonical 10 "007" = true` and `isCanonical 10 " 7" = true`.
All three are false of `isCanonical`'s own definition (`trimFor b ds = some ds`), false of
`README.md`'s `[S7]` ("reifies a canonical representative"), and false of the live spec's
"Three spellings are one value" scenario, which names `"007"` as a _variation presented_
whose canonical numeral is `"7"`.

**The measurement** (`../lean-basen/scratch/es-4.2-contradiction.lean`):

```
#eval trimFor 10 (bs "007")                        -- some [55]
#eval (trimFor 10 (bs "007") == some (bs "007"))    -- false
#eval isCanonical 10 (bs "007")                     -- false
example : trimFor 10 [0x30, 0x30, 0x37] = some [0x37] := by decide
example : (trimFor 10 [0x30, 0x30, 0x37] = some [0x30, 0x30, 0x37]) = false := by decide
```

**Resolution: the definition stands, the two sentences were wrong.** A canonical
representative is a **fixed point**; a spelling that collapses into it is not one. Option
2 in the original report (`isCanonical := (trimFor b ds).isSome`) was rejected on the
repo's own grounds — it would make the name a synonym for `isNumeral` and mean "accepted"
rather than "canonical", the conflation D3's two-predicates section exists to prevent.

Landed at `../lean-basen` `d1fd3dd`; the corrected sentences are in that repo's
`CHANGELOG.md` §4 and in the four literal witnesses' docstrings.

## §Landed

### §3 (2026-11-24, `../lean-basen` `0343787`, `029a077`, `26fe006`, `bdea948`)

**Gate: `755 = 695 + 60` theorems, `184 = 166 + 18` defs, 31 jobs.** Was `744 = 689 +
55`, `173 = 157 + 16`. Footprints `559 [propext, Quot.sound] + 87 [propext] + 49
axiom-free = 695`; `#print` blocks `702`.

**Landed:** `BaseN.Common.RunThenTail` (flat `elem`/`step`/`tail`/`htail`/`arity`, with
`decodeFull` the composition by definition and `encode` the block layer); `b64ThenTail`
and `b32ThenTail` with `b64ThenTail_decodeFull` / `b32ThenTail_decodeFull`, **each one
tactic line (`intro n s; rfl`)**, `[propext, Quot.sound]`-only; `runThenTailInstances`
with `_names`/`_length`/`_members`, plus `allInstances_cover`.

**Four findings worth carrying:**

1. **`Perm` leaks `Classical.choice`.** `allInstances_cover`'s first draft stated
   coverage as `(runNames ++ runThenTailNames).Perm [...]`. `decide` closes it and the
   result reports `[propext, Classical.choice, Quot.sound]` — a dependent inductive over
   a list. Replaced by the concatenation equality: same force, additionally pins order,
   and `[propext, Quot.sound]`-only. Found on the law before it shipped, by `#print
axioms` on the draft.
2. **`NamedRunThenTail` needs `Type 1`, not `Type`** — `RunThenTail` bundles `Codec`
   values, so `String × RunThenTail (List UInt8) : Type 1`. Same shape as `NamedRun` in
   §2, and the same error message.
3. **`List.disjoint` does not exist** in this toolchain. Disjointness is stated as
   `runNames.all (fun n => !runThenTailNames.contains n) = true`, which `decide` closes.
4. **Delete-the-b32-entry is the case one list could not catch.** `_members`' remaining
   conjunct stays true, and only `allInstances_cover` (plus the literal in `_length`)
   refuses. That is the measured value of the cross-list law.

**Mutations run, all fail the build, none committed:** delete the `b32` entry → `_names`,
`_length`, `_members`, `allInstances_cover`; `_length` `2` → `3` → `_length`; drop
`"b64"` from the cross-list literal → `allInstances_cover`; `b64ThenTail`'s `arity`
`1` → `2` → `b64ThenTail_decodeFull` at `Base64.lean:894`; delete
`b32ThenTail_decodeFull` from `gatedNames` → three arms naming it.

**Not done in §3, by design:** `RunThenTail.rel`. `Run` carries the least-fixpoint
relation as a fourth interpretation; `RunThenTail` carries `decodeFull`/`encode` only.
No task asked for it and nothing consumes it; recorded here rather than added silently.

### §1–§2 (2026-11-24, `../lean-basen` `2790651`, `032d019`; review fixes `7505989`, `17f35de`)

**Gate: `744 = 689 + 55` theorems, `173 = 157 + 16` defs, 31 jobs.** Was `741 = 686 + 55`,
`167 = 151 + 16`.

Landed: `bitRun`/`quartetRun`/`octRun`/`digRun` (four one-line records, zero new
mathematics) and `BaseN/RunInstances.lean` with `runInstances` (`List (String × Sigma (fun α
=> Run α))`), `runInstances_names`, `runInstances_length` (`= 5`), `runInstances_members`.
The preferred `Sigma` shape worked; the `List Nat` fallback was **not** used. Scope is
**five, not seven** — Base32/64 have no `Run` (see D2).

**Four findings worth carrying:**

1. **The gate refused the four allowlist entries.** A `def` named in a gated theorem's
   _type_ is "mentioned", and an allowlist entry beside a mention is the
   reason-goes-false defect the `both` arm exists to catch. The gate decided, not the task
   text.
2. **`NamedRun` needs `Type 1`, not `Type`** — `Sigma (fun α => Run α)` is `Type 1`.
3. **The three new laws are `rfl` but report `[propext, Quot.sound]`,** not "no axioms":
   the list is over a `Sigma` whose equality relates `Codec` values. A `rfl` over a
   structure is not the same claim as a `rfl` over a `Nat`.
4. **`runInstances_members` cannot catch a mutation made _inside_ a `Run` value** — both
   sides read the same constant. It catches a **substitution at a slot**, which fails at
   term construction (`RunInstances.lean:106`), before the theorem is created. The
   CHANGELOG originally attributed that failure to the law; corrected.

**Mutations run, all four fail the build, none committed:** delete `("oct", …)` → caught by
`_names`, `_length` and the `decide` on the index bound; rename `"oct"` → `"bogus"` →
`_names` only; substitute `hexRun` → `bitRun` at index 4 → term construction; asserted
length `5` → `6` → `_length`.

**Review fixes (`7505989`, `17f35de`) — four prose defects, no code defect:**

- `Axioms.lean:61` said "693 blocks against 676 `gatedNames`, the six extra are `eq_def` for
  `digitTail`, `isDigits`, `strip`, `varintRun` and `natGroups`". Real: **696 vs 689, seven
  extras** = 3 `Codec.*` + 4 in-namespace `eq_def` (`digitTail`, `isDigits`, `strip`,
  **`varintPass`**). `varintRun.eq_def`/`natGroups.eq_def` are allowlist-only and carry **no
  block**.
- `Axioms.lean:52` claimed a "sixth axiom-free `#print` block for `varintRun.eq_def`". No
  such block exists.
- The allowlist header row said **54** against an asserted **55** (stale since before §1;
  `git show HEAD~2` proves it) and the decomposition said `eq_def ×16` where the list has
  **17**. Now `46 suffix-dropped + 9 hand-reviewed = 55`.
- `BaseN.lean` gave "different shape" as why Base32/64 lack a `Run`. `#check` refutes it:
  `decodeFullB64 : {n} → Bytes n → Option (List UInt8)` has the _same_ argument shape as
  `Run.decodeFull`'s tail. The honest ground is the **codomain** (see D2).

### §3 / §4 — why they stopped, and what resolved them

Both hit a STOP condition, correctly, and **neither was an owner decision**:

- **§3** — design D2 chose a `Run`-shaped value and forbade editing `Common.Run`. Measured:
  the two are incompatible. Resolved in **D2** (revised): `RunThenTail`, shape (a).
- **§4** — design D3's biconditional is false on `"007"`. Resolved in **D3** (revised):
  two named predicates, contract in the `some`-form.

Two claims from the §3/§4 session were **checked and refuted** before acting on them:
`trimFor 10 "007"` **does** collapse to `[55]` (the session said it did not), and
`trimFor_none_toNat_none` lives in `RadixCodec.lean:1880`, **not** in `RadixTie.lean` (so no
import cycle exists).

## §Findings

_(append here, do not act on it)_

### 2026-11-24 — §4.2's `isCanonical` expectation contradicts D3's own definition

**This is a STOP: reported, not worked around.** §4.1's six rows all agree with the
table (measured with `String.toList`, `../lean-basen/scratch/es-4.1-rerun.lean`). §4.2's
definitions are in and measure as intended **for `isDigitsOnly`**. But two of its five
stated expectations for `isCanonical` are false of D3's own definition:

| what §4.2 / D3 states                                         | measured                                        |
| ------------------------------------------------------------- | ----------------------------------------------- |
| `isCanonical b ds := trimFor b ds = some ds`                  | implemented as stated                           |
| `isCanonical 10 "007" = true` (§4.2)                          | **`false`** — `trimFor 10 "007" = some [55]`    |
| `isCanonical 10 " 7" = true` (§4.2)                           | **`false`** — `trimFor 10 " 7" = some [55]`     |
| D3 point 2: "`\"007\"` **IS** canonical under `trimFor`"      | false of the definition D3 gives two lines down |
| `isDigitsOnly 10 "007" = false`, `" 7" = false`, `"7" = true` | **true, true, true** — all three agree          |

**The measurement** (`../lean-basen/scratch/es-4.2-contradiction.lean`):

```
#eval trimFor 10 (bs "007")                          -- some [55]
#eval (trimFor 10 (bs "007") == some (bs "007"))      -- false
example : trimFor 10 [0x30, 0x30, 0x37] = some [0x37] := by decide
example : (trimFor 10 [0x30, 0x30, 0x37] = some [0x30, 0x30, 0x37]) = false := by decide
```

So `isCanonical b ds := trimFor b ds = some ds` makes `"007"` **non**-canonical, which
is what the name means and what §4.4's `numeralText` needs — but it is not what D3's
point 2 and §4.2's two expectations say.

**Why this is not a case for "the code is wrong".** Every downstream claim is still
true and already proved in the working tree (`[propext, Quot.sound]`-only, all nine):
`isDigitsOnly → isCanonical`, `isDigitsOnly_iff`, `isCanonical_iff`,
`trimFor_isCanonical`, `numeralText_spec` (the `some`-form D3 makes the contract),
and the four literal witnesses (`"007"`/`" 7"`/`"7"`/`""`). The only casualty is
D3's parenthetical and §4.2's two expected values, and the four literal witnesses I
wrote carry `isCanonical 10 "007" = false` rather than the task's `true`.

**The fork, and what a decision is between.**

1. **Keep D3's definition and fix the two sentences.** `isCanonical` is the quotient's
   image, so `"007"` and `" 7"` are _not_ canonical (they _reach_ the canonical form
   `[55]`); `isDigitsOnly` differs from it on blanks only. This is the reading the
   rest of D3 uses, the one `numeralText` needs, and the one that makes
   `isDigitsOnly → isCanonical` informative.
2. **Change the definition to `(trimFor b ds).isSome`** — D3's point 2 then holds, and
   `isCanonical` becomes a synonym for the existing `isNumeral`. But then
   `isDigitsOnly → isCanonical` is nearly vacuous, and the name "canonical" would
   mean "accepted" — the conflation D3's "two predicates, because one name cannot
   mean two things" section exists to prevent.

**I have not chosen.** §4.2–§4.4's code sits uncommitted in `../lean-basen`'
`BaseN/RadixCodec.lean` (option 1's shape), nothing is committed, and no gate constant
has moved. §3 is committed and landed in both repos.
