# Proposal — `docs-truth-closure`

## Why

Five adversarial reviewers audited `lean-codec` (`a466357`) and `lean-basen`
(`db8bf7a`) on 2026-11-27. **Not one soundness defect was found** — no
`Classical.choice` leak, no `sorry`, no `native_decide`, and every one of ~65
footprint claims matched except one. Every substantive finding was **one class**:

> **a number or a sentence that nothing reads.**

This is the project's own recorded defect ("a claim whose stated method is not its
code's method", `codec-drift-closure`), and this audit shows it is **still open**,
in a form the existing arms cannot see:

| where                        | stated                                   | measured                                                          |
| ---------------------------- | ---------------------------------------- | ----------------------------------------------------------------- |
| `codec/Axioms.lean:145,149`  | `427 = 345 + 82` public theorems         | gate asserts `447 = 365 + 82` — **20 stale**                      |
| `codec/Axioms.lean:43,44,50` | `thmInfo 771`, `defnInfo 348`            | environment has `793`, `353`                                      |
| `basen/Axioms.lean:1624`     | allowlist decomposition `46 + 14`        | measured `49 + 11` (total 60 right, parts wrong)                  |
| `basen/Axioms.lean:1678`     | "698 blocks against 691 `gatedNames`"    | 711 / 704 — stale by 13, **self-consistent so it reads measured** |
| `basen/Axioms.lean:1649`     | "187 = 169 + 18" defs, prose-unbound     | correct today, bound by nothing                                   |
| `basen/README.md:33`         | "no `Nat`/`Int`-valued codec anywhere"   | `numeralIso`, `numeralText` exist                                 |
| `basen/README.md` (whole)    | —                                        | `numeralText` cited **0 times**                                   |
| `codec/README.md:1565`       | `Iso.ofTotal` is `[propext, Quot.sound]` | `[propext]`                                                       |
| `codec/README.md:2096`       | gap interval `19.02–20.93×`              | ends lie outside the four numbers printed beside them             |
| `codec/AGENTS.md:604`        | basen "25 jobs, `490 = 444 + 46`"        | 31 jobs, `764 = 704 + 60`                                         |
| `codec/AGENTS.md:350`        | "607 against 601" for basen              | 711 / 704                                                         |
| `codec/AGENTS.md:75`         | "26 more `codec` changes"                | reproduces under no reading                                       |

**Why the gate is green through all of this.** `codec`'s `headerNumbers` asserts
constants and has **zero** `IO.FS.readFile` calls — it never reads the prose it
claims to verify. `basen`'s reads its prose but has **no** block-count assertion and
no census assertion. The two repos each have the half the other is missing.

**And five finding ids are cited by name in the source and resolve nowhere.**
`codec-audit-round-seven` is cited at `Codec/Combinators.lean:1416` and
`Axioms.lean:297,306,948,1545` — and **there is no such change in the archive**.
`codec/docs-conformance` already requires "A reviewer finding is resolvable from the
repository"; the requirement is not met.

## What Changes

- **Both `Axioms.lean` headers bind their own prose.** `codec`'s grows the
  `IO.FS.readFile` arm `basen` already has; `basen`'s grows the constant arms
  `codec` already has. After this, a stale number in either header is a build failure
  in the repo that owns it.
- **Every census figure is asserted, not printed.** `thmInfo`/`defnInfo`/the
  `ConstantInfo` split move from `logInfo` to `expected*` constants.
- **The allowlist decomposition is re-derived and bound.** `49 + 11`, not `46 + 14`;
  the three `RunThenTail.mk.*` theorems re-filed on the side the classifier actually
  puts them.
- **`basen/README.md`'s scope paragraph is corrected** and gains the sections for
  `numeralIso`, `numeralText`, `isCanonical`/`isDigitsOnly` and varint — the surface
  a consumer meets and which the README does not mention.
- **The dead finding ids are either recovered into the archive or the citations are
  rewritten to an id that resolves.** No third option: an id that resolves nowhere is
  a citation to a file that will not exist.
- **A new requirement** makes the class structural: _a number in the repo's prose that
  a build could read SHALL be read, and a number it cannot read SHALL be deleted in
  favour of a pointer._

**Not changed:** no proof, no definition, no `Codec`/`BaseN` behaviour. This change is
prose and gate arms only, and it must move **zero** `expectedPub`/`expectedDefs`
constants — the theorem count is `447`/`764` before and after.

## Capabilities

### New Capabilities

None.

### Modified Capabilities

- `codec/docs-conformance`: strengthens "A count in documentation is derivable by a
  command" from _derivable_ to _derived-and-asserted_, and adds the reader-arm
  requirement that closes the class. Two requirements MODIFIED, one ADDED.
- `codec/axiom-gate`: the census arm's printed figures become asserted (one
  requirement MODIFIED).

## Impact

- **Code:** `lean-codec/Axioms.lean` (the reader arm and its constants),
  `lean-basen/Axioms.lean` (the block-count and census arms),
  `lean-codec/README.md`, `lean-codec/AGENTS.md`, `lean-basen/README.md`.
  **No file under `Codec/` or `BaseN/` is touched.**
- **Two repositories.** As always: gate edits land in whichever repo owns the gate;
  the spec delta lands here.
- **Risk:** low. Every task is a prose correction or an arm that fails the build; none
  can change a theorem. The one way this goes wrong is **widening an arm until it
  passes** — which is why every new arm is mutation-tested (delete the number, confirm
  the build names it).
- **Not in this change:** the _other_ findings. The API gaps (`choiceConsumesByte`,
  the missing roundtrip law), the performance numbers, and the paper-attribution
  defects get their own changesets, because they change code and deserve separate
  gates. This one is the cheapest and the one that makes the others' numbers
  trustworthy.
