# Tasks

Two repositories. **Code** lands in `../lean-basen`; **this change and the spec
delta** live in `lean-codec`. Each part is a self-contained set of commits in
both repos — do not end a session with one side committed and the other not.

**The hard stop is after §2.** At that point the gate is green, five bases have a
uniform `Run` entry, and the work is a coherent unit. §3 and §4 are independent of
each other and may be abandoned without leaving a red gate.

Every new public declaration needs its `#guard_msgs` footprint block **and** its
`gatedNames`/`definitionSurfaceAllowlist` entry **in the same commit** — there is
no partial state in this repo. `Axioms.lean`'s header constants
(`741 = 686 + 55` at the time of writing) move with them and are re-derived from
the gate's own output, never pasted.

---

## 1. The five unpadded `Run` values (Part 1 — zero new mathematics)

Measured precondition: all five bases already carry `elem` and `ConsumesByte`
(`bitElem`/`bitConsumesByte`, `quartetElem`/`quartetConsumesByte`,
`octElem`/`octConsumesByte`, `digElem`/`digConsumesByte`, plus `hexElem`/
`hexConsumesByte`). This group is transcription plus pins.

- [ ] 1.1 Add `bitRun`, `quartetRun`, `octRun`, `digRun` to `BaseN/Base2.lean`,
      `Base4.lean`, `Base8.lean`, `Base10.lean`, each as
      `def {x}Run : Run UInt8 := { elem := {x}Elem, step := {x}ConsumesByte }`.
      Verify: `nix develop --command lake build` is green and `#check
    BaseN.Base2.bitRun` resolves in a scratch probe.
- [ ] 1.2 Confirm `hexRun` (`Base16.lean:274`) is unchanged and reachable
      alongside the four new ones. Verify: no diff to `Base16.lean`; `#check
    BaseN.Base16.hexRun` still resolves. **Do not move it** — a file move
      touches a proved module for no behavioural gain (design D1).
- [ ] 1.3 Pin the four new `def`s: `#guard_msgs` block plus a
      `definitionSurfaceAllowlist` entry with a reason for each, in the same
      commit as 1.1. Verify: `lake build` green; mutating one value (e.g.
      `elem := octElem` inside `quartetRun`) fails the build naming it.
- [ ] 1.4 Re-derive `Axioms.lean`'s header constants from the gate's own output
      and update the table and the `expected*` constants together. Verify:
      `lake build` prints the gate lines with no `header numbers verified`
      failure, and the printed def count risen by exactly the four added.
- [ ] 1.5 State the uniform-entry property in `BaseN.lean`'s module docstring,
      naming `Run.decodeFull` as the one whole-input call and listing the five
      `Run` values. Verify: the docstring's claims are each re-derivable by a
      `#check` in a scratch probe; no claim about the gate numbers is written.
- [ ] 1.6 Record the measurement in `../lean-basen/CHANGELOG.md` (dated section,
      what landed and what it was measured against). Verify: the section names
      the gate line it went green at, quoted from the build.

**Stop point.** Green gate, five bases uniform, nothing half-done.

---

## 2. The enumeration (Part 1's completeness obligation)

- [ ] 2.1 Add `runInstances` as a single source enumerating all seven `Run`
      values, with `runInstances_length` (exactly 7) and a membership assertion
      naming each. Prefer the `radixInstances` shape (`RadixTie.lean:1136`);
      if the existential over polymorphic elements is unworkable, use the
      documented fallback (`List Nat` + `∀ b ∈ …, ∃ r : Run _`) and **say which
      was used in the commit message** (design D4). Verify: deleting any one
      `Run` from the list fails the build naming the missing member.
- [ ] 2.2 Mutation-test the assertion in force: remove one member, confirm the
      build fails; restore. Also change the asserted length, confirm failure.
      Verify: both mutations fail and the failure messages name the offending
      member. Do not commit the mutations.
- [ ] 2.3 Pin 2.1's theorems. Verify: `lake build` green, gate constants
      re-derived, and `#print axioms` on each new theorem reports
      `[propext, Quot.sound]`-only.
- [ ] 2.4 Add the spec scenario's observable behaviour to `CHANGELOG.md`: the
      enumeration cannot silently shrink, and how that was mutated. Verify: the
      entry quotes the mutation that failed the build.

**Stop point (the hard one).** Everything above is shippable on its own. §3 and
§4 follow but are not required for a coherent delivery.

---

## 3. The padded pair's composed `Run` (Part 2)

Precondition measured: `b32BlockElem`/`b32BlockConsumesByte`,
`b64BlockElem`/`b64BlockConsumesByte`, `b64BlockElem_unambiguous`
(`Base64.lean:565`), and the `≤ 1` tail commitment inside `decodeFullB64`
(`Base64.lean:870`) all exist. The expected work is **naming and one equality
law**, not new mathematics.

- [ ] 3.1 **Measure before writing proofs.** Determine whether a padded `Run`
      whose `decodeFull` is the committed composition can be expressed without
      editing `Common.Run` (design D2). Write the answer as a comment at the
      declaration site. Verify: the finding is recorded in `tasks.md` §Landed
      with the command or probe that established it. **If it requires editing
      `Common.Run`, stop and report — that is a follow-up change, not this task.**
- [ ] 3.2 Add `b32Run`/`b64Run` per 3.1's finding. Verify: `#check` resolves and
      `Run.decodeFull b64Run` is applicable at the same argument shape as
      `Run.decodeFull bitRun`.
- [ ] 3.3 Prove the equality to the committed decoders —
      `Run.decodeFull b64Run s = decodeFullB64 s` and the base32 twin. **Report
      the proof's size in the commit message.** Verify: `#print axioms` is
      `[propext, Quot.sound]`-only; a mutation of the composition's `≤ 1` guard
      breaks the proof.
- [ ] 3.4 Pin 3.2/3.3 and re-derive the gate constants. Verify: `lake build`
      green with no `header numbers` failure.
- [ ] 3.5 Record D2's chosen mechanism and 3.3's proof size in `CHANGELOG.md` and
      in `BaseN.lean`'s docstring. Verify: neither document states a gate number
      that is not generated; both name the branch taken.

---

## 4. The strict numeral reader (Part 3)

**The biconditional is proved first.** It is the highest-risk statement in this
change (design D3 and the Risks table). If it is false as stated, find the true
statement and correct the spec in the same commit, and report the
counterexample rather than narrowing the reader's behaviour.

- [ ] 4.1 Prove the biconditional `numeralText b ds = toNat b ds ↔ trimFor b ds =
    some ds` on the four decisive inputs at radix 10 — `"7"`, `"007"`, `" 7"`,
      `""`. Verify: all four are `decide`-or-`example`-checked and the empty case
      **rejects** (design D3: `toNat b [] = some 0` but `trimFor b [] = none`).
      If any case disagrees, stop and report before writing the definition.
- [ ] 4.2 Add `numeralText : Nat → List UInt8 → Option Nat` to
      `BaseN/RadixCodec.lean`, in the canonicality section, beside `trimFor` and
      `normF`. Verify: `#eval numeralText 10 "7" = some 7`, `#eval numeralText 10
    "007" = none`, `#eval numeralText 10 " 7" = none`.
- [ ] 4.3 Prove the stated contract as a theorem (not just `#eval`), for every
      radix carrying `IsRadix`. Verify: `#print axioms` is
      `[propext, Quot.sound]`-only; a mutation that makes `numeralText` fall
      through to `toNat` breaks it.
- [ ] 4.4 Pin 4.2/4.3 and re-derive the gate constants. Verify: `lake build`
      green; mutating the pin list fails.
- [ ] 4.5 Document the strict reader in `BaseN.lean` and `CHANGELOG.md`, stating
      the difference from the lax fold as the spec's scenario states it. Verify:
      both documents deploy the biconditional rather than restating it as prose,
      and neither implies the lax fold was changed.

---

## 5. Integration and spec conformance

- [ ] 5.1 Re-read each MODIFIED requirement in
      `specs/basen/spec.md` against the live requirement in
      `openspec/specs/basen/spec.md` and confirm every live scenario is
      restated (the archive hazard: a MODIFIED block replaces the requirement
      wholesale). Verify: a scenario-by-scenario count, recorded in this file,
      showing no live scenario dropped.
- [ ] 5.2 Run the full verification recipe in both repos and record the output.
      Verify: `../lean-basen` `lake build` green with its gate lines; this repo
      `openspec validate --all` (11/11); `nix build
    '.#checks.aarch64-darwin.formatting'` green.
- [ ] 5.3 Record any `codec` finding discovered while doing §1–§4 in this file
      under a `§Findings` heading, **without acting on it**. Verify: the heading
      exists and either names the findings or states explicitly that none arose.

## Workflow follow-up

- Sync the `basen` spec delta into `openspec/specs/basen/spec.md` and verify the
  scenario diff shows nothing dropped.
- Archive the change, then re-run `openspec validate --all`.
