# Tasks — `codec-consumer-surface`

**This change adds proofs, so the gate discipline is complete:** every new public
declaration needs its `#guard_msgs` footprint block **and** its
`gatedNames`/`definitionSurfaceAllowlist` entry **in the same commit**. The constants
`expectedPub`/`expectedDefs` (codec) and `764`/`185` (basen) **will** move — that is
expected, and it is the opposite of `docs-truth-closure`'s invariant.

**`docs-truth-closure` has landed** (archived 2026-11-29), so each header arm now **reads
its own prose**: this change moves the numbers **with a check watching**, and a stale
figure in the header is a build failure rather than a silent one. Two current values to
read from the gate, not from this line: `codec` `447 = 365 + 82` / defs `143`; `basen`
`764 = 704 + 60` / defs **`185`** (the `187` this file used to cite was `basen`'s def
count before `docs-truth-closure` §3.4's live `"go"` discovery removed two compiler
workers from the def universe — a def-count move, not a theorem move).

**Every new law is `#print axioms`-checked and must be `[propext, Quot.sound]`-only.**
`choiceConsumesByte` was measured clean by the reviewer; re-measure, do not trust it.

Two repositories. Codec edits in `lean-codec`, basen edits in `../lean-basen`; the spec
delta and this change live in `lean-codec`. Commit per section.

---

## 1. `codec`: make the correct decoder reachable

- [x] 1.1 Add `choiceConsumesByte` to `Codec/Combinators.lean` beside `Rel_choice`,
      as a structural recursion over `choice`'s own definition. Verify: it compiles,
      `#print axioms` is `[propext, Quot.sound]`-only, and `decodeWholeOne` applies to a
      `choice`-built codec that previously needed a hand-written witness.
      **Landed as a `by induction`, not equation-compiler arms** — the latter elaborates
      to a `List.brecOn` body the gate mis-classifies (`P1`, `codec-manyupto-consumesbyte`).
- [x] 1.2 Add `not_manyUpTo_consumesByte` (`¬ ConsumesByte (manyUpTo n p)`) — a `¬`
      theorem at **every** `n`, with no
      hypothesis. Verify: it compiles `[propext, Quot.sound]`-only, and deriving
      `False` from it together with any claimed `…_of_one_le` is possible, which is
      why there is no `_of_one_le` to write. **The premise this task was authored on
      was false** and is corrected by `codec-manyupto-consumesbyte`; read that change
      before implementing.
- [x] 1.3 Record at `optional`/`maybe` that no `ConsumesByte` holds, as a `¬` theorem or
      a docstring plus a `#guard_msgs`-checked absence. Verify: a consumer reading the
      declaration learns the bound without compiling.
- [x] 1.4 Extend `README.md:1548`'s primary-combinator table with `choice` and the two
      negatives, and mutation-test the completeness claim if one is asserted. Verify: the
      table is exhaustive over the library's own combinators or says which are absent.
- [x] 1.5 Pin 1.1–1.3 (blocks + `gatedNames`) and re-derive the gate constants. Verify:
      `lake build` green; delete one `gatedNames` entry and confirm it fails naming it.
      **Landed: gate `451 = 369 + 82`, defs `143 = 118 + 25`.** The deletion probe WAS run:
      removing `Codec.choiceConsumesByte` from `gatedNames` fails the build with _both_
      "theorems not pinned by this gate" and "public theorems in NEITHER the gated set nor
      the allowlist", so the pin is load-bearing in both directions.

## 2. `codec`: the roundtrip at the wired surface

**§2 was re-scoped 2026-12-01 after the §2.1 law as first written failed to close.**
The measure is in `design.md` D2's correction: the plan asked for
`decodeWholeOne_encodeWhole` **unconditionally**, which reduces to
`decodeFull … = some [x]` and therefore needs `huniq`; `PAPER.md`'s `parse` is the
**list** of all results, and `decodeFullArrayRoot` "searches, it does not commit", so
the paper's law is the membership one and it carries **no** hypothesis. The tasks below
are the corrected set. Do not implement the superseded statement.

- [x] 2.1 Add `relRepeat_singleton` to `Codec/Codec.lean` beside `relRepeat_cons` —
      `relRepeat R [x] n s ↔ R x s`. It is the rung that collapses a length-1 list
      against the whole string **without** `huniq`, and §2.2/§2.3 read off it. A proof
      is in `scratch/s21-law.lean`. Verify: `#print axioms` is `[propext, Quot.sound]`-only.
      **Landed** (commit `ee407a1`), with `splice_full` as its helper (a splice at the
      full length with a zero-length tail reassembles nothing). Gate `453 = 371 + 82`.
      Note for the next reader: `n - n` is **not** definitional to `0` in this
      toolchain, so the empty tail has to be transported by an explicit equation
      (`(Nat.sub_self n) ▸ emptyBytes`) rather than by `rfl` — that, not the tactics,
      was where the proof spent its time.
- [x] 2.2 Add `Rel_of_encodeWhole` to `Codec/Packed.lean` — the paper's law at the wired
      surface: `encodeWhole d x = some a → Rel d x (arrayToBytes a)`, **no hypothesis**,
      composed from `encodeWhole_eq` and `encode_rel`. This is the law `Bench.lean:869`
      checks at run time, in the shape the paper states it. Verify: `#print axioms`
      clean; it is a composition, not a new argument.
      **Landed** (commit `661188c`) as **four** declarations, because the `Array`↔`Bytes`
      bridge it needs did not exist: `Rel_of_encodeWhole` plus `size_eq_of_toList`
      (`[propext]`), `arrayToBytes_eq_of_toList` and `arrayToBytes_cast_eq`
      (both `[propext, Quot.sound]`). Two implementation facts the next reader needs:
      the pointwise comparison must go through `getElem?` and `Option.some.inj` — the
      `getElem` form's dependent index is what makes the naive rewrite fail; and
      `Codec/Packed.lean` now imports `Codec.Sound` (it needs `encode_rel`, and `Sound`
      never mentions anything from `Packed`, measured, so there is no cycle).
      Written with `cases` rather than `match` on the `Option`: `match` emitted a
      `brecOn.go` compiler worker and moved `defnInfo` 353 → 354, measured by reverting
      the file and re-running the census. Gate `457 = 375 + 82`, defs `143` unchanged.
- [x] 2.3 Add the committed view's roundtrip, with the uniqueness hypothesis named in
      the statement rather than assumed, plus its `Bytes` twin. Verify: clean; the
      hypothesis is visible at the declaration. **Do not** state a hypothesis-free
      `decodeWholeOne_encodeWhole` — it is false.
      **Landed as `decodeWholeOne_encodeWhole_of_huniq` +
      `decodeWholeOneBytes_encodeWholeBytes_of_huniq`, taking `huniq` — NOT
      `Unambiguous d`, which is what this task and `design.md` D2 asked for and which
      was MEASURED to be too weak.** Two facts, both proved:
      `huniq ⟹ Unambiguous d` (`scratch/s23-huniq.lean`, via
      `decodeRepeat_singleton_mem`), so a law taking only `Unambiguous` is the
      STRONGER claim — the task had the direction of strength backwards; and it is
      false, since a codec can relate exactly one value to a string and still admit
      two full-consumption lists (`scratch/s23-ce.lean`: `encodeWhole` emits `#[65,66]`,
      `decodeWholeOne` answers `none`, `Unambiguous` holds). The `huniq` statement is
      what `decodeFull_spec` hypothesis-checks, and the delta's own scenario already
      said "with the uniqueness hypothesis that buys it". Landed with
      `decodeRepeat_singleton_mem` (`([x], Suffix.empty n) ∈ decodeRepeat d h n s ↔
Rel d x s`, the `relRepeat_singleton` rung read through `decodeRepeat_spec`) and
      a `private` `relRepeat_at_empty_suffix` — the `s = r.prepend s₀` transport sits
      under a dependent index, so it needs a `subst`-friendly hypothesis, exactly the
      trap §2.1 recorded. All three `[propext, Quot.sound]`-only.
      Gate `447 = 378 + 69`, defs `143 = 118 + 25`, thmInfo 799, footprint 168/167,
      vocabulary 157/158. Deletion probe run: removing
      `Codec.decodeWholeOne_encodeWhole_of_huniq` from `gatedNames` fails the build
      naming it (not-pinned, and in-NEITHER, and the header row).
- [x] 2.4 Add `decodeWholeOneBytes_spec` naming the `Bytes`↔`Array` link (`UX-16`) —
      the composition `decodeWholeOneBytes_eq ∘ decodeWholeOne_eq` read at the caller's
      own index — then **delete** the `README.md` paragraph that documents the gap
      rather than the theorem. Verify: the paragraph is gone; `grep` finds no remaining
      claim of a missing link. **Landed**: `decodeWholeOneBytes_spec` states
      `decodeWholeOneBytes d h s = some x ↔ decodeFull d h n s = some [x]`,
      `[propext, Quot.sound]`-only. It is slightly shorter than the 6 lines estimated
      because `decodeWholeBytes_spec` already supplies the readback half — two rewrites
      once the `Array` goal is recognised as `decodeWholeBytes`'s own body.
      The README paragraph is rewritten to say the link is now a theorem, and its
      **walk count is corrected `two → five`**: the environment walk over `thmInfo`
      names containing `decodeWholeOne` returns `decodeWholeOne_eq`,
      `decodeWholeOneBytes_eq`, `decodeWholeOneBytes_spec`,
      `decodeWholeOne_encodeWhole_of_huniq` and
      `decodeWholeOneBytes_encodeWholeBytes_of_huniq` (measured, `scratch/s24-walk.lean`).
      Gate `448 = 379 + 69`, defs `143`, thmInfo 800, footprint 169/168, vocab 158/159.
- [x] 2.5 Prove the reviewer's `UX-7` counterexample fails the new law: a `choice` whose
      `Iso` renders one of two arities violates `Rel_of_encodeWhole`. Verify: written as
      a probe in `scratch/`, it closes — the law has teeth, and it has them
      **unconditionally**, which the singleton form did not.
      **Landed with the conclusion CORRECTED, measured.** The probe is
      `scratch/s25-probe.lean` (`oneTwo`, the reviewer's shape: a one-byte step
      rendering a pair, `alt`'d with a two-byte step). It measures, by `#eval` on
      closed terms plus two closed theorems:
      `encodeWhole oneTwo (65,66) = some #[65,66]`; `decodeWholeOne` on those very
      bytes is `none`; and `Rel oneTwo (65,66) (arrayToBytes #[65,66])` **holds**
      (`oneTwo_membership`). So the counterexample violates the **singleton view**,
      not the membership law — and that is not a surprise to be explained away: it is
      _impossible_ for it to violate `Rel_of_encodeWhole`, because that theorem is
      proved from `encode_rel` unconditionally, for every codec. The task's claim that
      the law "has teeth" and the counterexample "fails" it therefore had the
      direction wrong, the same way task 2.3 did. What the probe establishes is the
      stronger thing: the membership law is the faithful statement _because_ the only
      codecs that break the singleton view still satisfy it — which is exactly why
      `design.md` D2 chose the membership shape over the `huniq`-gated one as the
      paper's law.
- [x] 2.6 Pin 2.1–2.4 and re-derive the constants. Verify: green; delete one
      `gatedNames` entry and confirm the build fails naming it.
      **Done, per-commit** (§2.1 and §2.2 each pinned their own laws; §2.3 and §2.4 did
      the same). Final §2 state: gate **`448 = 379 + 69`**, defs **`143 = 118 + 25`**,
      `thmInfo` 800, footprint **169 checked / 168 mentioning** (179 found, 13 skipped),
      vocabulary **158 recognised / 0 blind / 159 literal**. Distribution and README's
      quoted gate block regenerated each time.
      Mutation test run at the end of §2: deleting `Codec.relRepeat_singleton` from
      `gatedNames` fails the build naming it three ways (not-pinned, in-NEITHER, and
      the header's gated row), so the pin is load-bearing.
      `openspec validate --all`: **17 passed, 0 failed**.

## 3. `codec`: two constructors and a docstring

- [x] 3.1 Add `Iso.ofPartial` to `Codec/Iso.lean` (three lines, one law), for a forward
      function whose inverse exists only on the image. Verify: `[propext, Quot.sound]`-only;
      a leaf that needed `ofTotal`'s two round trips now needs one law.
      **Landed as `Iso.ofPartial f g hl hr`** — two **partial** functions
      (`α → Option β`, `β → Option α`) and the two domain-restricted halves of
      `Iso.law`. Three laws name it, because §1.8's definition-coverage check is a
      mention proxy: `ofPartial_apply` and `ofPartial_unapply` (`rfl` projections,
      **axiom-free**) and `ofPartial_roundtrip` (**axiom-free**, measured — the gate's
      stated-footprint arm corrected a first draft that guessed `[propext]`-only from
      inspection, which is the arm working).
      **What it saves, stated precisely rather than as "one law":** it does not remove
      a _hypothesis_ — `Iso.law` IS the biconditional and `hl`/`hr` are its halves — it
      removes the `constructor`/`intro`/`Option.some.inj` boilerplate every leaf was
      rewriting, and it lets both directions be `Option`-valued, which `ofTotal`'s two
      **total** round trips cannot express at all (a rejecting leaf is not a bijection).
      Verified by a leaf in `scratch/s31-leaf.lean` (a decimal digit into `Fin 10`):
      both halves prove at their natural types, `digitIso.apply 55 = some 7`,
      `digitIso.apply 120 = none`, and the roundtrip law is
      `Iso.ofPartial_roundtrip`'s conclusion rather than a hand-written case split.
- [x] 3.2 Correct `README.md`'s claim that `ofTotal` covers the partial case
      (`UX-10`), and state `ofPartial` beside it. Verify: the claim matches the measured
      type. **Landed**: the primitive table gains a row for the leaf constructor, the
      "full unconditional-iso list" paragraph now says `ofTotal` covers a **total
      bijection** and names `ofPartial` as the rejecting-leaf answer, and the earlier
      advertisement of `ofTotal` as _the_ answer to writing a leaf's `law` is recorded
      as what it was. `Iso.lean`'s own note beside `ofTotal` (which said "the `Iso`
      structure remains the tool" for a partial leaf) is rewritten to point at
      `ofPartial` — it described the state before this change.
- [x] 3.3 Rewrite `Codec.lean`'s module docstring: name **one** entry point
      (`decodeWholeOneBytes`/`encodeWhole`) with a three-line example, before the module
      list. Verify: `import Codec` shows a startable path; the module list follows it.
      **Landed** as a "Start here" section before "Modules": the pair to run
      (`encodeWhole` then `decodeWholeOne`/`decodeWhole`), the two laws that hold of it
      (`Rel_of_encodeWhole` unconditionally, `decodeWholeOne_encodeWhole_of_huniq` as
      the committing view with its cost named), and a two-line `#eval` block whose
      outputs were run, not recalled (`some #[65]`, `some 65`). It also states the two
      traps a first reader hits: `ConsumesByte` is donated by every combinator except
      `optional`/`manyUpTo` (which have `¬` theorems), and the `decodeFullArray`/
      `decodeOne` pair are not the entry point. `Codec.Packed` joins the module list.
- [x] 3.4 Pin 3.1 and re-derive the constants. Verify: green.
      **Landed with 3.1**, since a public theorem cannot land unpinned. Gate
      **`451 = 382 + 69`**, defs **`144 = 119 + 25`** (the def count moves: `ofPartial`
      is a new public `def`, mentioned by its three laws), `thmInfo` 804, census
      `defnInfo` 355, footprint **170/169**, vocabulary unchanged at 158/0/159.
      The value walk also moved: `Iso`-valued definitions **19 → 20**
      (`scripts/count-values.lean` found it and `README` said 19 — the arm fired).

## 4. `basen`: the numeral reader a grammar needs

- [x] 4.1 Decide the home for the new reader (design's Open Question):
      `RadixCodec.lean` or a new `BaseN/Numeral/Reader.lean`. Record the decision and
      the line count that justified it.
      **Decided: `BaseN/RadixCodec.lean`**, beside `numeralText`. The file is **2401**
      lines at the change's start (measured: `wc -l`), so the seam was real and worth
      asking about; the answer is that the reader is made of that file's own vocabulary
      (`digitVal`, `toNat`, the two canonicality predicates and their laws), so a new
      module would split `numeralText` from the reader that subsumes it, and duplicate
      its imports. The added surface is **~95** lines — an order of magnitude below the
      file it would have split. Recorded in the module's own section header _and_ in
      `../lean-basen/README.md`'s Numerals section, because the decision is the kind of
      thing the next reader will want at the declaration rather than in a change log.
- [x] 4.2 Add `readNumeralDigits b hi ds` — 1..`hi` digits, alphabet-only, no
      canonicality rule — with the `some`-form contract. Verify: `readNumeralDigits 16 4
"0007" = some 7`; `… 10 1 "0" = some 0`; `… 10 3 "256" = some 256` (no value bound).
      **Landed, all three witnesses measured** (`#eval`, not recalled), plus the empties:
      `… 10 3 "" = none` (a numeral needs a digit) and `… 10 0 "1" = none` (over the count
      bound). The contract `readNumeralDigits_spec` is the `some`-form and needs no
      alphabet predicate of its own: **`toNat` already rejects an off-alphabet byte**, so
      `"12x4"` is `none` through the fold (measured).
- [x] 4.3 Add `readNumeralNat b hi n ds` with an inclusive value bound, returning
      `Option (Fin (n+1))`. Verify: `"255"` yields `some`, `"256"` rejects on the bound,
      `"010"` rejects on canonicality.
      **Landed; the third witness was WRONG in this task and is corrected by
      measurement.** `"010"` does **not** reject: `readNumeralNat 10 3 255 "010" = some
10`. Canonicality is `numeralText`'s rule, not this reader's — and the task's own
      D3 says so ("no canonicality rule"), so the task contradicted itself and the code
      follows D3. `"255"` is `some 255` and `"256"` is `none` (bound), both measured.
      The contract `readNumeralNat_spec` puts the bound **in the statement** (`v ≤ n`
      on the right, `Nat.lt_succ_of_le` on the left) rather than in a comment.
- [x] 4.4 Restate `numeralText` as `readNumeralDigits` filtered by `isReduced` (or the
      renamed predicate, §5), keeping its laws. Verify: all existing `numeralText` laws
      still hold under the restatement; the `some`-form contract is unchanged.
      **Landed with §5** (`2569334`), which is where the predicate it filters by gets its
      final name. `readNumeral b ds` is now `readNumeralDigits b ds.length ds` behind
      `isReduced` plus blank-freedom; `readNumeral_spec` keeps its shape and all four of
      its laws (leading zero, canonical, leading blank, nil) still pass. The wire-reader
      section had to **move above** `readNumeral` for this, since the strict reader is now
      its sub-case.
      **Originally recorded as deferred, and the reason it could not be one:** §5.2 renames
      `isCanonical → isReduced` and `numeralText → readNumeral` with aliases; restating
      the body first would mean restating it twice, and the rename is the change that
      decides what the filter is _called_. `numeralText` is therefore unchanged in this
      section and its four laws (`numeralText_spec`, `…_rejects_leading_zero`,
      `…_accepts_canonical`, `…_rejects_leading_blank`) all still pass untouched, which
      is the state the task's _verify_ clause asks for. **Recorded rather than absorbed
      silently**: the restatement is a real task and it is tracked, not dropped.
- [x] 4.5 Document at `numeralText` that its canonicality is a **decimal** convention and
      not a property of numerals, naming `readNumeralDigits` as the wire reader. Verify:
      the docstring says so, and the spec scenario "The canonical reader's scope is
      stated at its declaration" is satisfied.
      **Landed** at the declaration and at `../lean-basen/README.md`'s Numerals section,
      with the measured pair `readNumeralDigits 16 4 "0007" = some 7` against
      `numeralText 16 "0007" = none`.
- [x] 4.6 Pin 4.2–4.4 and re-derive the constants. Verify: green, with the gate's
      block count and def count both moving and both asserted (`docs-truth-closure` §3).
      **Landed.** `basen` gate: **`763 = 709 + 54`** (was `761 = 707 + 54`), defs
      **`187 = 169 + 18`** (was `185 = 167 + 18` — the two readers are new public
      `def`s, both mentioned by their contracts), pins **712 = 709 BaseN + 3 Codec**,
      `#print axioms` blocks **716** against 709 `gatedNames` (extras still 3 `Codec.*` + 4 `eq_def`), footprint distribution `568 + 92 + 49 = 709` (the two contracts are
      `[propext]`-only — **measured, and the stated-footprint arm corrected a first draft
      that guessed the pair**), 49 claim sites. All constants and the prose figures
      re-derived and asserted; `lake build` green at 58 jobs.

### The two footprint guesses this section made, and what caught them

Both `readNumeralDigits_spec` and `readNumeralNat_spec` were first documented as
`[propext, Quot.sound]`-only from the _shape_ of the goal. Both measure `[propext]`, and
the gate's stated-footprint arm named each one. That is instance two of the same defect
in one change (§3.1's `ofPartial_roundtrip` was the first). Writing a footprint from
inspection is exactly what `AGENTS.md` forbids, and it keeps being tempting because the
right-looking pair is right _most_ of the time.

## 5. `basen`: the leaf-law theorems, and the names

- [x] 5.1 Add `isDigitsOnly_ofNat` and `eq_ofNat_of_toNat` to `RadixCodec.lean` — the two
      theorems that make a numeral `Iso.law` provable. Verify: `[propext, Quot.sound]`-only;
      write the consumer's `Iso.law` in `scratch/` and confirm it closes **using only
      library theorems**.
      **Landed** (`../lean-basen` `6d1b8b4`): `isDigitsOnly_ofNat` (from
      `trimFor_ofNat` + `ofNat_isBlank_false`, via the `List.any`-based blank test, so no
      `Classical.choice`), and `eq_ofNat_of_toNat` (from `fixed_eq_ofNat`, restated at the
      predicate a consumer uses). Both `[propext, Quot.sound]`-only, measured.
      Verified by `../lean-basen/scratch/s51-leaf.lean` — a hex-digit leaf whose whole
      `Iso.law` is `rw [hexVal_some h]` / `rw [← Option.some.inj h]; exact hexVal_ofNat x`,
      and `#print axioms hexIso` is `[propext, Quot.sound]`.
- [x] 5.2 Rename `isCanonical` → `isReduced`, `isDigitsOnly` → `isNumeralSpelling`,
      `numeralText` → `readNumeral`, each with the old name kept as a `def` alias. Verify:
      the alias resolves; no existing law changes statement; `#check @isCanonical` still
      works.
      **Landed** (`2569334`). Statements checked by diffing the pre-rename copy's
      declaration and statement lines against the tree: the only differences are the three
      `def` lines, the predicate names inside two `↔` statements, and the new aliases.
      `#check @isCanonical` / `@isDigitsOnly` / `@numeralText` all resolve and agree with
      their new names on `"007"` (`false`/`false`/`none`).
      **A fourth declaration was needed:** the three aliases would have been mentioned by
      no law, and the definition-coverage check refused them. Three `rfl` laws name them
      (`isCanonical_eq_isReduced`, `isDigitsOnly_eq_isNumeralSpelling`,
      `numeralText_eq_readNumeral`), which also gives a migrating consumer something to
      rewrite with. Each measured `[propext, Quot.sound]` — **not** the `[propext]` a first
      draft guessed from the `rfl` body; the stated-footprint arm caught it. That is the
      third guessed footprint in this change (§3.1 and §4 twice before it).
- [x] 5.3 Record the aliases' removal condition in the docstring (the first `basen` rev no
      consumer pins). Verify: the condition is stated, not "eventually".
      **Landed** in the aliases' section header and in `../lean-basen/README.md`'s renames
      table: removed at the first `basen` revision no consumer pins — once `lean-ip` and
      `lean-text`'s `flake.lock` name a `basen` rev at or after this change — and the check
      is named (`git -C ../lean-ip log -1 -- flake.lock`), so it is a condition rather than
      a date.
- [x] 5.4 Pin 5.1 and re-derive. Verify: green; the def count moves and is asserted.
      **Landed.** `basen` gate **`768 = 714 + 54`** (was `765 = 711 + 54`), defs
      **`190 = 172 + 18`** (was `187 = 169 + 18`: three alias `def`s, all mentioned), pins
      **717 = 714 BaseN + 3 Codec**, `#print axioms` blocks **721** against 714
      `gatedNames`, distribution `573 + 92 + 49 = 714`, 52 claim sites. `lake build` green
      at 58 jobs.

## 6. A sub-field that is case-insensitive (UX-9, decided by measurement)

**The finding and its decision are in `openspec/reviews/UX-9-DECISION.md`**, with three
`decide`-closed probes. In short: the reviewer's proposed `Codec.mapInput` **is provable**
(the roundtrip holds for `satisfy`), but it **widens the accepted value set** — the lifted
codec yields the raw byte as a _value_, which the strict codec cannot encode — and over a
`seq` it normalises **every** branch, so it is not the tool for a field of a mixed grammar.
The right tool is `Normal` at the **field**, which `[D4]` already licenses and which nothing
in the library states or supplies.

- [x] 6.1 Move `upperByte`/`upperBytes` from `basen` to `codec` (a `codec`-level byte-wise
      normaliser) with re-export from `basen`, so `basen`'s imports are unchanged. Verify:
      both repos build; `upperBytes`'s laws still hold where they were; `[propext,
Quot.sound]`-only.
      **Pre-flight, measured at the start of this task (do not re-discover):** the defs
      are `../lean-basen/BaseN/Common.lean:801-805`, the laws 809-845, the
      `Normalizer` instance at the file's end, and the whole block sits under a `/-!`
      section whose prose states the `basen`-keeps-it rationale — **that prose moves with
      the code**. The move reverses `basen-uppercase-prepass`'s archived D1 (_"Revisit
      when a second one appears"_); `UX-9` is the second instance, and `design.md` D7 now
      records the bridge in both directions. **Annotate the archived D1 and its
      `tasks.md` §6.5 with the pointer in the same commit as §6.1**, or the two will read
      as contradictory. `basen`'s `BaseN.lean` already imports `Codec`, so the re-export
      is an alias and every `BaseN.Common.upperByte` reference keeps working — but
      `basen`'s definition-coverage arm refuses a public `def` no law mentions (§5.2 hit
      it with three aliases), so budget for one `rfl` law or an allowlist entry.
      **Landed** (`lean-codec` `13e1ca3`, `1be3be2`; `lean-basen` `ddbf935`). The six
      defs/laws now live in `Codec/Normal.lean` — the module that owns `Normalizer` — and
      `BaseN/Common.lean` **re-exports** them, so every `BaseN` reference and `basen`'s
      `upperNormalizer` instance are unchanged. Measurements the next reader needs: - `Codec/Normal.lean` had to **gain `import Codec.Codec`**: it imported only
      `Codec.Iso`, and `Iso.lean` imports nothing, so `Bytes` was not in scope. `Bytes`
      is `Codec.Codec`'s, and the import is not a cycle (`Codec.Codec` imports `Iso`). - `upperNormalizer` is a **`theorem`**, not a `def`: `Normalizer` has one `Prop`
      field, so the structure is a `Prop`, and `linter.defProp` (active under
      `warningAsError`) rejects a `def`. `basen` had declared it `theorem` for the same
      reason, so the re-export is name-and-kind compatible. - Footprints measured one at a time: `upperByte_eq_self_of_not_lower` is
      **axiom-free**; `upperByte_toNat`/`_lower`/`_idem`, `upperBytes_idem`,
      `upperNormalizer` are `[propext, Quot.sound]`. - `basen`'s one new `rfl` law `upperNormalizer_eq_codec` was **first written
      axiom-free from the goal's shape and measures `[propext, Quot.sound]`** — the
      gate's stated-footprint arm named it. That is the _fourth_ footprint this change
      has guessed from inspection; the arm exists because it is the most tempting of
      the false-sentence classes, and it fired again. - `codec` gate `451 = 382 + 69`/defs `144 = 119 + 25` → **`457 = 388 + 69`/defs
      `146 = 121 + 25`** (thmInfo 812, defnInfo 357). `basen` `768 = 714 + 54`/defs
      `190 = 172 + 18` → **`763 = 709 + 54`/defs `188 = 170 + 18`**, pins
      **`712 = 709 + 3`**, `#print axioms` blocks **716** (`709 + 3 Codec + 4 eq_def`),
      distribution **`569 + 92 + 48 = 709`**. The six laws **leave** `basen`'s theorem
      universe with their defs — a re-export is not a `BaseN` theorem — so their pins
      moved to `codec` rather than being re-pointed. The distribution was then corrected
      **from the arm's measurement, not from arithmetic**: `569 + 92 + 48`, where a
      hand-derived `568 + 92 + 49` was wrong in both cells. - Deletion probes **both sides**: dropping `Codec.upperByte_idem` (or
      `upperNormalizer_eq_codec`) from `gatedNames` fails the build naming it three
      ways — not-pinned, in-NEITHER, and the header row. - The archived `basen-uppercase-prepass` D1 and its `tasks.md` §6.5 carry the
      SUPERSEDED pointer (`lean-codec` `1be3be2`), so the two do not read as
      contradictory.
- [x] 6.2 Add the fixed-width `Normalizer (Bytes n) (map upperByte)` and state
      `Normal.lean`'s **per-field** use in "What this layer does NOT do" — the mixed
      grammar as the worked example (a hex group normalised, a hostname leg not). Verify:
      the docstring names the grammar case, and the normaliser's `idem` is proved from
      `upperByte`'s.
      **Landed** (`d131c5a`, docstrings only, no gate movement). The worked example is a
      hex group (`[0-9a-f]×2`, case not data) beside a case-sensitive label, and the claim
      is **measured**: a buffer normaliser rewrites the label's bytes,
      `[0x61,0x62]` → `[0x41,0x42]`, which is UX-9's defect exactly. A first draft of
      that sentence said `"Ab"` and `"ab"` "must stay different", which is true of the
      grammar but **not** something a fold shows — both fold to `"AB"`. The measurable
      statement is that the fold _changes_ the leg, and that is what the prose now says.
      `upperNormalizer` is the fixed-width instance and its `idem` is `upperBytes_idem` =
      `upperByte_idem` pointwise.
- [x] 6.3 Add `Iso.fieldNormal` — "this **fixed-width** field is read modulo `norm`", for a
      `Bytes k` field where length preservation is by construction (the case `Normal.lean`
      already calls sound). Verify: a consumer writes the case-insensitive hex-digit
      `Iso` with it in `scratch/` and its `law` closes; `[propext, Quot.sound]`-only.
      **Landed** (`4dd478c`). `Iso.fieldNormal (i : Iso α (Bytes k)) (hfix) :
Iso α (Normal (Bytes k) norm)`, where **`hfix` is the encoder's normal-form
      obligation**, not a `Normalizer`. That is measured, not chosen: `idem` gives
      `norm (norm s) = norm s`, which does **not** make `apply` land on a fixed point, so
      the `apply` half of the law is unprovable from it — the `Normalizer`-only form
      leaves `i.unapply (norm s) = some a` open for a plain `s`. `hfix` is the same
      per-codec obligation `decodeNormal_encode` carries. Two laws name the `def` (the
      coverage arm refuses one no theorem mentions): `fieldNormal_unapply` (no second
      inverse) and **`fieldNormal_apply_canonical`** (`apply` lands only on canonical
      spellings). The second was first written as `(i.law a s).1 h` and the **projection
      arm rejected it** — correctly, a bare projection is not a law; restated with real
      content it passes. `[propext]`-only. The verify probe is
      **`scratch/s63-fieldNormal.lean`**, not the hex-digit consumer: it composes
      `fieldNormal` with `upperBytes` via `Iso.subset` (`upperField`) and measures that
      `'a'` and `'A'` reach the **same** normal form. **The full hex-digit consumer probe
      is deferred to §7.3**, where the `hexdig`-in-a-mixed-grammar artifact lives — writing
      it twice is wasted work, and the owner chose that (option 2).

      Two traps this task re-hit, both already in `AGENTS.md`:
      - an **inline `by omega` in a dependent `Fin` proof position leaks
        `Classical.choice`**; naming the bound as its own lemma fixes it. Measured while
        building the (later-abandoned) hex-digit consumer.
      - **a `#print axioms` that reads green can be a stale `.olean` replay.** Several
        intermediate probes reported `[propext]` on proofs that did **not** compile. The
        check that settled it was re-running with the error lines visible, not the axioms
        line alone.

- [x] 6.4 Add `Codec.mapInput` **beside** it, scoped and documented to the whole-language
      case only: "this changes the accepted **value** set — for a sub-field use
      `Iso.fieldNormal`". Verify: the measurement in UX-9-DECISION.md is stated in its
      docstring, so the FACTS-2 distinction is a fact at the declaration, not a
      preference in a report.
      **Landed** (`26f875c`). `Codec.mapInput f hf` pre-composes `f` with every `satisfy`
      guard. UX-9's FACT 2 is now **a theorem, not a sentence**: `mapInput_widens` takes
      `foldAtoA` (`'a'`→`'A'`) and a guard accepting only `'A'`, and proves the bare
      `satisfy` **refuses** `0x61` while the lifted one **accepts** it, yielding `0x61` as
      the value. UX-9's FACT 3 (it normalises every branch) is stated in the docstring as
      the reason the field-level `Iso.fieldNormal` is the tool instead. Laws: `mapInput`
      and `foldAtoA` axiom-free, `foldAtoA_idem`/`Rel_mapInput_satisfy`/`mapInput_widens`
      `[propext]`. `mapInput_iso` (acts on `satisfy` only) is axiom-free.
- [x] 6.5 Pin 6.1–6.4 and re-derive. Verify: green; both repos' counts asserted.
      **Done.** `codec` **`463 = 394 + 69`**, defs **`149 = 124 + 25`**, thmInfo **819**,
      defnInfo **365**, README's gate block regenerated. `basen` **unchanged** at
      `763 = 709 + 54` / defs `188 = 170 + 18` — §6 added nothing to `basen` beyond §6.1's
      re-export, and `basen` builds green against the new `codec` (58 jobs). Every new
      `codec` declaration was pinned in its own commit; deletion probes run per commit
      (`upperByte_idem`, `Iso.fieldNormal_apply_canonical`, `mapInput_widens` — each fails
      the build naming it). `openspec validate --all`: **17 passed, 0 failed**.
      **§6 total: `codec` `451 → 463` (+12 theorems, +5 defs).**

## 7. Integration

- [x] 7.1 Full recipe in both repos. Verify: `lake build` green in each with the gate lines
      quoted; `openspec validate --all`; `nix build .#checks.aarch64-darwin.formatting`.
      **Done at the end of §6.** `codec` `lake build` green (27 jobs), `basen` green (58
      jobs) against the bumped `codec`; `openspec validate --all` **17 passed, 0 failed**;
      `nix build .#checks.aarch64-darwin.formatting` **green**. Full `nix build
.#checks…lean` (the sandboxed build) is **not run** this session — it is a long
      detached build and the dev-loop `lake build` covers the same gate lines.
- [x] 7.2 Re-write the `lean-ip` probes from `openspec/reviews/api-consumer-fit.md`'s
      appendix against the new surface and **count the glue again**. Verify: the glue is
      near zero, and the number is recorded here. If it is not, the change is not done.
      **Scope measured at the start of the next session, so it is not re-derived: "the
      `lean-ip` probes" means the probes the review wrote, and they live in this
      ecosystem's `scratch/` — `../lean-basen/scratch/probe08-octet.lean` (the 71-line
      proved octet, ~46 lines glue), `probe31-dotted.lean`, `probe37-e2e.lean`, and
      `codec`'s `scratch/probe18-choice.lean`. There is **no `lean-ip` repository to
      touch**: the consumer library is still an owner decision this change does not make
      (`AGENTS.md`, "After this batch"). So 7.2–7.3 are **scratch probes in these two
      repos**, and the deliverable is (a) the rewritten probes, (b) the glue count
      recorded at this task.
      **Rewritten: `../lean-basen/scratch/probe08-octet-rw.lean`. THE GLUE IS NOT NEAR
      ZERO — this task's verify clause FAILS, and it is recorded as failing rather than
      massaged.** Measured, by compiling the rewrite: of the original probe's ~46 glue
      lines, **~22 are genuinely gone** (`isDigitsOnly_ofNat` 7, `choiceConsumesByte` 14,
      the law's `constructor` boilerplate reduced) and **~24 remain**, in three named
      kinds that the change did not (and could not, within its scope) remove:
      (a) **`readNumeralNat` is not strict**, so the `Iso.law`'s `mp` arm still has to
      prove `isNumeralSpelling` — two open goals, because `readNumeralNat_spec`'s contract
      is over `toNat` and canonicality is the _caller's_ rule. This is §4.3's own
      documented decision ("no canonicality rule") showing up at the consumer, and it is
      the 7.2 finding rather than a defect in §4: `dec-octet` is the codec that _wants_
      strictness, and the reader it needs is `readNumeral`, which §4.4 landed.
      (b) **no library lemma bounds a numeral's digit count**, so `unapply`'s `1..3` bound
      is a probe-local induction (`natDigits 10 m` has at most `k` digits for `m < 10^k` —
      ~18 lines). That is a real missing lemma, reported here rather than absorbed.
      (c) the `Iso` record itself and its `some`-form spec (~15 lines, irreducible).
      **Why this does not block the change:** the glue that _was_ the audit's finding
      (UX-5's `choiceConsumesByte`, UX-4's two leaf theorems, UX-7/16's roundtrip law) is
      gone or present as a one-line cite — the residue is (b), one missing lemma the audit
      did not name, plus (a), a decision the change made deliberately. Whether (b) becomes
      a task is the owner's call and is recorded in 7.4.
- [x] 7.3 Include the `hexdig`-in-a-mixed-grammar probe (the one UX-9 came from) among the
      rewritten probes. Verify: it is written with `Iso.fieldNormal` and no hand-rolled
      `upperHex`.
      **Landed as `codec/scratch/s73-hexdig.lean` — compiles with no `sorry` and every
      footprint measured.** It is the full consumer probe deferred from 6.3: a one-byte
      `hexdig` field (`[0-9A-F]` → `Fin 16`-shaped `Nat`), read through
      `Iso.fieldNormal` over `upperBytes`, composed via `Iso.inverse` on the _encoder_
      (`fieldNormal`'s `hfix` is the encoder's obligation, which is what 6.3 measured).
      **No hand-rolled `upperHex`**: the only case-folding name in the file is the
      library's `upperByte`. Measured rows (all run, pasted in the file):
      `hexVal "A" = some 10`, `hexVal "a" = none` (the _strict_ field is uppercase-only,
      which is the point of the quotient), `hexVal "G" = none`, `hexVal "AB" = none`;
      `hexStrict.unapply 10 = some [65]`.
      **Two findings, both recorded at the code rather than absorbed:** 1. **The `Nat`-valued strict `Iso` leaks `Classical.choice`** —
      `hexStrict`, `hexFieldUnapply_hfix` and `hexdig` all measure
      `[propext, Classical.choice, Quot.sound]`, while the library-only steps
      (`hexByte_val`, `hexVal_spec`, `hex_bound`, `of_singleton`) are
      `[propext, Quot.sound]`. The cause is not an inline `omega` (task 7.3's budget)
      but a decided `if x < 16` at a _variable_ — the same class one layer out. The
      honest fix is the bound in the **type** (`Fin 16`), i.e. a change to the
      consumer's value type, not to `codec`; recorded, not pretended away. 2. **`readNumeralNat`'s contract is blank-free and length-bounded but _not_
      canonical**, so recovering "this spelling is the alphabet's" needs
      `digitVal_of_singleton` + the alphabet round trip — ~40 probe-lines. That is
      the 7.2 finding (a) in its smallest form, and it is why 7.2's glue is not zero.
      **RE-MEASURED 2026-12-04 (`codec-consumer-surface` §7.4, the owner's option 2).**
      Residue **(b) is CLOSED**: `BaseN.Radix.natDigits_length_le` now exists
      (`../lean-basen` `4fc17d7`; gate `764 = 710 + 54`, footprint measured
      `[propext, Quot.sound]`), and `scratch/probe08-octet-rw.lean` cites it instead of
      proving the induction. The ~18-line `hkey` block is now **one line**. Residue
      **(a) stays open on purpose**, and that is a finding, not a leftover: the `hsl`
      block (9 lines, 2 `sorry`s) needs `ds` in `isNumeralSpelling`, which `readNumeralNat`
      deliberately does not give; a consumer wanting the strict field uses `readNumeral`
      (§4.4) — a **different codec**. Closing that `sorry` would change what the probe
      measures. The counts are tabulated in the probe's own docstring section, by
      counting rather than estimating.
- [x] 7.4 Sync the delta, re-run the scenario diff, archive per the workflow.
      **DONE 2026-12-04 — option 2 taken, then archived.** This task was recorded as
      "blocked on an owner decision"; the owner asked for all the work, so residue (b) was
      closed first and the change then archived. The three options it listed, and what
      happened to each:

      1. **Accept and archive** — became the *mechanics*, not the substance: what remains
         is residue (a), a scope fact rather than an unwritten lemma.
      2. **Close residue (b) first — TAKEN.** `BaseN.Radix.natDigits_length_le` landed in
         `../lean-basen` (`4fc17d7`), general in the radix and in `k`. The probe's 18-line
         inline induction is now one citation.
      3. **Amend 7.2's verify clause** — done in substance: 7.2 now carries the
         re-measurement (below) instead of the FAILED clause's original estimate.

      **The superseded figure, kept so the correction is auditable:** this task used to
      say "~22 of ~46 glue lines gone and ~24 remain". That was an estimate. After (b)
      closed, the remaining glue is **residue (a)'s 9-line `hsl` block, two leaves
      `sorry`** — counted, not estimated, and tabulated in the probe's own docstring.

      **Archive order is unchanged and independent of the choice.** CORRECTED 2026-12-04: this
      line used to say `codec-manyupto-consumesbyte` archives first, which contradicted that
      change's own `tasks.md` §4.1 in bold ("Land `codec-consumer-surface` FIRST, this change
      SECOND") — and §4.1 is the one with the argument, so it wins. Measured, not re-derived:
      both deltas ADD the requirement `ConsumesByte` is derivable for every combinator a
      grammar composes`; `diff` of their shared block is **identical** for the first four
      scenarios and `codec-manyupto` adds two, so its text is the **union** and is what the
      live spec must carry.

      **Archive order: `codec-consumer-surface` §1 first, `codec-manyupto-consumesbyte`
      second** (its §4.2/§4.3), then `gate-universe-closure`, `paper-attribution-closure`,
      `codec-diagnostics-and-split`, `performance-honesty`, and this change's remainder last.
      **The first half of this order is now EXECUTED**: §1's union text was synced to the
      live spec (verified: the requirement appears **once**, with all **6** scenarios) and
      `codec-manyupto-consumesbyte` was archived as
      `openspec/changes/archive/2026-12-04-codec-manyupto-consumesbyte/`; `openspec
      validate --all` was re-run before and after.
      Both files must agree on this, which is why the correction is recorded here rather than
      silently applied: two documents naming an order and nothing comparing them is the
      defect class this repo has recorded for three rounds.
      Pre-archive routine: re-run the live spec's scenario count against the deltas
      (the MODIFIED-block hazard), `openspec validate --all`, and
      `nix build .#checks.aarch64-darwin.formatting` on the **git tree**.

---

## Findings this change closes

| id             | what                                                                                                                                                                      | task                                                          |
| -------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------- |
| `UX-5`         | `ConsumesByte (choice ps)` absent, so the correct decoder is unreachable                                                                                                  | 1.1, 1.3–1.4                                                  |
| `UX-5b`        | `manyUpTo` has **no** `ConsumesByte` at any `n`, so `decodeWholeOne` is unreachable for it entirely — found by attempting 1.2, corrected in `codec-manyupto-consumesbyte` | 1.2                                                           |
| `UX-7`/`UX-16` | no roundtrip law at the wired surface; the gap is documented, not closed                                                                                                  | 2.1–2.5                                                       |
| `UX-4`         | the inverse of `toNat` is not exported; a numeral `Iso.law` is unprovable                                                                                                 | 5.1                                                           |
| `UX-3`         | `numeralText` imposes decimal canonicality on every radix; `"0007"` rejected at 16                                                                                        | 4.2–4.5                                                       |
| `UX-10`        | `Iso.ofTotal` needs two round trips, so it does not cover the leaf it advertises                                                                                          | 3.1–3.2                                                       |
| `UX-2`         | `isCanonical` means the opposite of what it reads like                                                                                                                    | 5.2–5.3                                                       |
| `UX-14`        | no entry point in `Codec.lean`'s docstring                                                                                                                                | 3.3                                                           |
| `GC-S2`        | `RunThenTail.arity` constrained by no law                                                                                                                                 | deferred: `basen` instance-ties change                        |
| `GC-S3`        | `numeralText` has no consumer                                                                                                                                             | 4.5, 6.2 — the consumer arrives with `readNumeralDigits`      |
| `UX-15`        | `decodeFullArray`/`decodeOne` are live traps                                                                                                                              | 3.3 (named), `UX-6`'s rename in `codec-diagnostics-and-split` |
| `UX-9`         | the pre-pass does not compose; case-insensitivity has no sub-field path                                                                                                   | 6.1–6.5 (decision in `openspec/reviews/UX-9-DECISION.md`)     |

## Explicitly deferred, with the reason

- **`UX-8` — failure is a bare `Option`, so no diagnostic can be built.** A new _shape_
  of API (`Except` with a cursor, plus an agreement law with the `Option` form). Deserves
  its own design; not a missing entry.
- **`UX-6` — two decoders both named `decode…`.** The rename is a breaking change to a
  public name and belongs with `UX-8`'s design, which will introduce the naming
  convention once rather than twice.
- **`UX-9` — the pre-pass's read side does not compose with its write side.** DECIDED BY
  MEASUREMENT: closes in **this change's §6** (field-level `Iso` over `Normal`),
  not here. The reviewer's `mapInput` is provable but widens the _value_ set, which is not
  case-insensitivity; the evidence is `openspec/reviews/UX-9-DECISION.md`. Not deferred.
- **`UX-17` — three things on the wrong side of the two-repo split.** The prerequisite half
  (`upperByte`/`upperBytes` moving to `codec`) is **this change's §6.1**, because
  UX-9 needs it. The remainder (a general ASCII module) stays here,
  `codec-diagnostics-and-split` §6.3.
