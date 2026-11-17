# Tasks — `basen-varint-radix`

**Direction.** §1 proves the split is additive before anything is added. §2 adds the
predicate. §3 adds the 128 arm. §4 delivers varint as a run. §5 repairs the live spec.
§6 gates.

**Starting state** (`../lean-basen` @ `a06998b`, gates green):

```
gate        698 = 646 + 52 at 29 jobs; defs 156 = 140 + 16
base 16     54 declarations (after basen-uppercase-prepass)
IsRadix     7 constructors; 4 exhaustive-match sites; isRadix_le64 at 6 sites
digitVal    a 7-arm `if radix = N` chain ending in `else none`
```

Measured, so no one has to re-derive it:

```
Radix.digitVal 128 0x30  ->  none      (falls off the chain)
Radix.digitVal 64  0x30  ->  some 52
```

## 1. Establish that the widening is additive (blocking, before writing anything)

- [x] 1.1 Count the existing `IsRadix` surface and record it, so "unchanged" is a
      measurement rather than a claim:
      `    grep -rn 'cases hr with' BaseN/ | wc -l          # expect 4
grep -rn 'isRadix_le64' BaseN/ | wc -l           # expect 6`
- [x] 1.2 Record the baseline gate line verbatim (`lake build`), so the delta after §2–§4
      is arithmetic and not memory.
- [x] 1.3 Confirm `digitVal 128` is `none` for several bytes, not just one — the arm is
      missing, and a single `#eval` would not distinguish "missing" from "misses this byte".

## 2. `ServesDigits` — the split predicate

- [x] 2.1 `inductive ServesDigits : Nat → Prop` with `ofRadix : IsRadix r → ServesDigits r`
      and `b128 : ServesDigits 128`. **Two constructors, and it stays two** — a radix joins
      only if `digitVal` has an arm for it.
- [x] 2.2 `servesDigits_ge2` and `servesDigits_value` (the set is `{2,4,8,10,16,32,64,128}`)
      — the second is what lets a proof discharge "is this 128?" without unfolding.
- [x] 2.3 **`ServesDigits` must NOT be substitutable for `IsRadix`.** Assert it: a theorem
      `ServesDigits r → IsRadix r` must be _unprovable_, so state the refutation that
      matters — `¬ IsRadix 128` — and let the type do the rest. Do not add a coercion.

## 3. The 128 arm in `digitVal`

- [x] 3.1 Add `else if radix = 128 then some (c % 128)` to the chain in `Radix.lean`, and
      mirror it in `digitVal_eq`. **The arm is TOTAL over bytes** — pass 1 (V-2/V-3) found
      three incompatible definitions across design/tasks/spec and the total one is the arm
      that composes: a varint run's members are the _high-bit-set_ bytes, so a `c < 128`
      arm would reject the very bytes the run is made of.
      `digitVal_eq` ends `:= rfl`, so omitting the mirror is a **compile error**, not silent
      drift — corrected after pass 1 (V-6).
- [x] 3.2 `digitVal_128` — the arm as its own equation, so callers never unfold the chain.
- [x] 3.3 **Do not add `digitVal_byteOfDigit_128`.** The positional round-trip lemma does
      not exist at 128 and inventing one would be the false eighth arm the design rejects.
      If a proof seems to need it, the proof is using a positional law where a
      terminator-delimited one belongs.
- [x] 3.4 Confirm §1.1's counts are unchanged (**4** `cases hr with`, **6** `isRadix_le64`)
      — the split's whole claim. Verified at authoring time (pass 1 R-4) and to be
      re-verified after the arm lands.
- [x] 3.5 **Compile `digitVal_byteOfDigit_zero` first** — `RadixCodec.lean:939` unfurls at a
      _variable_ `b` before `cases hr with`, so it is the one site where an appended arm has
      to reduce per-arm rather than at a literal. Pass 1 could not confirm it compiles
      (read-only); it is the cheapest early signal that the arm is additive.

## 4. `BaseN/Varint.lean` — the run

- [x] 4.1 **Evaluate first, prove second.** ~~`#eval` the fold on the boundary vectors
      before any theorem and write the numbers in this file.~~ **Done differently, and the
      difference is the point (§10.2):** the boundary vectors landed as five `example`s
      closed by `decide` in `BaseN/Varint.lean`, not as `#eval` output (`grep -c '#eval'`
      on that file is **0**). That is _stronger_ — an `example` is checked every build and
      cannot rot — but the task said `#eval`, and this table drifted from the module's in
      the meantime (four rows here, six there, and this one omitted the `toNat 128`
      column that is the whole exercise). **The module's table is now the only one**; this
      entry points at it rather than quoting a second copy.
- [x] 4.2 `varintRun` — the maximal high-bit-set prefix plus its terminator.
      **Not done as written, and cannot be (§10.3):** "expressed with the existing run
      layer, not a hand-rolled `List` recursion" is unsatisfiable — `grep -c
'relRepeat\|Codec\.' BaseN/Varint.lean` is **0**, and `#check @Codec.satisfy` from
      `import BaseN.Varint` fails outright, because `codec`'s derived run is a `takeWhile`
      with no terminator concept and **no `Run`-then-terminator composition exists**
      (§9.2 declared this and this task was checked anyway). What landed is a hand-rolled
      recursion, correctly. The ADDED requirement now records that absence instead of
      asserting the composition (§10.5).
- [x] 4.3 `varintValue` — the shifting fold, least-significant group first. **Not `toNat`
      at any radix**; state why in the module docstring (design D3).
- [x] 4.4 A roundtrip law. **Not the one stated (§10.3):** `encode (decode s) = s` on
      canonical runs is a **byte** roundtrip, and it is **false** on non-canonical input —
      `varintValue [0x81,0x00] = some 1` while `varintEncode 1 = [1]`. What landed is the
      **value** roundtrip, `varintValue_varintEncode : ∀ n, varintValue (varintEncode n) =
some n`, which holds for every `Nat` and is honestly scoped: no canonicality law is
      claimed, and the module's docstring says so.
- [x] 4.5 A rejection law: a run with **no** terminator (every byte high-bit set, input
      exhausted) is `none`, not a partial value.
- [x] 4.6 A theorem recording the **non**-identity, with the witness that actually
      distinguishes them: **`[0x80,0x80,0x01]`** — LEB128's canonical 16384, where
      `toNat 128` over the same groups `[0,0,1]` gives **1**. Pass 1 (V-1) found the two
      witnesses this task originally implied (`[0x81,0x01]`, `[0x81,0x81,0x01]`) both
      **agree**, because the folds agree whenever the group list is palindromic. Do not use
      an all-equal-group vector: it will prove equality.

## 5. Repair the live spec (sibling audit A-1 … A-4)

The delta already carries the repaired text; these tasks are the verification.

- [x] 5.1 Requirement 7's repaired block states the `MAY`, keeps the roundtrip obligation,
      and cites only declarations that exist. **Verified, but not by a committed script
      (§10.3):** the task said "run it before and after"; no script was committed and no
      run left a trace, so the next audit starts from scratch. The _outcome_ is measured
      and clean: all 31 backticked names in the delta resolve, and the four names the old
      text cited from the deleted tier (`decodeHexBlockFold_case_insensitive`,
      `foldByte_idem`, `foldList_hexBlockUnapply`, `foldList_idem`) measure **0**
      occurrences in the library. The post-implementation reviewer rebuilt the sweep
      independently and confirms it.
- [x] 5.2 Requirement 7 keeps **all five** scenario names (archive refuses a rename — measured
      while authoring: `openspec validate` reported "omits scenario(s) the current spec still
      has" for three renamed ones).
- [x] 5.3 Requirement 11 keeps all three scenario names and gains exactly one.
- [x] 5.4 The header string must match the live spec **exactly**, including
      `(RFC 4648 §8)` on requirement 7 — a `MODIFIED` block is matched by header text.

## 6. Gates, bench, prose

- [x] 6.1 Regenerate `basen`'s `Axioms.lean`; every new law pinned; the `expected*`
      constants and the header paragraph re-derived from the gate's own output.
- [x] 6.2 `lake build`, `lake build bench`, `nix build '.#bench'`, formatting gate.
      **Measured, all four:**
      `lake build` -> `Build completed successfully (30 jobs)` at gate `724 = 670 + 54`;
      `lake build bench` -> `(55 jobs)`; `nix build '.#bench'` -> exit 0 (BUILDS **and
      runs** the lane, which is the half `lake build bench` cannot do); the codec
      formatting check `. #checks.aarch64-darwin.formatting` green — **`nix fmt` is not
      that gate**, and it was `checks.…formatting` that found a prettier reflow in this
      very file's task 1.1 code fence before it was committed.
- [x] 6.3 `CHANGELOG`: the split, the non-goal (`numeralIso 128` does not exist and should
      not), and the corrected requirement 7.
- [x] 6.4 `README`: not applicable, and recorded as such rather than as "done" —
      `grep -c 'IsRadix\|numeralIso' README.md` is **0**, so there is no sentence to
      correct. (§10.3 lists this because "checked" and "not applicable" are the same glyph
      in this ledger.)

## 7. Recorded, not in this change

- **`Int`-valued numerals.** `-0` remains a design question.
- **`numeralIso 128`.** Deliberately not built (design D3): a varint is not a
  fixed-width numeral, so the bijection would be onto the wrong object.
- **An open `2 ≤ r` predicate.** Rejected in design D1: every existing positional proof
  would have to be re-stated over a variable radix, which the dispatch chain cannot support.
- **Varint's performance story.** It is a run triple with its own benchmark; this change
  lands the layer.

## 8. Decided during review (not an open question)

**The requirement-7 repair rides in this change.** Pass 2 (W-5) found that this section still
called it an open question after `design.md` had decided it — the fix had landed in one of two
files. The decision: this change already opens a `MODIFIED` block on requirement 7's
neighbour, and one change owning both edits is the simplest way to keep `AGENTS.md`'s
archive-ordering rule. §5's tasks are therefore in scope, not optional. If the owner prefers a
separate change, drop the first `MODIFIED` block **and** the 5 → 5 scenario assertion with it.

## 9. Review obligations found by the two reviewer passes

- [x] 9.1 **`trimFor`/`normF`/`isBlank`/`isZeroDigit` take a bare `Nat` radix**, so radix 128
      is _not_ type-excluded from them (pass 2 W-3). Nothing in this change constructs a
      `ServesDigits 128` there, but the constraint is the code's discipline, not the type's.
      Add a docstring note at `trimFor` saying radix 128 must not be passed, or a theorem
      stating the normaliser's preconditions name `IsRadix` rather than `Nat`.
- [x] 9.2 The "run layer" is **two** layers — the derived `takeWhile p` run and
      `relRepeat`/`decodeRepeat`/`encodeRepeat` — and **no `Run`-then-terminator composition
      exists** (pass 2 W-9). Tasks 4.2's "express with the existing run layer" is
      aspirational until that composition is written. Budget for it; do not assume it.

## 10. Post-implementation review — action items

Report: `reviews/post-impl.md` (7 MUST / 7 SHOULD / 5 NITPICK / 18 REFUTED). Every MUST was
re-measured here before being accepted; none was taken on the reviewer's word, and the two
that the reviewer itself first got wrong are recorded in its REFUTED section (R15, R17).

**The shape of the finding, stated once.** The Lean is sound: `digitVal_128` holds for all 256
bytes, `varintValue_varintEncode` closes at `2^64-1`, `shiftFold_lt` is tight, `IsRadix` is
untouched at 4 / 6 sites, zero `Classical.choice`. **Every MUST is a defect in the prose
around it** — the same class `AGENTS.md` enumerates, and the change that argues "state the
fold's domain precisely" mis-stated its own witness's domain in four files.

### 10.1 MUST — false or unmet

- [ ] 10.1 **M1 — the witness row splices a `List Nat` group list onto a `List UInt8`
      vector.** `varintValue [0x80,0x80,0x01]` has groups `[0,0,1]`, but the row is written
      as though `[0,0,1]` were the groups of a byte list whose third element is `0x80` — and
      `[0x80,0x80,0x80]`'s groups are `[0,0,0]`, `toNat 128` = `some 0`. Measured. Fix: label
      each column with its type in `spec.md`, `design.md`, `BaseN/Varint.lean`,
      `CHANGELOG.md`; re-measure all five "groups `[0,0,1]`" sentences.
- [ ] 10.2 **M2 + M5 — "SHALL be evaluated … before any law is stated" has no artifact, and
      the two tables that would evidence it differ.** `grep -c '#eval' Varint.lean` = 0; the
      module's table has 5 rows, `tasks.md` 4.1's has 4 and omits the `toNat 128` column that
      is the point. Fix: delete the temporal clause, restate as a theorem obligation
      (agree/disagree both stated as theorems — the disagreement half already is), and make
      the task table the module's table or delete it and point at the module.
- [ ] 10.3 **M3 — `tasks.md` records 27/27 with tasks checked that are not done as written.**
      `4.2` says "expressed with the existing run layer" while §9.2 declares that layer cannot
      express it (`grep -c 'relRepeat\|Codec\.' Varint.lean` = 0); `4.4` says "`encode
(decode s) = s` on canonical runs" while what landed is `∀ n, varintValue (varintEncode
n) = some n` — a _value_ roundtrip, and the byte roundtrip is false on non-canonical
      input (`varintValue [0x81,0x00] = some 1`, `varintEncode 1 = [1]`); `4.1` says "`#eval`"
      where the file has none. Fix: un-check, restate each as what landed.
- [ ] 10.4 **M4 — the rejection-law docstring is false about what it proved.** "the absence of
      a numeral and the absence of a value are the same fact" — measured false:
      `varintRun [0x05,0x80,0x80] = some ([], 5)` and `varintValue` = `some 5`, with two bytes
      of unterminated run silently discarded. Fix: state `varintValue bs = none ↔ varintRun bs
= none` and add the missing sentence — trailing bytes are not inspected.
- [ ] 10.5 **M6 — the ADDED requirement's "SHALL be expressed with the established repetition
      layer" is unsatisfiable as written.** `#check @Codec.satisfy` from `import BaseN.Varint`
      fails: the layer is not even reachable. Fix: drop the `SHALL`; record in the delta and
      D3 that the composition does not exist, with W-9's measurement attached.
- [ ] 10.6 **M7 — the delta's req-7 repair re-introduces the deleted `foldNormalizer`
      premise.** "the `Normalizer` law that makes the quotient type well-formed" — there is no
      quotient in `Base16`; `upperNormalizer` is a pointwise byte map. And `Axioms.lean:468`
      still names `foldList` as the quotient's definition in a section `headerNumbers` cannot
      read (it binds the module docstring only). Fix both, and scope the check's scope
      sentence honestly.

### 10.2 SHOULD

- [ ] 10.7 **S1** — "palindromic" is true (R15 confirms it) but it selects `[0x81,0x00]`, a
      simpler witness the module _already_ contains; the chosen witness is justified by being
      LEB128's real `16384`, not by the criterion.
- [ ] 10.8 **S2** — `ServesDigits`' rule is a necessary condition stated as if sufficient.
- [ ] 10.9 **S3** — the non-goal list omits "the value is the _first_ numeral".
- [ ] 10.10 **S4** — the out-of-alphabet scenario reads as universal; at 128 none exists.
- [ ] 10.11 **S5** — `design.md` D3's code sketch names `varint_roundtrip` and `Run ...`.
- [ ] 10.12 **S6** — the `eq_def` allowlist reason claims the proofs cite the equations by
      name; `grep -c eq_def Varint.lean` = 0.
- [ ] 10.13 **S7** — "five report no axioms" does not say it counts `gatedNames`, not blocks.

### 10.3 NITPICK

- [ ] 10.14 **N1** "an equality that is not there" → "…that does not hold". **N2** "every
      `n`" → "every `Nat`". **N3** the CHANGELOG table inherits M1. **N4** "two conventions"
      → "two definitions". **N5** req 7's scenario gives two contradictory reasons.
