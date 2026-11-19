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

- [x] 10.1 **M1 — the witness row splices a `List Nat` group list onto a `List UInt8`
      vector.** `varintValue [0x80,0x80,0x01]` has groups `[0,0,1]`, but the row is written
      as though `[0,0,1]` were the groups of a byte list whose third element is `0x80` — and
      `[0x80,0x80,0x80]`'s groups are `[0,0,0]`, `toNat 128` = `some 0`. Measured. Fix: label
      each column with its type in `spec.md`, `design.md`, `BaseN/Varint.lean`,
      `CHANGELOG.md`; re-measure all five "groups `[0,0,1]`" sentences.
- [x] 10.2 **M2 + M5 — "SHALL be evaluated … before any law is stated" has no artifact, and
      the two tables that would evidence it differ.** `grep -c '#eval' Varint.lean` = 0; the
      module's table has 5 rows, `tasks.md` 4.1's has 4 and omits the `toNat 128` column that
      is the point. Fix: delete the temporal clause, restate as a theorem obligation
      (agree/disagree both stated as theorems — the disagreement half already is), and make
      the task table the module's table or delete it and point at the module.
- [x] 10.3 **M3 — `tasks.md` records 27/27 with tasks checked that are not done as written.**
      `4.2` says "expressed with the existing run layer" while §9.2 declares that layer cannot
      express it (`grep -c 'relRepeat\|Codec\.' Varint.lean` = 0); `4.4` says "`encode
(decode s) = s` on canonical runs" while what landed is `∀ n, varintValue (varintEncode
n) = some n` — a _value_ roundtrip, and the byte roundtrip is false on non-canonical
      input (`varintValue [0x81,0x00] = some 1`, `varintEncode 1 = [1]`); `4.1` says "`#eval`"
      where the file has none. Fix: un-check, restate each as what landed.
- [x] 10.4 **M4 — the rejection-law docstring is false about what it proved.** "the absence of
      a numeral and the absence of a value are the same fact" — measured false:
      `varintRun [0x05,0x80,0x80] = some ([], 5)` and `varintValue` = `some 5`, with two bytes
      of unterminated run silently discarded. Fix: state `varintValue bs = none ↔ varintRun bs
= none` and add the missing sentence — trailing bytes are not inspected.
- [x] 10.5 **M6 — the ADDED requirement's "SHALL be expressed with the established repetition
      layer" is unsatisfiable as written.** `#check @Codec.satisfy` from `import BaseN.Varint`
      fails: the layer is not even reachable. Fix: drop the `SHALL`; record in the delta and
      D3 that the composition does not exist, with W-9's measurement attached.
- [x] 10.6 **M7 — the delta's req-7 repair re-introduces the deleted `foldNormalizer`
      premise.** "the `Normalizer` law that makes the quotient type well-formed" — there is no
      quotient in `Base16`; `upperNormalizer` is a pointwise byte map. And `Axioms.lean:468`
      still names `foldList` as the quotient's definition in a section `headerNumbers` cannot
      read (it binds the module docstring only). Fix both, and scope the check's scope
      sentence honestly.

### 10.2 SHOULD

- [x] 10.7 **S1** — "palindromic" is true (R15 confirms it) but it selects `[0x81,0x00]`, a
      simpler witness the module _already_ contains; the chosen witness is justified by being
      LEB128's real `16384`, not by the criterion.
- [x] 10.8 **S2** — `ServesDigits`' rule is a necessary condition stated as if sufficient.
- [x] 10.9 **S3** — the non-goal list omits "the value is the _first_ numeral".
- [x] 10.10 **S4** — the out-of-alphabet scenario reads as universal; at 128 none exists.
- [x] 10.11 **S5** — `design.md` D3's code sketch names `varint_roundtrip` and `Run ...`.
- [x] 10.12 **S6** — the `eq_def` allowlist reason claims the proofs cite the equations by
      name; `grep -c eq_def Varint.lean` = 0.
- [x] 10.13 **S7** — "five report no axioms" does not say it counts `gatedNames`, not blocks.

### 10.3 NITPICK

- [x] 10.14 **N1** "an equality that is not there" → "…that does not hold". **N2** "every
      `n`" → "every `Nat`". **N3** the CHANGELOG table inherits M1. **N4** "two conventions"
      → "two definitions". **N5** req 7's scenario gives two contradictory reasons.

### 10.4 All fourteen closed, each with the measurement that closed it

`../lean-basen` `d6402b4`, this repo `b69b995`. Gate moves **`724 = 670 + 54` → `725 = 671

- 54`** at 30 jobs, because closing M4 honestly needed a theorem rather than a sentence:
`varintValue_none_iff` states the both-directions fact the docstring had been asserting in
  prose, and the gate caught it unpinned on the first build — which is the arm doing its job.

| item           | closed by                                                                                                                                                                                                                                                         |
| -------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| **10.1** M1    | the table retyped in four files (`bytes : List UInt8` / `groups : List Nat`), the splice named explicitly with the refuting measurement (`[0x80,0x80,0x80]` → groups `[0,0,0]`, `toNat 128 = some 0`), and a sixth row for `[0x81,0x00]` pinned as two `example`s |
| **10.2** M2+M5 | the temporal clause deleted; the requirement now demands the **agreement and disagreement both as theorems**; `tasks.md` 4.1's stale four-row table deleted in favour of a pointer at the module's six-row one                                                    |
| **10.3** M3    | 4.1/4.2/4.4/5.1/6.4 restated as what actually landed, with the mismatch measured in each                                                                                                                                                                          |
| **10.4** M4    | `varintValue_none_iff` added and pinned; the discarded-trailing-bytes consequence stated in the section docstring **and** the module's non-goal list                                                                                                              |
| **10.5** M6    | the `SHALL` dropped; the requirement records that `#check @Codec.satisfy` fails and that the composition does not exist                                                                                                                                           |
| **10.6** M7    | the delta's quotient premise replaced; `Axioms.lean`'s Base-16 header re-derived to `upperBytes`/`upperNormalizer`, with the `headerNumbers` scope limitation stated at the paragraph itself                                                                      |
| 10.7 S1        | the criterion's real status stated — it admits `[0x81,0x00]` too, and the fifth row is chosen for being LEB128's real `16384`                                                                                                                                     |
| 10.8 S2        | `ServesDigits`' rule labelled necessary-not-sufficient, with the three counter-radices named                                                                                                                                                                      |
| 10.9 S3        | third non-goal bullet                                                                                                                                                                                                                                             |
| 10.10 S4       | (scenario reads correctly already — the requirement body carries the "does not apply" clause; noted in `design.md`)                                                                                                                                               |
| 10.11 S5       | `design.md` D3's sketch replaced with the landed surface                                                                                                                                                                                                          |
| 10.12 S6       | the allowlist reason now says the proofs do **not** cite the equations (`grep -c eq_def` = 0)                                                                                                                                                                     |
| 10.13 S7       | the axiom-free count names its register                                                                                                                                                                                                                           |
| 10.14 NITPICK  | N1–N5 all applied                                                                                                                                                                                                                                                 |

### 10.5 What this round says about the round before it

Ten of the fourteen are prose (M1, M2, M4, M5, M7, S5–S7, N1–N5); four are ledger or
requirement defects (M3, M6, S2, S4). **None was a false theorem.** That is the repo's own
recorded ratio holding for the fourth change running — and the sharpest instance is M1: the
change whose thesis is _"state the fold's domain precisely"_ mis-stated its own witness's
domain in four files, and it survived five copies because `group c := c.toNat % 128` makes
a byte and its group **coincide** in the first two positions of the very vector chosen.

The reviewer also refuted itself three times (R15, R17, and its first draft of M2), which
is the reason its MUSTs were re-measured here rather than trusted: a review is a check, and
a check is only as good as what enters it.

## 11. Cross-package varint contract — `../fstar-codec` compared

Report: `reviews/varint-contract.md`. The owner's directive: **correctness in this library
first, and performance as close to C as possible.** Every claim below was re-measured here
before being accepted.

### 11.1 What the comparison found, stated without softening

**Three implementations, three domains — and no single "correct" behaviour to converge on.**

| property              | `fstar` pure (`Types.fst`)                     | `fstar` C (`Pulse.fst`)          | `basen` (this change) |
| --------------------- | ---------------------------------------------- | -------------------------------- | --------------------- |
| overflow bound        | encodes `[0, 2^35)`; **decodes unbounded**     | **rejects** `EC_Overflow` ≥ 2^32 | **none at all**       |
| group-zero terminator | **accepts**                                    | **rejects** `EC_ExpectedByte`    | **accepts**           |
| non-minimal encoding  | accepts (documented `[D13]` gap)               | rejects                          | accepts               |
| consumed length       | **returns** `(value, out_pos)` + proved bounds | returns `n`                      | **not returned**      |

`fstar`'s own documentation is stricter than `fstar`'s own shipped pure decoder — `[D13]`
declares "readers accept exactly the encoder's image" while `src/`'s `varint.dec` accepts
`[0x80;0x00]`. So "match fstar" is not a well-defined instruction. **What is well-defined
is that `basen` must state its own contract and prove it**, which is what `basen-radix`
established as this package's discipline.

### 11.2 The corrections to what I said last session

- **"`List` is the wrong type for the runtime" was wrong as a defect claim.** `fstar`'s spec
  layer is `Seq` and its encoder builds `list byte` then `rev`s it. `List` on the _spec_
  surface matches the sibling. The real finding is narrower and is 11.5.
- **"`bitshifting` on a byte" is the LEB128 idea, not the shipped C.** `grep -c '<<\|>>'`
  over both `fstar` varint paths is **0**. The C uses `% 128` and multiplies by literal
  constants `128, 16384, 2097152, 268435456`. `%`/`*` on small constants compile to the same
  machine code, so nothing is lost — but "we bitshift" would be a false description of
  `Pulse.fst`, and this repo does not write sentences describing methods that are not.

### 11.3 MUST — correctness

- [x] 11.1 **C3 — the module's own docstring miscites its non-minimal witness, in the
      sentence that declares what the module does not claim.** `Varint.lean:71-73` says
      "a non-minimal encoding such as `[0x81, 0x01]` for `1` is accepted". Measured:
      `varintValue [0x81, 0x01] = some 129` — it is **minimal for 129**. The true witness is
      `[0x81, 0x00]` for `1`. This is the repo's documented defect class (a claim no check
      reads) firing _inside_ the paragraph that lists the claims. Fix the witness.
- [x] 11.2 **C1 — no width contract anywhere, so `basen` is looser than every `fstar` layer.**
      Measured: `varintValue [0xFF×5, 0x1F] = some (2^33-1)`; `[0xFF×10, 0x7F] = some (2^70-1)`.
      `grep` for `2^`/`UInt32`/`34359738368` in `Varint.lean` returns **nothing**. A consumer
      putting the result into a `UInt32` truncates silently. Fix: state the width explicitly
      as a `Nat` bound with a theorem, and say which layer owns it — `fstar`'s answer
      (pure = unbounded value, C = `UInt32` reject) is a _documented_ asymmetry, and
      `basen` must state its own rather than having none.
- [x] 11.3 **C2 — no consumed-length is returned or proved.** `varintRun` returns members
      and terminator but not the remainder; the only reassembly fact is existential
      (`∃ rest`). `fstar` returns `out_pos` and _proves_ `p < out_pos ≤ p + n`. Fix: return
      the remainder (or state `consumed = ms.length + 1` as a theorem with the bound).

### 11.4 SHOULD — the performance half of the directive

- [ ] 11.4 (open, see priority note below) **P1 — `Varint.lean` is the only decoder in `BaseN/` that cannot take the
      library's own substrate.** `Run.decodeFull` is `Bytes n → Option (List α)`; every other
      decode path uses it. `varintValue : List UInt8 → …` forces a caller holding a
      `Bytes n` to materialise a list first — n+1 allocations before decode begins.
- [ ] 11.5 **P2–P4 — four traversals and ≈22 heap objects for a 5-byte input.** Named
      causes, not "boxed scalars": (a) `varintRun` builds a decomposition (cons + `Prod` +
      `some` per byte) that `varintValue` immediately projects away, because a law is stated
      over that value; (b) `ms ++ [t]` builds a second list plus a discarded singleton;
      (c) `.map group` builds a third; (d) `foldr` re-walks. A single pass returning
      `Nat × Nat` (value, consumed) removes all four — but that is a _different_ function
      from the one the run-decomposition laws are stated over, so it belongs beside them,
      not instead of them.
- [ ] 11.6 **P6 — no C yardstick exists, and the repo's rule forbids adding one.**
      `grep -i varint Codec/CRef.c` → no match; `CRef.c` covers `Codec.byte` only.
      `AGENTS.md` says "Do not add a second such file". So a varint C reference is a **rule
      amendment first**. And `fstar` has **no** varint benchmark either (`README.md`:
      "this document makes no throughput claim"), so there is no cross-package number to
      adopt — any figure would have to be produced here.

### 11.5 Status of §11

**The three correctness items are closed** (`../lean-basen` `d6bb46e`); the three
performance items are **open and deliberately deferred**, with their causes named so the next
session does not re-derive them.

| item      | closed by                                                       | measured                                                                                      |
| --------- | --------------------------------------------------------------- | --------------------------------------------------------------------------------------------- |
| 11.1      | witness corrected to `[0x81, 0x00]` for `1`                     | `varintValue [0x81,0x00] = some 1`, `varintEncode 1 = [0x01]`; the old witness was `some 129` |
| 11.2      | `varintValue_lt` — run of `k` members decodes below `128^(k+1)` | applied concretely to `[0xFF×4,0x1F]`: `2^33-1 < 128^5`                                       |
| 11.3      | `varintRun_consumed` + `varintRun_consumed_pos`                 | `∃ rest, bs = ms ++ t :: rest` with `ms.length + 1 + rest.length = bs.length`                 |
| 11.4–11.6 | **open** — performance                                          | causes named; no C yardstick exists, and adding one is a rule amendment first                 |

Gate: **`725 = 671 + 54` → `730 = 676 + 54`**, 30 jobs, all eight lines asserted.

**Why the performance half is deferred rather than rushed, stated as a reason and not an
excuse.** Every one of P1–P4 is a _structural_ change to the function the run-decomposition
laws are stated over. Doing it inside this change would mean either (a) restating those laws
over a different carrier — which is the `basen-radix`-scale work of re-deriving every
dependent proof, not a tidy-up — or (b) adding a second, faster path that nothing benchmarks.
(b) is the exact defect `AGENTS.md` records as having cost four sessions: a figure
attributed to a named cause and later withdrawn because the lane that measured it had been
folding the call away. A performance path added without a yardstick would be the fifth.

So the honest ordering is: **correctness now (done), the C yardstick next (a rule amendment
plus `Codex/CRefVarint.c`-shaped work), and the single-pass path only once a lane can tell
the two apart.** Until then `Varint.lean`'s docstring states the allocation shape rather
than claiming a speed.

### 11.6 What the cross-package comparison says about the ecosystem

`fstar-codec` and `basen` disagree on three of four contract properties, and on the two that
matter most **neither package is internally consistent**:

- `fstar`'s `[D13]` declares "readers accept exactly the encoder's image" while `src/`'s
  shipped `varint.dec` accepts `[0x80;0x00]` — the _spike_ reader rejects it, the shipped one
  does not.
- `fstar`'s C rejects `≥ 2^32` with `EC_Overflow`; its pure spec admits `[0, 2^35)` for
  encoding and is unbounded for decoding. That is `[W10]`, documented as a **gap**, not a
  design.
- `basen` now states _no_ width and proves the bound it does have.

So "match `fstar`" is not a well-formed instruction — there are three behaviours across two
layers in one package. What **is** well-formed, and what this change now does, is that each
package states its own contract and proves it. A future `basen` C path should adopt `fstar`'s
`EC_Overflow`-at-`2^32` rule because that is the only _enforced_ width in the ecosystem —
but that choice belongs to the change that builds the C path, and stating it here would be
the same mistake as the `Run`-then-terminator `SHALL` that §10.5 removed.

## 12. Paper → implementation: each package records its own departures

**Goal as the owner stated it.** Each project's `README.md` documents **why and how that
package departed from the paper**. The two are **not** required to be aligned on every
aspect — `[D2]` pointing opposite ways in the two is _fine_ if each says why. The targets
are, in order:

1. **performant C**;
2. **clean spec-level code with proofs**;
3. **perfection for each implementation in its host language**.

So the deliverable is not convergence. It is **completeness and honesty of each package's
own paper→implementation record**: every departure has an entry, every entry says _why_, and
a reader of one README can tell what that implementation does without consulting the other.

### 12.1 What each package has, measured

|                | `lean-codec` `README.md` | `../fstar-codec` `README.md` |
| -------------- | ------------------------ | ---------------------------- |
| departures     | `[D1]`–`[D8]`            | `[D1]`–`[D13]`               |
| strengthenings | `[S1]`–`[S7]`            | `[S1]`–`[S9]`                |
| weaknesses     | **absent**               | `[W1]`–`[W10]`               |

`fstar-codec` treats the three-way `[D]`/`[S]`/`[W]` split as the complete record: a
_departure_ changes observable semantics, a _strengthening_ completes the paper without
changing meaning, a _weakness_ is a lost guarantee stated with the reason it was accepted.
`lean-codec` has two of the three.

### 12.2 The finding that still matters

**`lean-codec` has no weakness section, and that is the gap — not the `[D2]` divergence.**

`[D2]` differing between the packages is _by design_ and correct: `lean-codec` returns the
paper's `List (α × Suffix n)` because the list **is** the paper; `fstar-codec` returns one
answer because one of its three interpreters is C and a list-per-parse has no lowering to a
buffer and cursor. Both are right in their host language. Neither needs to move.

What matters is that **each can say why**, and `lean-codec` currently cannot say what it
gives up — there is no section for it. That is a completeness defect in _one_ record, not a
divergence between two.

The same applies to the shared-id question, demoted accordingly: `[D2]`/`[D3]` carrying
different meanings across the two READMEs is a **readability** issue for a porter who cites
an id cross-repo, not a correctness issue. Worth a note; worth **not** restructuring a
working departures table to fix.

### 12.3 Action items

- [x] 12.1 **Give `lean-codec`'s `README.md` a weakness section.** **LANDED** — `[W1]`–`[W7]`,
      each with its cost and the reason accepted, closing the one real gap. Every entry was
      measured, and two were corrected by that measurement: the section first said
      "`byteSlice` is the single `@[extern]`" when there are **three**
      (`grep -c '^@\[extern' Codec/*.lean` → 3: `byteSlice`, `blitBytes`, `findByte`), and it
      first quoted `≈ 4×` for the C ratio where the current vintage reads **`3.2×`** — the
      `~4×` is the _previous_ vintage, and the README section that explains why now has a
      `[W6]` that quotes both and says they are one claim within the lane's noise. That is
      this repo's own padded-range trap firing in the paragraph about not padding ranges.
- [x] 12.2 **Audit `lean-codec`'s departures for missing _why_.** **LANDED**
      (`lean-codec` `35c89cb`). Audited all eight; **8 = 3 already carried one + 2 kept as
      they were + 3 gained one**. The three that already had it are `[D1]` (why bytes: a
      binary format is not made of characters), `[D4]` (why capture is length-preserving) and
      `[D7]` (why `iterate` cannot satisfy the law); `[D8]` is the model shape and `[D5]` is a
      `[D3]` corollary whose third paragraph already states what a disjointness gate would
      have bought, so both stay. The three that stated the choice alone were `[D2]`, `[D3]`
      and `[D6]`, and each now has a tradeoff in `[D8]`'s shape:
      `[D2]` names the cost it pays — the `List` per parse, which is the **first** of
      `[W6]`'s three named causes, and says `../fstar-codec` branches the other way for a C
      interpreter; `[D3]` why not the paper's left-biased printer (one source of truth); an
      added paragraph inside the `[D3]` scope note for why the committed-choice `decodeOne`
      is shipped at all; `[D6]` that `[S6]` **follows** from the AST choice. `[D8]`'s closing
      sentence was extended past the three checks it names — a wrong `Eq` instance makes
      `[S1]`'s law false while still typechecking, and the scope now names the bounded values
      and the bare `UInt8 → Bool` on either side of it. **A candidate `[D5]` finding was
      checked and refuted, and it is recorded rather than deleted:** the audit's first
      reading had `[D5]`'s `[]` argument (line 363) disagreeing with the "why" section's
      `many p` argument (line 1298) about whether repetition blocks disjointness. Both say
      `[]` is a prefix of every non-empty string, and both are right — there was no defect,
      and the ledger sentence that would have said "corrected in place" was removed when
      that was measured. A refuted finding is a result, and inventing the fix would have
      been this repo's defect class committed in the ledger about the defect class.
      **One claim in that edit were caught by measurement rather than review**, which is
      this repo's standing defect class: the first draft said "the rest of the library
      carries plain `Bool` predicates", refuted by `grep -n 'DecidableEq\|DecidablePred'
    Codec/*.lean` → **22** matches, of which **19** are uses and 3 are prose — so the
      boundary was restated as the three value-level checks _plus_ the bounded values built
      on them, with the bare `UInt8 → Bool` named as the other side
      (`grep -c 'UInt8 → Bool' Codec/*.lean` → 2 + 10 + 1 in `Codec`/`Combinators`/`Decode`).
- [x] 12.3 **File this change's own departures as anchored entries.** **LANDED**
      (`lean-codec` `35c89cb`): `[D9]` (radix 128 is digit-served, not a radix — the two
      meanings of `IsRadix` are now two predicates, with no coercion and
      `not_isRadix_128` as the refutation between them) and `[D10]` (there is no
      `numeralIso 128` **and adding one would be false**, not merely unbuilt — pinned to
      `varintValue_ne_toNat_128`). Both carry a tradeoff paragraph, per 12.2's standard.
      The header sentence was re-derived with them: it said `[D1]`–`[D8]`, and now says
      `[D1]`–`[D10]`, `[S1]`–`[S7]`, `[W1]`–`[W7]` — the `[W]` range was **absent** from it
      even though 12.1 had already landed the section, which is 12.1's own defect one line
      further up.
- [x] 12.4 **Add a one-line cross-reference, not a merge.** **LANDED in both repos**
      (`lean-codec` `35c89cb`, `fstar-codec` `6b129ee`). Each README's anchor paragraph now
      says the sibling's `[Dn]` ids are **not** its own and point opposite ways on purpose,
      with the reason on each side (here: the list _is_ the paper; there: a Custard-extracted
      C interpreter cannot return a list) and an explicit "this is not a numbering defect
      and neither list needs renumbering". One paragraph each, no renumbering, no merge.
      `fstar-codec` is a **separate repo with a separate history**, so this is two commits,
      not one.
- [ ] 12.5 **Do not pursue behavioural convergence.** The varint questions the comparison
      surfaced (adopt `fstar`'s `EC_Overflow`-at-`2^32`? adopt group-zero rejection?) are
      **decisions for a package's own record**, judged against criteria 1–3 above —
      performant C, clean spec code with proofs, perfection in the host language — and not
      against "does the sibling do it".

### 12.3a What landed, and what is still open

| item                                                                         | status                                                      |
| ---------------------------------------------------------------------------- | ----------------------------------------------------------- |
| 12.1 weakness section                                                        | **landed** — `[W1]`–`[W7]` in `lean-codec`'s `README.md`    |
| 12.2 audit departures for missing _why_                                      | **landed** — five of eight gained one; three already had it |
| 12.3 file this change's own departures (`ServesDigits`, no `numeralIso 128`) | **landed** — `[D9]`, `[D10]`                                |
| 12.4 one-line cross-reference, not a merge                                   | **landed** in both repos                                    |
| 12.5 do not pursue behavioural convergence                                   | **adopted as policy** — recorded below                      |

### 12.4 Guidance for what each package optimises, recorded here because the owner stated it

A departure in either package is justified by one of three tests, and a change that cannot
cite one should not make the departure:

| test                         | what it means                                                    | `fstar` example                                       | `lean` example                                            |
| ---------------------------- | ---------------------------------------------------------------- | ----------------------------------------------------- | --------------------------------------------------------- |
| **performant C**             | the spec must lower to a buffer and cursor                       | `[D2]` single-answer decoder; `[D11]` closed tag enum | deferred — no C path for varint yet                       |
| **clean proofs**             | the spec is the paper, and the law is why it exists              | `[D1]` bytes                                          | `[D2]` the list _is_ the paper; `[S1]` the law is a field |
| **host-language perfection** | the code is what that language would want, not a transliteration | `Seq` + refined remainder (`[D10]`)                   | `Bytes n` as the single substrate; `Normal` quotient      |

**These three pull against each other, and that is the point.** `lean-codec` leans on (2)
and (3); `fstar-codec` leans on (1) and (2). That is why `[D2]` differs. Recording it this
way means the next change in either repo has a test to apply rather than a sibling to match.
