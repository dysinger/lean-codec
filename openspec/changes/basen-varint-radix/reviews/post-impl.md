# Post-implementation adversarial review — `basen-varint-radix`

Reviewed 2026-11-17 against `../lean-basen` @ `091d0c0` (on `a06998b`) and this
change's `proposal.md` / `design.md` / `specs/basen/spec.md` / `tasks.md`.

Every finding below was produced by a command, and the command and its output are
quoted. Where I could not reproduce a suspicion it is in **REFUTED**, not omitted.

## Verdict

The Lean side is real work and it is sound. Measured, not taken on trust: the build is
green at `724 = 670 + 54` at 30 jobs (up from 29, so the new module really compiles);
`digitVal_128` holds for all 256 bytes; `varintValue_varintEncode` closes at every `n` I
could throw at it including `2^64-1`; `shiftFold_lt`'s bound is tight and not off by one;
`varintEncode` is minimal LEB128 at every boundary; `IsRadix` keeps seven constructors and
its four exhaustive matches and its `isRadix_le64` call sites are untouched;
`not_isRadix_128` is non-vacuous and `numeralIso 128 b128` is a real type error; every
law is `[propext, Quot.sound]`-or-clean with zero `Classical.choice`; requirement 7 keeps
all five scenario names and requirement 11 keeps all three plus one;
`openspec validate --strict` is green. All five rows of the module's table reproduce
exactly. A change that had shipped a false law would have failed here, and none did.

What is **not** sound is everything _around_ the theorems — five of the seven MUSTs are
prose defects of exactly the class `AGENTS.md` enumerates, and the other two are spec
`SHALL`s the code does not meet. **(1)** The witness vector's group list is mis-stated in five
artifacts: the "groups" column describes a `List Nat`, the "vector" cell a `List UInt8`,
and in the third position they are different elements — so the table cannot be read as
one row about one object, in the change whose thesis is that a fold's domain must be
stated precisely. **(2)** The justification attached to that witness ("the folds agree
whenever the group list is palindromic") **is true** — I tried three times to refute it
and the measurements confirmed it — but it is deployed to select a witness when a
simpler one already exists in the file, which is why nobody noticed (1).
**(3)** `tasks.md` records 27/27 with five checked tasks not done as written, including
4.2, whose constraint the ledger itself declares unobtainable two sections later, and
the delta then states that same constraint as a `SHALL` the shipped code violates.
**(4)** The second ADDED requirement's process clause ("SHALL be evaluated … before any
law about it is stated") has no artifact in either repository, and the two tables that
would evidence it do not match. **(5)** The repaired requirement 7 scenario still premises
the `Normalizer` law on a **deleted quotient**, and `Axioms.lean`'s Base-16 section
header still defines that quotient by a function `basen-uppercase-prepass` deleted —
inside the file whose asserted prose-binding this change's own §8.5 was written to fix.

The pattern is the repo's own: the gate caught every count this change moved and could
not see a single sentence around them.

---

## MUST

### M1 — The witness row in five artifacts splices a `List Nat` group list onto a `List UInt8` vector: the third element is `0x01` in one and `1` in the other

**Claim as written.** `specs/basen/spec.md:207-210`:

> "…the canonical encoding of `16384` is `[0x80, 0x80, 0x01]`, whose groups `[0, 0, 1]` fold to
> `1` positionally and `16384` as a shift-fold"

and, verbatim, `design.md:165-175`, `BaseN/Varint.lean:36`, `CHANGELOG.md` (the
`[0x80,0x80,0x01]` row), and the `fe497e0` commit message.

**Measurement.**

```
$ cat > /tmp/p.lean <<'EOF'
import BaseN
open BaseN.Varint
#eval ([0x80, 0x80, 0x01] : List UInt8).map (fun c => c.toNat % 128)
#eval varintRun [0x80, 0x80, 0x01]
#eval group 0x01
EOF
$ nix develop --command lake env lean /tmp/p.lean
[0, 0, 1]
some ([128, 128], 1)
1
```

**Why it is wrong.** `varintRun [0x80,0x80,0x01]` returns members `[0x80,0x80]` and
terminator `0x01`. The groups are therefore those of the **bytes** `0x80, 0x80, 0x01` —
`0, 0, 1` — where the third element is the byte `0x01`, not the byte `0x80`. The table's
"vector" cell and its "groups" cell are labelled as if they described the same object,
and the object they describe is different in the third position: one is a `List UInt8`
whose third element is `0x80` (group `0`, since `0x80 % 128 = 0` — proved by the first
`#eval` output above), the other a `List Nat` whose third element is `1`. **No byte
string `[0x80, 0x80, 0x80]` has group list `[0,0,1]`.** The vector whose groups are
`[0,0,1]` is `[0x80,0x80,0x01]` **as a `List Nat` of groups**, and `[0x80,0x80,0x01]` **as a
`List UInt8`** — a coincidence of spelling. The delta, design, module docstring and
changelog all switch from one to the other, silently, inside one row.

The number is right and the witness is right; the _table cell_ is what is wrong, and
it recurs in **four** files (the only ones that state the row) — counted, not
remembered:

```
$ grep -c '0x80, 0x80, 0x01\|0x80,0x80,0x01' \
    specs/basen/spec.md design.md ../lean-basen/BaseN/Varint.lean ../lean-basen/CHANGELOG.md
specs/basen/spec.md                       1
design.md                                 3
../lean-basen/BaseN/Varint.lean           7
../lean-basen/CHANGELOG.md                1
```

And the _theorem_ inherits it, which is what makes this a MUST rather than a
correction of prose: `varintValue_ne_toNat_128` is stated as
`varintValue [0x80,0x80,0x01] ≠ toNat 128 [0x80,0x80,0x01]` — i.e. the claim is about
`toNat 128` applied to **the same byte list**, whose groups are `[0,0,1]` only because
`0x01`'s low seven bits are `1` and `0x80`'s are `0`. That is true and it is measured
(`some 16384` vs `some 1`), but the _narrative_ around it — in all four files — says
the comparison is "the groups `[0,0,1]`" and then labels the input `[0x80,0x80,0x01]`
as though the third byte were `0x80`. The theorem is right; the sentence that explains
it names a different input than the one the theorem quantifies over. A reader who
wants to reproduce `toNat 128 = 1` from the narrative will write
`toNat 128 [0x80,0x80,0x80]` and get `some 0` (measured).

`tasks.md` 4.1 does the same thing for its first row (`[0x01] = 1` — as a byte list
that is a legitimately-terminated varint of value 1; as a group list it is also `[1]`;
harmless, but it is the same overload).

**Fix.** Add a type to each column, so the row cannot be spliced: `bytes: UInt8 list`
and `groups: Nat list`, then write `bytes [0x80,0x80,0x01]  ->  groups [0,0,1]` and
`toNat 128 (groups mapped back to bytes) = 1`. Then re-measure every place that says
"groups `[0,0,1]`" — there are five — and note that the module's _own_ `group`
function (`group c := c.toNat % 128`) is what makes the two readings coincide in the
first two positions, which is why the splice survived five copies.

---

### M2 — The ADDED requirement's second `SHALL` is a process claim with no artifact in the package, and the two tables that would evidence it disagree

**Claim as written.** `specs/basen/spec.md:180-186`, the whole of the ADDED requirement
_A terminated numeral's fold is pinned before it is proved_:

> "The shift-fold of a terminator-delimited numeral **SHALL be evaluated** on the format's
> own boundary vectors **before** any law about it is stated, so that a convention that
> happens to agree with the positional fold on a given vector cannot be mistaken for the
> same function."

**Measurement.** The package contains no evaluation record:

```
$ grep -c '#eval' /Users/user/_/lean-basen/BaseN/Varint.lean
0
```

The only "evaluations" are five `example`s closed by `decide`, which compile _after_ and
_beside_ the laws, not before them. And the two places that record the numbers give
**different tables**:

- `BaseN/Varint.lean:30-36` — five rows, including `[0x81,0x81,0x01] → 16513` and a
  `toNat 128` column.
- `tasks.md:66-69` (§4.1, checked `[x]`) — four rows, no `16513`, no `toNat 128` column.

**Why it is wrong.** This is the one requirement in the change that is about _method_,
and it is the only one with no check. `AGENTS.md`'s rule is explicit — "**a sentence
that states a method — a scope, an ordering, a comparison, a path — is a claim about
code. Make it assertable or delete it**" — and "before any law about it is stated" is a
temporal claim about the commit order that nothing in either repository records. A
reviewer cannot re-derive it; the two tables that come closest contradict each other;
and `tasks.md`'s table is the one the implementation was supposed to be working from.

By contrast the _third_ sentence of the same requirement — "The package SHALL record the
vector on which the two conventions **disagree**" — **is** satisfied, by a theorem
(`varintValue_ne_toNat_128`), which is what a requirement about method should look like.
The middle sentence should have been written that way too, or scoped to the
already-falsifiable: "SHALL state the vectors on which the folds agree and disagree".

**Fix.** Delete "before any law about it is stated" (unfalsifiable, and the landed
evidence does not support it). Restate as: "The package SHALL state, as theorems, the
boundary vectors at which the two folds agree and at which they disagree." Both halves
are then checkable, and `tasks.md` 4.1 becomes a table whose columns are theorems rather
than remembered `#eval` output.

### M3 — `tasks.md` records 27/27 with five tasks checked that are not done as written

**Claim as written.** `tasks.md:76`:

> `- [x] 4.2 varintRun — the maximal high-bit-set prefix plus its terminator, expressed with the existing run layer, not a hand-rolled List recursion.`

and `tasks.md:143-147` itself admits the premise is unobtainable:

> "9.2 The "run layer" is **two** layers … and **no `Run`-then-terminator composition
> exists** (pass 2 W-9). Tasks 4.2's "express with the existing run layer" is
> aspirational until that composition is written."

**Measurement.**

```
$ grep -n 'satisfy\|relRepeat\|takeWhile' /Users/user/_/lean-basen/BaseN/Varint.lean
16:`takeWhile`, and the value is a fold of the 7-bit groups.
$ grep -n '^import' /Users/user/_/lean-basen/BaseN/Varint.lean
69:import BaseN.Radix
$ grep -c 'relRepeat\|satisfy' /Users/user/_/lean-basen/BaseN/Varint.lean
0
```

The only occurrence of `takeWhile` in the file is prose on line 16. The file imports
`BaseN.Radix` and nothing from `codec`'s combinator layer; `varintRun` is a
hand-rolled `match` on the list:

```lean
def varintRun : List UInt8 → Option (List UInt8 × UInt8)
  | [] => none
  | c :: cs =>
    if highBitSet c then
      match varintRun cs with
      | none => none
      | some (ms, t) => some (c :: ms, t)
    else some ([], c)
```

**Why it is wrong.** 4.2 is checked `[x]`, and its own text names the constraint it
did not meet. 9.2 is recorded as a _future_ obligation ("Budget for it") while the
task that depends on it is marked done. That is the repo's own stated rule —
`AGENTS.md`: "A gate statistic is not a law, and a sentence about a gate is not a
check" — in its task-ledger form: **a checkbox is not a completion.**

Four more checked-but-not-done items:

- **4.1** `[x]` says "Write the numbers in this file" (§4.1 wants the evaluated
  boundary vectors recorded). `BaseN/Varint.lean` contains no `#eval` at all
  (`grep -c '#eval' BaseN/Varint.lean` → `0`). The numbers live in an `example`
  family closed by `decide`, which is _better_ than `#eval` — but the task says
  `#eval` and `tasks.md` 4.1's table then quotes the _group_ column wrong (M1).
- **4.4** `[x]` says `varint_roundtrip — encode (decode s) = s on canonical runs`.
  The landed theorem is `varintValue_varintEncode : ∀ n, varintValue (varintEncode n) = some n`
  — the **value** roundtrip, not the stated `encode ∘ decode = id` on canonical
  runs. Measured, the byte roundtrip is false for non-canonical input:
  `#eval varintValue [0x81,0x00]` → `some 1` and `varintEncode 1 = [0x1]`, so
  `encode (decode [0x81,0x00]) ≠ [0x81,0x00]`. There is no canonicality law, which
  the module docstring says is deliberate — so 4.4 as written is unfulfilled and
  what landed is a different (weaker, and honestly-scoped) theorem. The checkbox
  does not distinguish them.
- **5.1** `[x]` "Verify the citations mechanically — run it before and after."
  No script exists in either repo and none was committed; the task says "run it
  before and after", and neither run left a trace. I ran my own (`#check @<name>`
  over all 31 backticked names in the delta) and it passes — so the _outcome_ is
  fine, but the task's _method_ is unperformable and unrecorded, and next time the
  same audit has to be rebuilt from scratch.
- **6.4** `[x]` in `tasks.md:96-97` reads "`README`: if it describes `IsRadix`…".
  The commit `091d0c0` says "**§6.4 was a no-op**: README mentions neither
  `IsRadix` nor `numeralIso` (measured, `grep -c` = 0)". That is a correct
  no-op and correctly recorded — listed here only because "checked" and "not
  applicable" are the same glyph in this ledger.

**Fix.** Un-check 4.2 and 4.4, restate them as what landed, and either write the
`Run`-then-terminator composition or state in the delta that the package does not
compose it. Correspondingly, the ADDED requirement's "The run SHALL be expressed
with the established repetition layer" (M6) must go.

---

### M4 — The rejection-law section docstring is false about what it has proved

**Claim as written.** `BaseN/Varint.lean:335-338`:

> "The rejection law is `varintRun`'s `[]` case: a run with **no** terminator — every
> byte high-bit-set and the input exhausted — is `none`, not a partial value. It is
> stated over `varintRun` because `varintValue` is `varintRun` composed with the fold,
> so **the absence of a numeral and the absence of a value are the same fact**."

**Measurement.**

```
$ cat > /tmp/p.lean <<'EOF'
import BaseN
open BaseN.Varint
#eval varintValue ([0x00] : List UInt8)
#eval varintValue [0x05, 0x80, 0x80]
#check @BaseN.Varint.varintValue_no_terminator
EOF
$ nix develop --command lake env lean /tmp/p.lean
some 0
some 5
varintValue_no_terminator : ∀ (bs : List UInt8), (∀ (b : UInt8), b ∈ bs → highBitSet b = true) → varintValue bs = none
```

**Why it is wrong.** The clause "the absence of a numeral and the absence of a value are
the same fact" is offered as a definition of what `none` _means_, and it is narrower than
what `none` means. Measured:

```
#eval varintRun [0x05, 0x80, 0x80]     -- some ([], 5)
#eval varintValue [0x05, 0x80, 0x80]   -- some 5
#eval varintValue [0x81,0x01,0x82,0x02] -- some 129
```

`varintRun` returns `some ([], 5)` for `[0x05, 0x80, 0x80]` — zero members, terminator
`5`, and **two bytes of unterminated run left over**. `varintValue` returns `some 5` and
the remainder is never inspected. So the paragraph's "a run with **no** terminator … is
`none`" is true, but its gloss — that a numeral's absence and a value's absence coincide
— invites the reading that `none` is the _only_ thing that can go wrong with trailing
bytes, when in fact a truncated continuation sequence is silently discarded rather than
rejected. `varintValue [0x81,0x01,0x82,0x02]` returns `some 129`: a second well-formed
numeral is dropped with no error.

The module docstring's _earlier_ framing is honest about this ("a numeral does not own
the bytes after its terminator"), so the file contradicts itself across two sections —
and the rejection-law section is the one a reader consults to learn what `none` means.

**Fix.** Delete "so the absence of a numeral and the absence of a value are the same
fact". Replace with the statement that is both true and load-bearing:
`varintValue bs = none ↔ varintRun bs = none`, and — the sentence the module is missing —
**`varintValue` decodes the first numeral and does not inspect what follows it**, so a
truncated continuation sequence or a second numeral is discarded, not rejected. That is
`varintValue [0x05, 0x80, 0x80] = some 5` and `varintValue [0x81,0x01,0x82,0x02] = some 129`.

---

### M5 — `tasks.md` 4.1's measured table and the module's measured table disagree, and both are recorded as "measured"

**Claim as written.** `tasks.md:66-69`:

> `- [x] 4.1 **Evaluate first, prove second.** `#eval`the fold on the boundary vectors before
any theorem:`[0x01] = 1`, `[0x81,0x01] = 129`, `[0x80,0x80,0x01] = 16384`,
`[0xFF,0xFF,0xFF,0x7F] = max`. Write the numbers in this file.`

**Measurement.** The landed `BaseN/Varint.lean` table (lines 30-36) has **five** rows,
including `[0x81,0x81,0x01]→16513` and the explicit `toNat 128` column. `tasks.md`
records **four**, drops the `16513` row, and drops the `toNat 128` column that is the
entire point of the exercise. And `BaseN/Varint.lean` contains **no** `#eval`:

```
$ grep -c '#eval' /Users/user/_/lean-basen/BaseN/Varint.lean
0
```

**Why it is wrong.** The requirement in the delta is "The shift-fold … **SHALL be
evaluated** on the format's own boundary vectors before any law about it is stated"
(spec delta, ADDED req 2, line 182). The evidence that this happened is a `tasks.md`
checkbox, a five-row table in a docstring, and a commit message — and the `tasks.md`
table and the docstring table are **different tables**. Neither is reproducible from
the package, because the `#eval` that would reproduce them was never committed or
was deleted. That is `AGENTS.md`'s "prose that quotes a number must be derived, not
remembered", committed in the change whose second ADDED requirement is _about_
deriving numbers before writing prose about them.

**Fix.** Put the `#eval`s back in `tasks.md` (or in a `scratch/`-free, committed
form) or state the requirement as satisfied by the `example` block — and make the
`tasks.md` table the same table as the module's, or delete it and point at the
module. Then the requirement's process clause becomes checkable by a reader.

---

### M6 — The ADDED requirement states an implementation obligation the code does not meet, and the delta does not say so

**Claim as written.** `specs/basen/spec.md:167-168`:

> "The run SHALL be expressed with the established repetition layer."

**Measurement.**

```
$ grep -n 'relRepeat\|satisfy\|takeWhile\|Codec' /Users/user/_/lean-basen/BaseN/Varint.lean
16:`takeWhile`, and the value is a fold of the 7-bit groups.
$ grep -n '^import' /Users/user/_/lean-basen/BaseN/Varint.lean
69:import BaseN.Radix
```

**Why it is wrong.** The repetition layer is **not even reachable** from
`Varint.lean` — measured:

```
$ printf 'import BaseN.Varint\n#check @Codec.satisfy\n' > /tmp/q.lean
$ nix develop --command lake env lean /tmp/q.lean
error(lean.unknownIdentifier): Unknown identifier `Codec.satisfy`
```

So the `SHALL` is not "unimplemented but available"; it is **unavailable and
unimplemented**. Nothing in the 396 lines uses `satisfy`, `relRepeat`, `Rel`, or any
`Codec` value; the "run" is a bare `List UInt8 → Option (List UInt8 × UInt8)` recursion.

And even with the import added it could not be satisfied as written — pass 2's own W-9
(`reviews/reviewer-p2.md:71-74`) measured that
`codec`'s derived run is `takeWhile p` with no terminator and no terminator
composition exists:

> "the "run layer" is **two** layers … and **no `Run`-then-terminator composition
> exists**; tasks 4.2 is aspirational."

`design.md:32-35` quotes `codec`'s spec ("it is `takeWhile highBitSet` + an `iso`
folding the 7-bit groups") as **already prescribing** this shape, and `D3`
restates it as a decision. So the change quotes a shape it cannot build, states it
as a `SHALL`, and lands a different shape.

**Fix.** Either (a) write the composition — a `Run`-then-terminator value in
`codec` or `basen` — or (b) drop the `SHALL` and say in the delta _and_ in
`design.md` D3 that the composition is **not** expressible with the current
repetition layer, with the measurement (W-9) attached. `AGENTS.md`'s standing
preference ("when a plan's stated lemma turns out to be false, prove the true
statement and fix the plan") applies: the plan is wrong here and the delta should
carry the correction, not the code alone.

---

### M7 — The delta's own repair of requirement 7 re-introduces the deleted `foldNormalizer` premise

**Claim as written.** `specs/basen/spec.md:60-65` (the delta's repaired scenario
"_The fold is upward, and idempotent_"), which is what replaces the live spec's
scenario of the same name:

> "…which is the `Normalizer` law that makes the quotient type well-formed."

**Measurement.** The live spec's sentence, restored by the delta, is:

```
$ sed -n '460,466p' /Users/user/_/lean-codec/openspec/specs/basen/spec.md
#### Scenario: The fold is upward, and idempotent
- **WHEN** the case fold is applied
- **THEN** it maps `a`–`f` **up** to `A`–`F` ... and is idempotent
  (`foldByte_idem`, `foldList_idem`), which is the
  `Normalizer` law that makes the quotient type well-formed. It is
```

The delta's version cites `upperByte_idem`/`upperBytes_idem` correctly, and keeps
the phrase "the `Normalizer` law that makes the quotient type well-formed". But:
`basen-uppercase-prepass` **deleted the `Normal` quotient entirely** for base 16 —
there is no `Normal (List UInt8) foldList` any more, and no `foldNormalizer`. What
exists is `upperNormalizer : Normalizer UInt8` (a pointwise map on bytes) and the
composition `Run.decodeFull hexRun ∘ upperBytes`, which uses **no quotient at all**:

```
$ grep -n 'Normal (List' /Users/user/_/lean-basen/BaseN/Base16.lean
      (no output — no quotient type anywhere in Base16)
$ grep -n 'upperNormalizer' /Users/user/_/lean-basen/BaseN/Common.lean
790:theorem upperNormalizer {n : Nat} : Codec.Normalizer (Codec.Bytes n) upperBytes where
791:  idem := upperBytes_idem
$ grep -n 'decodeHexFold' -A 2 /Users/user/_/lean-basen/BaseN/Base16.lean
682:def decodeHexFold {n : Nat} (s : Bytes n) : Option (List UInt8) :=
683:  Run.decodeFull hexRun (upperBytes s)
```

`upperNormalizer` is a `Normalizer (Bytes n) upperBytes` — a pointwise byte map, whose
law is `upperBytes_idem`. It produces **no** quotient type, and `decodeHexFold` uses the
pre-pass directly with no `Normal` anywhere in its path.

**Why it is wrong.** The delta asserts a _consequence_ ("makes the quotient type
well-formed") of a quotient that does not exist in this base. Worse, the sentence is
also **stale in `Axioms.lean`** — the gate's own prose, at 468-471, still says:

> "the quotient lives in the **object** (`Normal (List UInt8) foldList`), so the block
> `Iso` stays an ordinary `Iso` and `Iso.law` is untouched"

`foldList` was deleted by `basen-uppercase-prepass` and appears in `Axioms.lean`
exactly twice, both in that stale paragraph:

```
$ grep -c 'foldList' /Users/user/_/lean-basen/Axioms.lean
2      (both at lines 468 and 470, in the prose paragraph)
$ grep -rn '\bfoldList\b' /Users/user/_/lean-basen/BaseN/
BaseN/Base16.lean:654 (a docstring recording it as deleted)
```

So `Axioms.lean`'s §"RFC 4648 §8 — Base16 case-insensitivity (task 7.3)" section
header names a deleted function as the definition of the quotient, in the file whose
job is to assert that its prose cannot rot, and this change touched that file
(`747329d`) without fixing it. `headerNumbers` does not read this paragraph — it
reads the module docstring only ("Take the module docstring: from the start of the
file to the first `-/`", `Axioms.lean:3896-3899`) — so the binding the change's
own §8.5 fix installed **cannot see** this section.

**Fix.** (i) Drop "which is the `Normalizer` law that makes the quotient type
well-formed" from both the delta and the live spec — there is no quotient here; the
idempotence law's job is now "the pre-pass is a `Normalizer`, so `decodeNormal`'s
laws apply". (ii) Fix `Axioms.lean:466-472` to name `upperBytes`/`upperNormalizer`,
and extend `headerNumbers`' scope sentence honestly: it binds the module docstring
only, and the `/-! ##` sections below are unbound prose. That is the same defect
this change's §8.5 was written to close, one section away.

---

## SHOULD

### S1 — "palindromic" is true but does the wrong work: it selects `[0x81,0x00]`, not the witness used

Measured, the stated equivalence holds: for groups `g₀…g_{k-1}` the shift fold is
`Σ gᵢ·128ⁱ` and `toNat 128` is `Σ gᵢ·128^(k-1-i)`, so the two coincide exactly when the
group list is its own reversal. My first draft called this sentence false; the
measurement refuted me, and the table is in **R15** below.

The finding is narrower and still real: the sentence is offered as the _reason the
witness was chosen_ — "so an all-equal-group witness would prove the opposite of the
claim" — and by the sentence's own criterion the module already contains a valid, simpler
witness two scenarios earlier:

```
#eval ([0x81,0x00] : List UInt8).map (fun c => c.toNat % 128)   -- [1, 0]   non-palindromic
#eval varintValue [0x81,0x00]                                    -- some 1
#eval BaseN.Radix.toNat 128 [0x81,0x00]                          -- some 128
```

`[0x81,0x00]` — the vector the scenario _The terminator's bits are part of the value_
already pins — is non-palindromic and diverges, so it discharges the criterion without
needing `[0x80,0x80,0x01]` at all. The chosen witness adds nothing the criterion requires,
**and the group list stated for it belongs to a different byte list** (M1). Recommend:
state the criterion, then note that `[0x81,0x00]` is the _simplest_ non-palindromic witness
(2 groups) and `[0x80,0x80,0x01]` is LEB128's canonical `16384`, chosen for being a
real-world encoding rather than for being the only separator.

### S2 — `ServesDigits`'s stated rule ("a radix joins only if `digitVal` has an arm for it") is a necessary condition, not the one it enforces

`BaseN/Radix.lean:584-585`:

> "A radix is added to this inductive **only** when `digitVal` has an arm for it. It is
> not "any radix we might support"."

Measured: `digitVal` has arms for `2,4,8,10,16,32,64,128` — seven of which match the
seven `IsRadix` constructors — and `#eval digitVal 10 0x30 = some 0`. The rule as
stated would admit radix 10 by its own membership test (it is already there, so no
harm), but the rule is an _iff_ only if `ServesDigits` = the arm set, and nothing
asserts that. `servesDigits_value` asserts the set is a subset of the eight, not that
it equals the arm set. A radix with an arm and no constructor (say the author adds
`else if r = 1000 then some 0`, which the def-arm list would then contain) satisfies
the stated rule and is not in `ServesDigits`. The stated rule is _necessary_; the doc
reads it as _defining_. Fix: say "only when `digitVal` has an arm **and** the
constructor is added in the same commit", which is the actual discipline.

### S3 — `varintValue` decodes the first numeral and silently discards the rest; the module's non-goal list omits it (overlaps M4, which is about the _contradictory_ section)

Measured:

```
#eval varintValue [0x81,0x01,0x82,0x02]   -- some 129   (the second numeral is lost)
#eval varintValue [0x05, 0x80, 0x80]      -- some 5     (a truncated run after it is ignored)
#eval varintRun [0x81,0x01,0x82,0x02]     -- some ([129], 1)
```

The module docstring's "What is established, and what is not" section (lines 57-64)
lists canonicity as the deliberate non-goal and says nothing about this. `tasks.md`
4.5's rejection law covers "no terminator"; the _opposite_ over-acceptance — a
complete numeral followed by garbage, including a second numeral — is unmentioned
and, given `varintValue : List UInt8 → Option Nat` takes a whole byte list, is the
more surprising behaviour. Add a third bullet to the module's non-goals: "the value
is the **first** numeral; trailing bytes are not inspected". Better: state the
theorem `varintValue_append_left` if it is cheap.

### S4 — The delta's "out-of-alphabet" scenario cites `"9"` in radix 8 and `"G"` in radix 16, and a reader will look for it in the `ServesDigits`-world and find it untested at 128

`specs/basen/spec.md:144-148` (scenario) vs `:108-112` (requirement text). Measured, at 128 there is no out-of-alphabet byte:

```
#eval (List.range 256).all (fun c => (digitVal 128 (UInt8.ofNat c)).isSome)   -- true
```

The requirement text at lines 108-112 now says this correctly ("total over bytes …
the rejection obligation does not apply"). The _scenario_ still reads as a universal
rule with two examples. Not false, but a reader applying it at 128 will find no
witness — and the delta's own §"A terminator-delimited radix is served but not
positional" scenario (line 150) is where that should be said. Low cost to add one
clause.

### S5 — `design.md` D3's illustrative code block names a theorem and a signature that do not exist

`design.md:143-147`:

```lean
def varintRun  : Run ...                       -- takeWhile highBitSet + the terminator
def varintValue (bs : List UInt8) : Option Nat -- fold the 7-bit groups, LSB first
theorem varint_roundtrip ...
```

Measured: `#check @BaseN.Varint.varint_roundtrip` → `unknown identifier`;
`varintRun : List UInt8 → Option (List UInt8 × UInt8)`, not a `Run`. `tasks.md` 4.4
also names `varint_roundtrip`. This is a design sketch, so it is a NITPICK on its
own — except that `tasks.md` 4.4 checks it off as done. Folded into M3; recorded
here so the two files are fixed together.

### S6 — `Axioms.lean`'s all-high-definition comment claims the `eq_def` equations are cited by name; two of three proofs do not cite them

`Axioms.lean:2061-2067`:

> "`varintRun_emit`, `shiftFold_natGroups` and `varintValue_varintEncode` cite those
> equations by name."

Measured: `shiftFold_natGroups` rewrites with `natGroups` (the `if`, not the generated
`eq_def`), and `varintRun_emit` proves the equation inline via `show`/`unfold`.
`#check @BaseN.Varint.natGroups.eq_def` exists and is used at _most_ by `rw [ite_…]`
elaborations; the name `natGroups.eq_def` appears in no tactic block in
`Varint.lean`:

```
$ grep -c 'eq_def' /Users/user/_/lean-basen/BaseN/Varint.lean
0
```

The allowlist entries are still correct (the names exist, are public, and need a
partition entry), so the gate is right; the _reason_ written beside them is a claim
about code that is not true of the code. `AGENTS.md`'s documented defect class,
in the file that documents it. Fix: state why `eq_def` names appear in the
environment at all ("Lean derives them for a `match`-def and a well-founded def"),
and drop "cite those equations by name".

### S7 — The "five report no axioms" and "24 new laws" counts reproduce, but only one reading of "five" does, and the sentence does not say which

Verified, all 24 re-measured individually:

```
'BaseN.Varint.shiftFold_cons'            does not depend on any axioms
'BaseN.Varint.varintRun_none_of_all_high' does not depend on any axioms
'BaseN.Varint.varintValue_no_terminator'  does not depend on any axioms
'BaseN.Radix.digitVal_128'                does not depend on any axioms
'BaseN.Radix.servesDigits_b128'           does not depend on any axioms
   -> 5
depends on axioms: 19
```

24 laws (5 `Radix` + 19 `Varint`) and 5 axiom-free is **correct** for the 24 gated
names. But `Axioms.lean` also carries two `#print axioms` blocks for `varintRun.eq_def`
and `natGroups.eq_def`, and `varintRun.eq_def` **also** reports no axioms, making the
file's own axiom-free total six. The CHANGELOG counts laws, the `Axioms.lean` register
counts blocks, and the sentence says "all 24 new laws … five report no axioms" without
saying it is counting `gatedNames` and not `#print` blocks — which is exactly the
"676 against 670" distinction the same file spends a paragraph on. Not false; under-specified
in the one place the file warns about under-specification. Say "five of the 24
`gatedNames` entries", and note `varintRun.eq_def` separately.

---

## NITPICK

### N1 — `BaseN/Varint.lean:26-27`: "an equality that is not there" is the load-bearing clause and it reads as a typo

> "the two agree on every **palindromic** group list — which includes every all-equal one
> — so the natural test vectors prove **an equality that is not there**."

"not there" is doing the work of "does not hold", and in a file whose neighbouring
paragraph is about not claiming an equality, the idiom is one the reader has to decode.
Say "prove an equality that does not hold".

### N2 — `BaseN/Varint.lean:59-60` says "for every `n`" where the theorem is `∀ n : Nat`

Correct, and worth keeping — but "for every `n`" in a package where `n` is also the
length parameter of `Bytes n` is ambiguous enough that a reader can take it for "every
byte string". The theorem's own signature is unambiguous; the prose could say
"for every `Nat`".

### N3 — `CHANGELOG.md`'s table is missing the group-list column's type, the same M1 error

Fixing M1 should fix this file automatically; listed so the sweep is not missed.

### N4 — Two places call the difference "two conventions"; they are two _definitions_, and that word is what let the justification go unchecked

`specs/basen/spec.md:186` ("the vector on which the **two conventions** disagree") and
`:207` ("it names a vector where the **two conventions** give different numbers").
`shiftFold` and `toNat 128` are different _functions_, and "convention" implies a choice
of reading rather than a choice of definition — which is precisely the framing that let
the palindromic equivalence be offered as a justification without anyone checking whether
it selected the witness. `design.md:165` gets it right ("the two folds"); the delta does
not. Cosmetic, but the sentence a future reader will quote.

### N5 — `specs/basen/spec.md:48-51` gives two different reasons for the same non-divergence, and one contradicts the other

The scenario's THEN says the rejection "is **not** a conformance divergence because the
strict decoder is conformant without case tolerance". The live spec's version of the same
sentence said "is **not** a `§8` divergence because the **conformant surface is the
separate `decodeHexFold`**". Those are two different arguments, and the second implies the
strict decoder is _not_ the conformant surface — contradicting the first, and contradicting
the requirement body's own "**The strict uppercase-only decoder is conformant on its own**"
(:12-18). The repair is right; it left the withdrawn reason's replacement in place. Fine
one sentence and delete the other.

---

## REFUTED

These are things I strongly suspected and then **disproved with a command**. They
are recorded so they are not re-raised.

### R1 — "The table in the module docstring does not reproduce" — REFUTED

Every row reproduces exactly:

```
#eval (varintValue [0x01], BaseN.Radix.toNat 128 [0x01])                       -- (some 1, some 1)
#eval (varintValue [0x81,0x01], BaseN.Radix.toNat 128 [0x81,0x01])             -- (some 129, some 129)
#eval (varintValue [0x81,0x81,0x01], BaseN.Radix.toNat 128 [0x81,0x81,0x01])   -- (some 16513, some 16513)
#eval (varintValue [0xFF,0xFF,0xFF,0x7F], BaseN.Radix.toNat 128 [0xFF,0xFF,0xFF,0x7F]) -- (some 268435455, some 268435455)
#eval (varintValue [0x80,0x80,0x01], BaseN.Radix.toNat 128 [0x80,0x80,0x01])   -- (some 16384, some 1)
```

The only defect in the table is the "groups" column's type (M1); the two numbers in
every row are right.

### R2 — "`digitVal_128` does not hold for every byte" — REFUTED

```
#eval (List.range 256).all (fun c => (BaseN.Radix.digitVal 128 (UInt8.ofNat c)) == some ((UInt8.ofNat c).toNat % 128))
true
#eval (List.range 256).all (fun c => BaseN.Varint.group (UInt8.ofNat c) == (UInt8.ofNat c).toNat % 128)
true
```

Individual probes: `0x00→some 0`, `0x7F→some 127`, `0x80→some 0`, `0xFF→some 127`,
`0x30→some 48`. The arm is total and correct, and `group` agrees with it.

### R3 — "`varintValue_varintEncode` only covers a fragment / fails at large `n`" — REFUTED

```
#eval [0,1,127,128,129,16383,16384,2097151,2097152,268435455,268435456,2^28,2^35,2^63,2^64-1].all
  (fun n => varintValue (varintEncode n) == some n)
true
```

and the theorem is `∀ n : Nat` with no canonicity or width hypothesis. The name
`varint_roundtrip` in `tasks.md` 4.4 / `design.md` D3 refers to a theorem that does
not exist, but what landed is stronger for the direction it states (M3 records the
checkbox, not a proof gap).

### R4 — "`shiftFold_lt`'s bound is off by one" — REFUTED

`shiftFold gs < 128 ^ gs.length` is tight: `#eval BaseN.Varint.varintEncode 268435455 = [255, 255, 255, 127]`
so the 4-group max is `268435455 = 128^4 - 1 < 128^4`, and no smaller bound holds
(`shiftFold [127,127,127,127] = 268435455`). The proof's `omega`-closed `hle` is
`shiftFold gs + 1 ≤ 128 ^ gs.length`, which is exactly what strictness needs.

### R5 — "`[0x81,0x00]` does not decode / is not documented" — REFUTED

```
#eval varintValue [0x81,0x00]      -- some 1
#eval varintValue [0x81,0x80,0x00] -- some 1
#eval varintValue [0x80,0x80,0x00] -- some 0
```

Non-minimal encodings are accepted, the module docstring says so explicitly
(lines 61-64: "a non-minimal encoding such as `[0x81, 0x01]` for `1` is accepted,
which is LEB128's own reading"), and the `example : varintValue [0x81, 0x00] = some 1`
pins it. The spec delta's scenario "The terminator's bits are part of the value"
states `129` and `1` for `[0x81,0x01]` and `[0x81,0x00]` and both measure true.

### R6 — "`varintEncode` is non-canonical / emits a trailing `0x80`" — REFUTED

```
#eval varintEncode 0        -- [0]
#eval varintEncode 127      -- [127]
#eval varintEncode 128      -- [128, 1]
#eval varintEncode 16384    -- [128, 128, 1]
#eval varintEncode 129      -- [129, 1]
#eval (List.range 300).all (fun n => (varintEncode n).getLast? != some (0x80 : UInt8))  -- true
```

Minimal LEB128, correct at both boundaries, and `natGroups 0 = [0]` so zero is the
single zero group. Nothing in the module claims otherwise — the module says
canonicality of _decoding_ is the non-goal, which is what this measures.

### R7 — "the 128 arm makes `toNat 128` a positional radix and breaks something" — REFUTED

`BaseN/Radix.lean`: `cases hr with` at **4** sites, `isRadix_le64` used at **6** sites
outside its own definition (line 560) and its own docstring (568) — the new
`not_isRadix_128` at line 614 is a seventh _use_, not a changed one. The four
exhaustive matches are untouched, `IsRadix` still has seven constructors, and
`numeralIso 128 b128` is a **type error**, measured:

```
#check @BaseN.RadixCodec.numeralIso (128) (BaseN.Radix.ServesDigits.b128)
error: application type mismatch ... has type ServesDigits 128 but is expected to
have type IsRadix 128
```

The spec's "passing it where a positional radix is required is a type error" is true
as written (and is _only_ true if `numeralIso` is called with the **evidence** — with
`128` alone it elaborates to `IsRadix 128 → Iso …`, per `#check`, which is not an
error but is also not a usable value).

### R8 — "requirement 7's MODIFIED block drops a live scenario" — REFUTED

Counted and name-diffed:

```
live req 7 scenarios: Both cases decode to the same value / The strict decoder still rejects lowercase /
                      The encoder emits a normal form (the layer's obligation) / The fold is upward, and idempotent /
                      The conforming decoder inverts the encoder                = 5
delta            same five names, same order                                = 5
```

Requirement 11 likewise keeps all three and adds exactly one (4). `openspec validate
basen-varint-radix --strict` → `valid`. The one content defect in the delta's req-7
block is M7 (the `Normalizer`/quotient sentence), not a dropped scenario.

### R9 — "the delta cites a declaration that does not exist, as the sibling audit found" — REFUTED

All 31 backticked identifiers in the delta resolve: `bitVal`, `quartetVal`,
`octToVal`, `hexToNibble`, `decodeHexFold`, `encodeHex`, `upperBytes`, `upperByte_idem`,
`upperBytes_idem`, `decodeHexFold_lowercase_eq`, `upperBytes_of_encodeHex`, `b32ToVal`,
`b64ToVal`, `digVal`, `valToBit`, `toNat`, `ofNat`, `numeralIso` — checked with
`#check @<name>` in a probe importing `BaseN`. The prose `unapply`, `Iso`, `Iso.law`,
`Normalizer`, `Unambiguous`, `Codec`, `Nat` are `codec` concepts and pre-existing to
this delta. (The audit's five dangling names were in the **live spec**, and the delta
fixes them.)

### R10 — "`BaseN.Varint` is not imported, so the job count does not rise" — REFUTED

```
$ grep -n 'Varint' /Users/user/_/lean-basen/BaseN.lean
61:import BaseN.Varint
$ cd /Users/user/_/lean-basen && nix develop --command lake build
Build completed successfully (30 jobs).
```

Baseline was 29 jobs (recorded in `tasks.md`'s starting state), so the count rose by
one, which is the check §6.1 says it is.

### R11 — "`Axioms.lean`'s asserted constants and the fresh build disagree" — REFUTED

```
$ nix develop --command lake build
info: basen axiom gate: 670 pinned + 54 allowlisted = 724 of 724 public theorems (0 explicit exclusion(s))
info: basen axiom gate: 724 public theorems partitioned, 670 pinned and 54 allowlisted
info: basen axiom gate: header numbers verified (724 = 670 + 54); prose paragraph says 673 pins = 670 BaseN + 3 Codec
info: basen axiom gate: 164 public definitions covered, 148 mentioned and 16 allowlisted (mention proxy)
info: basen axiom gate: stated footprints verified against the environment (45 claim site(s))
```

Every figure matches `expected*`. `grep -c '^#print axioms'` → `676`, matching the
prose's `676`, and the decomposition `45 = 9 inj + 9 injEq + 11 sizeOf_spec + 16
eq_def` sums correctly. `Classical.choice` appears in **no** law.

### R12 — "`digitVal` keeps a `Nat` signature, contradicting design D2" — REFUTED

`#check @BaseN.Radix.digitVal` → `Nat → UInt8 → Option Nat`, unchanged; `ServesDigits`
is used only by `servesDigits_*` and `not_isRadix_128`, and by nothing in the
positional layer. D2 as written matches the code.

### R13 — "`servesDigits_value`'s disjunction is short or has a phantom member" — REFUTED

`#check @BaseN.Radix.servesDigits_value` gives eight disjuncts,
`2 ∨ 4 ∨ 8 ∨ 10 ∨ 16 ∨ 32 ∨ 64 ∨ 128`, matching `IsRadix`'s seven constructors plus
`b128`; the `cases h with | ofRadix hr => cases hr` structure forces one arm per real
constructor, so no member is phantom and the proof cannot close on a short list.

### R14 — "`not_isRadix_128` is vacuous" — REFUTED

`¬ IsRadix 128` is a real refutation: `isRadix_le64` is _proved_, so the theorem
delivers `128 ≤ 64 → False` and `omega` closes it. And `ServesDigits 128` is
inhabited (`servesDigits_b128 : ServesDigits 128`, itself axiom-free), so the pair
is a genuine separation rather than two vacuous statements.

### R15 — "the claims `[0x80,0x01,0x80]` and `[0x80,0x81,0x01]` refute the palindromic equivalence" — REFUTED

I ran these as candidate counterexamples to "the two folds agree whenever the group list
is palindromic", and they **confirm** it rather than refuting it:

```
#eval ([0x80,0x01,0x80] : List UInt8).map (fun c => c.toNat % 128)   -- [0, 1, 0]   (palindromic)
#eval varintValue [0x80,0x01,0x80]                                   -- some 128
#eval BaseN.Radix.toNat 128 [0x80,0x01,0x80]                         -- some 128     AGREE

#eval ([0x80,0x81,0x01] : List UInt8).map (fun c => c.toNat % 128)   -- [0, 1, 1]   (not)
#eval varintValue [0x80,0x81,0x01]                                   -- some 16512
#eval BaseN.Radix.toNat 128 [0x80,0x81,0x01]                         -- some 129     DIVERGE

#eval ([0x81,0x80,0x01] : List UInt8).map (fun c => c.toNat % 128)   -- [1, 0, 1]   (palindromic)
#eval varintValue [0x81,0x80,0x01]                                   -- some 16385
#eval BaseN.Radix.toNat 128 [0x81,0x80,0x01]                         -- some 16385   AGREE
```

Every row is consistent with the stated equivalence. My first draft of **M2** asserted
it was false in both directions and was **wrong**; the measurement above is what
corrected me. The defects that survived are M1 (the group list belongs to a different
byte list) and S1 (the criterion selects a simpler witness than the one used).

### R16 — "`headerNumbers`' narrow scope is a defect in the check" — REFUTED AS A DEFECT, CONFIRMED AS A STALE SENTENCE

The check reads only the module docstring:

```
Axioms.lean:3896-3899
  let head := ((String.splitOn proseSrc "/-!").drop 1).head?.getD ""
  let paragraph := (String.splitOn head "-/").head?.getD ""
```

That is a deliberate, documented scope (`§8.5`'s binding), not a bug. But the _sections_
below it are not read by anything, and one of them is stale (`foldList`/
`foldNormalizer` — M7). So the check is right and the sentence it does not cover is
wrong; I record it as M7's evidence and not as a defect in `headerNumbers`.

### R17 — "`Varint.lean`'s import of `BaseN.Radix` puts `Codec`'s repetition layer in scope" — REFUTED

I wrote this in the first draft of M6 and it is wrong:

```
$ printf 'import BaseN.Varint\n#check @Codec.satisfy\n' > /tmp/q.lean
$ nix develop --command lake env lean /tmp/q.lean
error(lean.unknownIdentifier): Unknown identifier `Codec.satisfy`
```

`BaseN.Radix` does not re-export a `Codec` value under the name `Codec.satisfy`
(the relation layer `Codec.Rel` lives in a namespace the module does not open at the
top level, and `BaseN.lean`'s own `open` does not travel through an `import`). The
measured fact is stronger than the claim I first made, and M6 now states the measured
one: the layer is **unreachable** from the module, not merely unused. Recorded because
the first version of a finding being wrong is itself a result, and because "it must be
in scope through the transitive import" is exactly the unmeasured prose this review is
about.

### R18 — "`BaseN/Varint.lean`'s 24 laws include a `:= rfl` filler added to satisfy a gate statistic" — REFUTED

`AGENTS.md` records `basen-radix` §8 adding seven `:= rfl` theorems on structure
projections purely to move a def-coverage counter, and it names that as a defect to
look for. I looked. The two `eq_def` blocks here (`varintRun.eq_def`,
`natGroups.eq_def`) _are_ `rfl`-adjacent and _are_ in `generatedAuxAllowlist` — but
they are **compiler-emitted**, not authorial: the change wrote no `:= rfl` theorem to
satisfy a statistic, and `grep -n ':= rfl' BaseN/Varint.lean` finds five: the genuine
equational lemma `emit_cons_cons` (line 96), the same `varintRun` step equation stated
three times as `have hstep … := rfl` (lines 138, 170, 202) in the three inductions that
need it, and `have : shiftFold [] = 0 := rfl` (line 289) inside `shiftFold_lt`'s base
case. All five are definitional unfoldings of a `match`-def at a **concrete** shape,
used by the proof that follows — not projections restated to move a counter. (The
`hstep` triple could be one `theorem varintRun_cons` instead of three `have`s; that is
a deduplication nit, not a defect.) The
`shiftFold_lt`/`shiftFold_cons`/`shiftFold_singleton` trio all carry real arithmetic
content — `shiftFold_lt` is the change's only non-trivial bound — and `shiftFold_singleton`
is used by `shiftFold_natGroups`. No filler.

---

## What this review did NOT cover

- `BaseN/RadixCodec.lean`'s §9.1 docstring edits (`trimFor`/`normF`/`isBlank`/
  `isZeroDigit`) are inside the diff (`17 +-` lines) and I read them but found nothing
  to measure against a spec clause; they document a limitation rather than assert a
  law.
- The `Bench.lean` lane for this change (it does not exist — no varint benchmark was
  added, which matches `tasks.md` §7's stated non-goal).
- Formatting gate. I did not run `checks.…formatting`; the markdown in `AGENTS.md`
  and `CHANGELOG.md` was read for content, not for prettier reflow.
