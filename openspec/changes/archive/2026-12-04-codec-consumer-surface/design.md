# Design — `codec-consumer-surface`

## Context

The `api-consumer-fit` reviewer wrote four real codecs as compiling probes in
`lean-ip`'s chair. Its measurement, not its opinion: **~190 of ~250 lines are glue for
~6 missing definitions.** The report is at `openspec/reviews/api-consumer-fit.md` and
every claim in this design traces to a probe in it.

This change closes the six, and renames two predicates whose names mean the opposite of
what they test. It is the one changeset in this batch that **adds proofs**, so it is the
one that must respect the gate discipline completely.

## Goals / Non-Goals

**Goals:** make the correct decoder the reachable one; state the roundtrip where a
consumer runs it; make a numeral `Iso.law` close from library theorems; give a text
grammar the reader it needs; remove the two naming traps.

**Non-Goals:** no `Codec` constructor, no `Base` enum, no dispatcher on a radix index, no
change to any existing theorem's statement. No `Except`-based diagnostic decoder
(`UX-8`) — that is a separate change, because it is a new _shape_ of API rather than a
missing entry, and it deserves its own design.

## Decisions

### D1 — `choiceConsumesByte` is 12 lines, and it is the highest-value 12 lines here

The reviewer supplied a compiling proof, `[propext, Quot.sound]`-only, as a direct
recursion over `choice`'s own definition:

```lean
theorem choiceConsumesByte {α : Type} :
    ∀ (ps : List (Codec α)), (∀ p ∈ ps, ConsumesByte p) → ConsumesByte (choice ps)
  | [], _ => …   -- decode (choice []) s = [], so no member
  | p :: ps, h => …  -- decode (choice (p::ps)) s = decode p s ++ decode (choice ps) s
```

It is missing because `choice` was added as a convenience and nothing had yet needed to
decode one **whole**. This is the smallest change in the batch and it is the one that
decides whether a consumer reaches `decodeWholeOne` or `decodeFullArray`.

**The negative facts are part of the deliverable.** `ConsumesByte (optional p)` is
`false`, and so is `ConsumesByte (manyUpTo n p)` **for every `n`** — not merely at
`n = 0`. Stating them as `¬` theorems is what stops a consumer from spending a session
trying to prove a falsehood. **An absence that is documented is a fact; an absence that
is silent is a trap** — and the trap is the one that cost this reviewer four compile
cycles.

**Correction, measured 2026-11-29 (see `codec-manyupto-consumesbyte`).** An earlier
revision of this decision said `ConsumesByte (manyUpTo 0 p)` is false "and true for
`1 ≤ n`", and asked for a witness carrying that hypothesis. **There is no such bound.**
`manyUpTo n p` is `choice ((List.range (n + 1)).map (fun k => count k p))` and
`List.range (n + 1)` starts at `0` for every `n`, so the `count 0` member — which decodes
the empty list **in place** — is present at every bound:

```lean
theorem not_manyUpTo_consumesByte {α : Type} (p : Codec α) (n : Nat) :
    ¬ ConsumesByte (manyUpTo n p)     -- `[propext, Quot.sound]`-only
```

So the task is a `¬` theorem at all `n`, not an `iff`, and the consequence is worth
stating plainly: **`manyUpTo` is unreachable from `decodeWholeOne`/`decodeWhole` at every
`n`**, and a consumer wanting a whole-input bounded repetition uses `count n p` (which
draws `countSuccConsumesByte`, for `1 ≤ n`) or a run value. This is the repository's own
defect class — a true theorem beside a false sentence — and it sat in this design, the
spec delta and task 1.2 simultaneously, which is why the fix is its own change.

### D2 — The roundtrip law goes at the pair a consumer runs, not at the interpreter's pair

`Codec.roundtrip` holds over `decode`/`encode`. A consumer runs `encodeWhole` and then
one of the whole-input decoders. The composition to the consumer's law exists — and
**no theorem states it**. `Bench.lean:869` checks it at run time, which is evidence and
not a proof, and lives outside `Codec/`, so it is not in the axiom gate.

The reviewer hit a real bug (a `choice` whose `Iso` rendered one of two arities) and
the **only** thing that caught it was an `#eval` returning `none`. That is the defect:
the law existed in principle, in three pieces, and nothing named it where it is used.

`decodeWholeOne_encodeWhole` and its `Bytes` twin. Fifteen lines, and it converts a
class of silent downstream bugs into a proof obligation.

**Correction, measured 2026-12-01 — the law above is the wrong shape, and the right one
is stronger.** D2 as first written asked for

```lean
theorem decodeWholeOne_encodeWhole … (he : encodeWhole d x = some a) :
    decodeWholeOne d h a = some x          -- NOT provable as stated
```

I attempted the proof the plan asked for and it did not close. The reason is not a
missing tactic. `decodeWholeOne_eq` reduces the goal to
`decodeFull d h a.size (arrayToBytes a) = some [x]`, and getting from "`[x]` is _a_
full-consumption result" to "`decodeFull` returns exactly `[x]`" **is**
`decodeFull_spec`'s second direction — which hypothesis-checks full-consumption
uniqueness (`huniq`). `Codec/Decode.lean`'s section on that pair says so in one line:
that biconditional "pins the returned list to `xs` **given full-consumption
uniqueness**". So the task's claim — "the composition of the three existing theorems,
not a new argument" — was false, and the hypothesis it needs is the one `README.md`
`[W3]` already records as "a hypothesis for every codec but `Codec.byte`".

**Reading `PAPER.md` says which way to fix it, and it is not "add the hypothesis".**

The paper has exactly **one** parse semantics (`PAPER.md:477`):

```haskell
parse (Parser p) s = [x | (x, "") ← p s]        -- the LIST of all results
```

"The parse function returns a list of α's because our parser implementation supports
nondeterminism through the list monad, and therefore **can return several possible
results**." The library's `decodeFullArrayRoot` is that search with a first-success
witness — its own docstring says **"It searches, it does not commit"** — so `huniq` is
not a property of the paper's semantics. It is the toll for reading a list as a list of
length ≤ 1. The plan paid that toll _and wrote the invoice into the specification_.

So the law is restated in the paper's shape, and it is **hypothesis-free**:

```lean
theorem Rel_of_encodeWhole {α : Type} (d : Codec α) (x : α) (a : Array UInt8)
    (he : encodeWhole d x = some a) :
    Rel d x (arrayToBytes a)          -- `[propext, Quot.sound]`-only, no hypothesis
```

That is `encode_rel` read through `encodeWhole_eq`: the encoded value is among the
results the specification decodes the encoded bytes to. It is stronger than the
singleton form in the sense that matters — it is _unconditionally true of every
codec_, where the singleton form is true only of the codecs that happen to be unique —
and it is exactly the scenario the spec needs, because a codec whose `Iso` renders one
of two arities **fails it**: its encoded value is not in the result list at all.

The committed view is then stated as the **narrowed** form it is, with its cost named
at the declaration, and the singleton case gets one reusable rung:

```lean
theorem relRepeat_singleton {α : Type} (R : α → {m : Nat} → Bytes m → Prop)
    (x : α) {n : Nat} (s : Bytes n) : relRepeat R [x] n s ↔ R x s
```

`[propext, Quot.sound]`-only, proved. It is what closes the length-1 list against the
whole string without `huniq`, and it is the missing rung for §2.2/§2.3.

**Correction, measured 2026-12-02 — `Unambiguous d` is NOT the hypothesis the singleton
law takes, and this paragraph had the direction of strength backwards.** It said the
consumer law "needs only `Unambiguous d` — strictly weaker than `huniq`". Two
measurements refute that:

1. **`huniq ⟹ Unambiguous d`** (`scratch/s23-huniq.lean`, proved: `Rel d x s` gives
   `([x], Suffix.empty n) ∈ decodeRepeat`, so `huniq` pins `[x] = [y]`), so
   `Unambiguous` is the _weaker_ hypothesis and a law taking only it is the _stronger_
   claim.
2. **That stronger claim is false.** A codec may relate exactly one **value** to a
   string and still admit two full-consumption **lists** to it — the one-step reading and
   the two-step reading of the same bytes. `scratch/s23-ce.lean` builds one
   (`Unambiguous` by construction, `ConsumesByte` by `altConsumesByte`):
   `encodeWhole` emits `#[65,66]` and `decodeWholeOne` answers `none`.

So the landed law takes `huniq`, which is the premise `decodeFull_spec` hypothesis-checks
and the one the spec delta's scenario already named ("the uniqueness hypothesis that
buys it"). This is the third time in §2 that the plan's hypothesis was the wrong one
found by _attempting_ it, and the same lesson: **when a plan hands you a hypothesis,
check the direction of strength before the tactics.**

**This is not a weakening of the paper's law; it is a correction of a plan that had
written a different, weaker law and called it the paper's.** Same defect class as
`codec-manyupto-consumesbyte`'s `UX-5b`, found the same way: by attempting the proof
the plan asked for.

### D3 — `readNumeralDigits` is the reader; `numeralText` is a filtered special case

**Measured, not judged:** `numeralText 16 "0007" = none` while `"0007"` is a legal IPv6
group and RFC 3986's `hexdig` has no leading-zero rule. The strict reader built _for_
text parsers rejects the text parser's second-commonest numeral.

The decomposition that fixes it without deleting anything:

- `readNumeralDigits b hi ds` — 1..`hi` digits, alphabet-only, **no** canonicality.
- `readNumeralNat b hi n ds` — the same with an inclusive value bound (`dec-octet`).
- `numeralText b ds` — `readNumeralDigits b _ ds` filtered by `isReduced`.

`numeralText` is kept (a consumer may want it) but its docstring states that its rule is
**`dec-octet`'s, not `hexdig`'s**, and names the alternative. This is the honest form of
the "two predicates, because one name cannot mean two things" decision the library
already made one layer down.

### D4 — `isCanonical` → `isReduced`, with aliases, because the name is a trap that has fired

`isCanonical 10 "007"` is **`false`**. A canonical form is a _fixed point_ of `trimFor`;
`"007"` reaches it rather than being it. The name reads as "is this an acceptable
numeral" and means the opposite, and this project's own `basen-consumer-surface` session
**stopped twice** to re-litigate it.

Renames are cheap and aliases make them free:

| old            | new                 |
| -------------- | ------------------- |
| `isCanonical`  | `isReduced`         |
| `isDigitsOnly` | `isNumeralSpelling` |
| `numeralText`  | `readNumeral`       |

Each old name stays as a `def` alias (not a second theorem — a second theorem would
double the gate's load for no gain). **The alias is not a courtesy; it is what makes the
rename safe**, because `basen` is consumed by rev and a consumer that pins an old rev
must not break on a bump.

### D5 — `Iso.ofPartial` closes the leaf case `ofTotal` does not

`Iso.ofTotal` requires **two** round trips. A consumer leaf usually has a forward
function and an inverse that exists only on the image — one law, not two. The README's
own table advertises `ofTotal` as covering this, which the reviewer measured to be false
(`UX-10`). Rather than weaken the README's claim, supply the constructor that makes it
true: three lines and one law.

### D6 — The "start here" is a docstring, not a README chapter

`Codec.lean`'s module docstring lists seven modules and names **no entry point**. A
consumer must read 2247 lines of README to find `decodeWholeOneBytes`. The fix is to name
one entry point and one example in the module docstring, where `import Codec` puts it in
front of the reader, and to let the README expand.

### D7 — UX-9: normalise at the field, and refuse the input lift as the fix

**The reviewer proposed `mapInput` "with the roundtrip law". I measured it before
accepting or rejecting it, and the measurement changed what I thought was true.**

| probe (`scratch/ux9-*.lean`, all `decide`-closed) | result                                            |
| ------------------------------------------------- | ------------------------------------------------- |
| the roundtrip for `satisfy` under `mapInput`      | **holds** — my assumption that it broke was wrong |
| `encode (satisfy isA) 0x61` (strict)              | `none` — refuses the value                        |
| `encode (mapInput fold … (.satisfy isA)) 0x61`    | **`some`** — accepts it                           |
| what it yields for that input                     | the **raw byte** as a _value_                     |

So `mapInput` is provable, and it is nevertheless the wrong fix, for two measured reasons:

1. **It widens the accepted _value_ set.** The lifted codec produces `0x61` as a value,
   which the strict codec cannot encode and which no law relates to it. That is a
   different codec, not the same codec over a larger input alphabet.
2. **Over a `seq` it normalises every branch**, so a mixed grammar's case-sensitive leg
   is folded too — which is the defect UX-9 names.

**The correct fix is `Normal` at the field.** `[D4]`'s answer — the quotient lives in the
object — applied to a field's own type rather than the buffer. Three pieces:

- `upperByte`/`upperBytes` move to `codec` (the prerequisite `UX-17` half);
- `Iso.fieldNormal`, for a **fixed-width** `Bytes k` field where the normaliser preserves
  length by construction — the case `Normal.lean` already calls sound and never states;
- `Codec.mapInput` **beside** it, scoped in its docstring to a wholly case-insensitive
  language, with the two measured facts stated there.

**Why this is right and the alternative is not:** `Normal.lean`'s own "what this layer
does NOT do" is correct that the layer is length-agnostic and whole-carrier; what it
never says is that the quotient may be taken **per field**, which is the thing a mixed
grammar needs and the thing the reviewer spent a probe discovering.

**This reverses an archived decision, and that is what the archive asked for.**
`openspec/changes/archive/2026-11-15-basen-uppercase-prepass/design.md` D1 put
`upperByte`/`upperBytes` in `basen` with the explicit rider _"Revisit when a second one
appears"_ — the abstraction was not to be promoted before its second instance, because
promoting on one instance is the trap that produced seven `:= rfl` theorems in
`basen-radix` §8.4. `UX-9` **is** the second instance: the pre-pass's read side does not
compose with its write side, and the fix needs a byte map that lives at a **field of a
mixed grammar**, not at a buffer. So §6.1 is the revisit D1 scheduled, not a reversal of
its reasoning — and the archive's D1 and `tasks.md` §6.5 should both be annotated with
this pointer when §6 lands, so the two do not read as contradictory. `upperByte` is
inserted, not moved-in-spirit: `basen` re-exports it, so `basen`'s imports and its own
`upperNormalizer` instance are unchanged.

**What the next session will find, pre-flight (measured, not remembered).**

- The defs are at `../lean-basen/BaseN/Common.lean:801-805` (`upperByte`, `upperBytes`),
  with their laws at 809-845 (`upperByte_eq_self_of_not_lower`, `upperByte_toNat`,
  `upperByte_lower`, `upperByte_idem`, `upperBytes_idem`) and the `Normalizer` instance
  `upperNormalizer` at the file's end. The whole block sits under a `/-!` section headed
  "The case pre-pass" whose prose states the `basen`-keeps-it rationale — that prose has
  to move with the code.
- `basen`'s re-export is the thing that makes the move source-compatible: it already
  imports `Codec`, so a `def upperByte := Codec.upperByte`-shaped alias (or an
  `export`/`abbrev`) keeps every `BaseN.Common.upperByte` reference working. **Check
  whether `basen`'s gate counts the alias** — `basen` has a definition-coverage arm that
  refuses a public `def` no law mentions, exactly as it refused §5.2's three aliases
  until three `rfl` laws named them.
- `codec`'s `[S3]` ("no concrete format") is what D1 leaned on. Moving a _byte_ map is
  not a _format_: it knows nothing about base 16 or 32, only that `a`–`z` fold to
  `A`–`Z`. Say that in the new module's docstring rather than leaving the `[S3]` tension
  for a reviewer to raise.

## Risks / Trade-offs

- **Gate load.** This change adds ~15 declarations, each needing a `#guard_msgs` block
  and a `gatedNames` entry in the same commit. The constants move; that is expected and is
  the inverse of `docs-truth-closure`'s invariant. **Order matters: land
  `docs-truth-closure` first**, so the header arm is reading its prose before this change
  moves the numbers.
- **The aliases are permanent-looking.** They are not: the task records a removal
  condition (the first `basen` rev that no consumer pins).
- **`choiceConsumesByte`'s shape.** A `∀ p ∈ ps` hypothesis is the honest form and it
  recurses structurally; a `List.Forall` spelling is equivalent and the two should not
  both exist.
- **Risk of scope creep:** the reviewer listed 18 SHOULDs. Only the six MUSTs and the two
  renames are here; `UX-8` (`Except`-based diagnostics) is explicitly deferred to its own
  change with its own design.

## Migration Plan

One commit per section. §1–§3 are `codec`, §4–§5 are `basen`, §6 is integration. Both
repos commit in the same session. The spec delta is synced and archived after the gates
are green in both.

## Open Questions

None that block. One that should be answered **during** §4: whether `readNumeralDigits`
belongs in `RadixCodec.lean` or in a new `BaseN/Numeral/Reader.lean`. The file is already
2382 lines; the seam is real. Recorded rather than decided here, because the answer
depends on how large the law family turns out to be.
