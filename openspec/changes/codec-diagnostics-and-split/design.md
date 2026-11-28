# Design — `codec-diagnostics-and-split`

## Context

This is the batch's last change and the largest, and it covers the two axes the audit
report could not put in a smaller box: **the diagnostic surface** (a new _shape_ of API,
not a missing entry) and **file cohesion** (a move, not a correction).

The measured starting point:

| file                     | lines | note                  |
| ------------------------ | ----- | --------------------- |
| `Codec/Sound.lean`       | 1984  |                       |
| `Codec/Packed.lean`      | 1934  |                       |
| `Codec/Combinators.lean` | 1537  |                       |
| `BaseN/Base32.lean`      | 4080  | near-twin of `Base64` |
| `BaseN/Base64.lean`      | 3522  | near-twin of `Base32` |

## Goals / Non-Goals

**Goals:** a diagnostic face beside the proved face, proved to agree; a rejection reason as
a value; the five largest files cut at real seams with no declaration renamed.

**Non-Goals:** no `Option` function is removed or weakened. No new format. No optimisation
(`performance-honesty` precedes this one and the numbers there should be cited, not
re-derived).

## Decisions

### D1 — The diagnostic face is derived from `decodeArray`, and agreement is a theorem

`decodeWholeOne` takes the candidate list from `decodeArray` and commits when it finds a
whole-input match. The **failure position is a fold over the same candidate list**: the
furthest reach of any candidate is `max` over the prefix each consumed. So
`decodeWholeOneBytes?` is ~40 lines over what exists — no new recursion, no new argument
about the codec.

**Why a theorem and not a test:** a diagnostic that disagrees with the proved decoder is
strictly worse than no diagnostic, because it is trusted. The agreement is
`(decodeWholeOneBytes? d h s).toOption = decodeWholeOneBytes d h s` — both directions, and
it is the statement that makes the diagnostic _the same function with more information_.
`Except.error`-vs-`none` is exactly the split the reviewer named.

**Why beside and not replacing.** Every law in the library is stated over `Option` partial
functions. Changing them would restate hundreds of theorems for a feature a proof consumer
does not need. Two faces, one computation, one agreement theorem.

### D2 — `ParseError` carries a cursor and the offending byte, and nothing else

`{ cursor : Nat, byte : Option UInt8 }`. Not a string, not a list of frames: a library does
not know what its consumer's input _is_, and a message it invents is a message the consumer
must parse. The cursor and the byte are the two facts the library actually has.

**Naming**, following the convention D4 introduces: `?` on a name returning `Except` and no
`?` on the `Option` one — the reverse of Lean's usual `?` (which means `Option`) and
therefore **recorded as a deliberate departure**, with the reason: in this library `Option`
is the default face and the diagnostic is the marked one, so `?` marks the diagnostic.

### D3 — The rejection reason is an enum, and `.toOption` is the existing function

```
Inductive Reason | notInAlphabet | leadingZero | blank | tooLong | overflow
readNumeralDigits? : (b hi : Nat) → List UInt8 → Except Reason (List UInt8)
theorem readNumeralDigits?_toOption : (readNumeralDigits? b hi ds).toOption = readNumeralDigits b hi ds
```

Six causes, each one a constructor, each one a **rule that exists elsewhere in this repo as
a theorem** (`numeralText`'s canonicality, `toNat`'s alphabet check, the arity bound, the
value bound). So the enum is not invented vocabulary — it is the library's existing
rejections given names.

**This is where the `docs-truth-closure` lesson applies**: a reason enum is a _vocabulary_,
and a vocabulary is a filter. The task therefore requires that each constructor have a
probe that produces it, so a constructor that no input reaches is visibly dead.

### D4 — The decoder naming convention is applied once

`UX-6`: two decoders both begin `decode` and disagree on the same input, and one is a trap
documented only in a long README. The fix is a convention, applied across the family in one
commit:

| shape                      | suffix     | example                |
| -------------------------- | ---------- | ---------------------- |
| every parse, list result   | —          | `decode`               |
| one committed answer       | `Whole`    | `decodeWhole`          |
| whole input, one value     | `WholeOne` | `decodeWholeOne`       |
| head-committing (the trap) | `Head`     | `decodeFullArrayHead`  |
| diagnostic face            | `?`        | `decodeWholeOneBytes?` |

The trap is **renamed**, not just documented, because the reviewer's measurement is that the
easy path is the wrong one and the name is the only thing at the point of choice. An alias
keeps the old name working.

### D5 — The splits are moves, and the first task is to prove they are only moves

A module split that renames nothing should be invisible to the gate. **That is a claim to
test**: the gate walks names and `#guard_msgs` blocks reference declarations, so a pure move
must leave `447`/`143` and the footprint distribution unchanged. The first task of each
split is to record the gate output before and after and diff it.

Seams, chosen by what the code already separates:

- `Codec/Sound.lean` (1984) → `Sound.lean` (the soundness family) +
  `Sound/Uniqueness.lean` (the `Functional`/`Unambig`-gated uniqueness family, which the
  README already treats as a separate paragraph).
- `Codec/Packed.lean` (1934) → `Packed.lean` (the carrier and its refinements) +
  `Packed/Whole.lean` (the whole-input entry points, including this change's diagnostics).
- `Codec/Combinators.lean` (1537) → `Combinators.lean` (the values) +
  `Combinators/Laws.lean` (their `ConsumesByte`/`Rel` laws, which `choiceConsumesByte`
  extends).
- `BaseN/Base32.lean` (4080) and `Base64.lean` (3522) → a shared
  `BaseN/Padded/Block.lean` carrying the block/tail machinery the two genuinely share, with
  the two bases as thin specializations. **This is the one split that is not a pure move**,
  and it is done last: the other four prove the technique, and this one's before/after diff
  is the evidence for how much was duplication.

### D6 — `UX-17`'s three misplaced definitions move with the split

`upperBytes`, `isBlank` and the pre-pass helpers are concrete alphabet operations living in
`basen`; downstream `lean-text` will copy them. They move to `codec`'s ASCII surface as part
of the split, with re-export, so `basen`'s imports are unchanged.

**Refused, and recorded:** moving them to a _new_ `lean-text` package now. That package does
not exist, and a definition waiting for its home is worse than one in slightly the wrong
place.

## Risks / Trade-offs

- **The largest change in the batch.** Mitigated by ordering (last), by one split per
  commit, and by each split's before/after gate diff.
- **A split can introduce an import cycle.** `basen`'s `Base32`/`Base64` share a block
  module; if the shared module needs a base's lemma the cycle appears. Mitigated by
  extracting bottom-up and building after each extraction, not at the end.
- **`Except` on the diagnostic face is unproved until D1's theorem lands.** Both faces in the
  same commit, as always.
- **The `?` convention is unusual.** Mitigated by D2's recorded departure and by the alias.

## Migration Plan

§1 `codec` diagnostics (the smallest, and it proves the technique), §2 the reason enum,
§3 the naming convention, §4–§7 the five splits one commit each, §8 integration. Both repos
in one session per section.

## Open Questions

- **How much of `Base32`/`Base64` is genuinely shared.** Measured only at the point §7
  starts; the answer determines whether `Padded/Block.lean` is a module or an abstraction.
  The design does not assume it.
