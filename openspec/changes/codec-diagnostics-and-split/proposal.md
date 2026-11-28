# Proposal — `codec-diagnostics-and-split`

## Why

Two axes remain from the 2026-11-27 audit, and they are the two that decide whether this
library is pleasant to build on for the next two years rather than merely correct:

**1. Failure is a bare `Option`, so a parser cannot say why.** Measured: six distinct
causes collapse to `none` —

```
decodeFull digElem 3 "25x"  -- wrong alphabet
decodeFull digElem 3 "256"  -- overflow
decodeFull digElem 2 "25"   -- wrong arity
numeralText 10 "007"        -- not canonical
numeralText 10 " 7"         -- a blank
varintValue [0xFF]          -- truncated
```

For a _proof_ library this is defensible: the partiality is the domain. But `lean-ip`'s
entire product is "accept/reject, and say why", and a consumer that hits `none` after a
16-byte AAAA payload **cannot say which group failed** without re-walking the buffer by
hand — i.e. writing the parser twice. The reviewer's summary is exact: _the `Option`-only
surface is not unacceptable, it is incomplete._

**2. File size is a reviewability defect.** `Codec/Sound.lean` is 1984 lines,
`Packed.lean` 1934, `Combinators.lean` 1537; and in `basen`, `Base32.lean` is **4080**
and `Base64.lean` **3522**. A 4000-line file is a defect for review even when every line is
correct, because the reviewer of a 300-line diff inside it cannot see its surroundings.
Measured, `Base32` and `Base64` are also near-twins, so their size is duplication as well as
volume.

This change supplies the diagnostic surface (beside the `Option` one, which stays and stays
proved), and cuts the two largest files at their real seams.

## What Changes

- **A failure position.** `ParseError { cursor : Nat, byte : Option UInt8 }` and
  `decodeWholeOneBytes?` returning `Except ParseError α`, **proved equal** to
  `decodeWholeOneBytes` on the `Except.error`/`none` split. It is derivable from
  `decodeArray` — the candidate list is empty exactly when nothing matched, and the
  furthest reach is a fold over it — so it is ~40 lines in `Codec/Packed.lean`, built
  entirely on what exists.
- **A rejection-reason enum** for the numeral layer, not a `Prop`:
  `Reason | notInAlphabet | leadingZero | blank | tooLong | overflow`, with
  `readNumeralDigits? : … → Except Reason (Fin (n+1))` and a theorem that its `.toOption`
  is the existing function. Then a consumer can emit _"group 3 has a leading zero"_.
- **`decodeWholeOne_encodeWhole` moves to the `Except` surface as well**, so the diagnostic
  path is proved to agree with the proved one rather than tested against it.
- **Nothing that weakens the `Option` surface.** Both sets are gated.
- **`Codec/Sound.lean`, `Packed.lean`, `Combinators.lean` are cut at their seams**, and
  `BaseN/Base32.lean`/`Base64.lean` are factored to a shared block/tail module with the two
  bases as thin specializations. Module re-exports keep every existing import working.
- **The deferred API items land here**, because they share the design: `UX-6`'s decoder
  naming convention (introduced once, beside `UX-8`'s), and `UX-17`'s three misplaced
  definitions (`upperBytes`/`isBlank` move toward an ASCII module).

**Not changed:** no existing theorem's statement, no existing name is removed (aliases
throughout). The theorem counts move, as expected.

## Capabilities

### New Capabilities

None.

### Modified Capabilities

- `codec`: one requirement MODIFIED ("Nondeterministic (backtracking) decoding" — gains the
  diagnostic face and the naming convention, and the live scenarios are restated) and one
  ADDED (`A failure says where it failed`).
- `basen`: one requirement MODIFIED ("A numeral reader is parameterised by the grammar's
  arity…" — gains the reason enum) and one ADDED.
- `codec/docs-conformance`: one requirement ADDED (module cohesion: a file beyond the
  project's stated size SHALL be split or the exception recorded with its reason).

## Impact

- **Code:** `lean-codec` — `Codec/Packed.lean`, `Codec/Decode.lean`, `Codec/Sound.lean`,
  `Codec/Combinators.lean`, `Codec.lean`, `Axioms.lean`, `README.md`. `lean-basen` —
  `BaseN/RadixCodec.lean`, `BaseN/Base32.lean`, `BaseN/Base64.lean`, a new shared module,
  `BaseN.lean`, `Axioms.lean`.
- **The largest risk in the batch:** the file split is a **move**, and the gate's
  `nm.getPrefix`/namespace walk plus every `#guard_msgs` block references declaration
  **names**. A pure move changes no name, so the gate should be indifferent — but that is a
  claim to **test, not assume**, and the first task of each split is to record the before
  and after gate output to prove it.
- **Ordering:** **last** in the batch. It touches every large file, and a diff that size must
  not be stacked under another change's corrections.
