# Proposal

## Why

`basen` is mathematically complete and **interface-incomplete**. Seven bases, 741
theorems, zero `sorry` — and a downstream text parser cannot reach any of them
uniformly.

Measured 2026-11-24, before this change (`grep` over `../lean-basen/BaseN/`):

| base   | element        | productivity witness   | `Run` value  |
| ------ | -------------- | ---------------------- | ------------ |
| Base2  | `bitElem`      | `bitConsumesByte`      | **none**     |
| Base4  | `quartetElem`  | `quartetConsumesByte`  | **none**     |
| Base8  | `octElem`      | `octConsumesByte`      | **none**     |
| Base10 | `digElem`      | `digConsumesByte`      | **none**     |
| Base16 | `hexElem`      | `hexConsumesByte`      | **`hexRun`** |
| Base32 | `b32BlockElem` | `b32BlockConsumesByte` | **none**     |
| Base64 | `b64BlockElem` | `b64BlockConsumesByte` | **none**     |

`Run.decodeFull` is the one uniform whole-input decoder
(`BaseN/Common.lean:492`), and **exactly one `Run` value exists in the package**.
Six of seven bases force a caller to assemble `{ elem := …, step := … }` by hand
at every call site, and the two padded bases have a third shape again (block run

- terminal tail, `decodeFullB64`/`decodeFullB32`, which return `List UInt8` from
  a composition `Run` does not describe).

Two consequences, both measured:

1. **A consumer cannot write one filler.** `lean-ip` needs hex (IPv6 groups) and
   decimal (IPv4 octets) — two hands-assembled shapes today, plus a third for the
   padded pair if it ever reaches them. The interface, not the mathematics, is
   what a downstream library has to work around.

2. **No uniform text-to-number entry exists.** `numeralIso b hr` is over the
   _canonical_ quotient and `toNat` is **lax**:

   ```
   #eval toNat 10 [48,49,48]   -- "010" → some 10
   #eval toNat 10 [49,48]      -- "10"  → some 10
   ```

   A text parser needs the _rejecting_ form: RFC 3986 forbids a leading zero in
   an IPv4 octet, and `"010"` is octal to some resolvers. Today nothing in
   `basen` distinguishes the two spellings at the call site the parser reaches —
   the distinction lives inside `trimFor`, one rung below.

**Why now.** The next libraries are `lean-ip`, `lean-text`, and a varint/
protobuf layer. All three are consumers of exactly this surface. Every day this
gap stays open, the shape it forces is discovered inside a downstream package
where it costs a `codec` change to repair. This change closes it where it lives.

**Why not a probe first.** An earlier plan proposed spiking `takeWhile` against
UTF-8 and `alt` against an IPv6 grammar before this work. That is a second
changeset in a second repo, gated on a result nothing here depends on, and it is
the "investigate before shipping" shape that produced 21 audit changes against 15
building ones. It is **out of scope** and deliberately not deferred into this
change's tasks. If `takeWhile` does not fit UTF-8, `lean-text` discovers it and a
`codec` change follows with a real consumer behind it.

## What Changes

- **Five `Run` values** — `bitRun`, `quartetRun`, `octRun`, `digRun`, and the
  existing `hexRun` re-declared beside them — so `Run.decodeFull r n s` is the one
  uniform whole-input decoder for the five unpadded bases. **Zero new
  mathematics**: every `elem` and `step` already exists and is proved; each value
  is a one-line record.
- **A composed `Run` entry for the padded pair** — `b32Run`/`b64Run`, whose
  `decodeFull` is proved equal to the committed `decodeFullB32`/`decodeFullB64`.
  The composition and its commitments (`≤ 1` tail, `b64BlockElem_unambiguous`)
  already exist; the work is exposing it at the `Run`-shaped type, not
  re-proving it.
- **A strict numeral reader** — `numeralText b ds`, rejecting a non-canonical
  spelling, with the law "`numeralText b ds = toNat b ds` exactly when `ds` is
  the canonical form `trimFor b ds` yields". `trimFor`, `normF`,
  `fixed_is_numeral` and `trimFor_idem` already exist; this names the object a
  text parser calls and states the rejection.

**Not changed:** no `Codec` change of any kind, no `Base` enum, no dispatcher on
a radix index, no `codec` repository edit, no `cli` binary. `basen`'s existing
values and laws are untouched — every addition is beside them.

## Capabilities

### New Capabilities

None.

### Modified Capabilities

- `basen`: the decoding surface gains a uniform `Run` entry point for all seven
  bases and a rejecting numeral reader. Three requirements are modified —
  "The `basen` bases are `Codec` values", "One package covers all seven bases",
  and "A number is its canonical numeral modulo information-free variation" — and
  one is added. Each existing delta restates its live scenarios in full, because
  a MODIFIED block replaces the requirement wholesale.

## Impact

- **Code:** `../lean-basen` only — `BaseN/Base2.lean`, `Base4.lean`, `Base8.lean`,
  `Base10.lean`, `Base16.lean`, `Base32.lean`, `Base64.lean`, `BaseN.lean`
  (re-exports), `BaseN/RadixCodec.lean` (the reader), `Axioms.lean` (pins and the
  header constants). **No file in `lean-codec`'s `Codec/` is touched.**
- **Two repositories.** The code lands in `../lean-basen`; the spec delta and this
  change live here. They are separate git repositories with separate histories —
  a commit here does not commit a `BaseN/` edit.
- **Gate.** Every new public definition and theorem needs a `#guard_msgs`
  footprint block **and** a `gatedNames`/`definitionSurfaceAllowlist` entry in the
  same commit; `Axioms.lean`'s header constants (`741 = 686 + 55` today) move and
  must be re-derived, never pasted.
- **Consumers:** `lean-ip`, `lean-text`, and a varint layer are the intended
  beneficiaries. None is built by this change.
