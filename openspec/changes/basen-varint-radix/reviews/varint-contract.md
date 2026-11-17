# Varint: what `fstar-codec` records, and what `basen` actually does

Measurement date: 2026-11-17. Two parts. **Part B first** (`../fstar-codec`, read-only),
then **Part A** (probes against `../lean-basen`, every output copied verbatim).

Everything below is either a quote with a `file:line` or a command whose output is
reproduced. Nothing is inferred from a docstring without a probe, and where a docstring
and a probe disagree the probe is the finding.

---

## Part B findings — how `fstar-codec` records the varint contract

### B1. The varint contract, as documented

**Canonicity / minimality is a stated design obligation, `[D13]`.** `README.md:291-293`:

> ```
> **[D13] Numeric readers accept exactly the encoder's image.**
> `varint` (LEB128) and `digits_to_int` reject input their encoder never produces —
> overlong LEB128 (`[0x80;0x00]` is not `0`; `enc 0 = [0x00]`) and leading zeros.
> Without this the backward direction is **false**, not merely unproved, and no
> amount of proof work fixes it.
> ```

`README.md:428-431` states the same as a general rule for `codec_v2`:

> **[S8] (`codec_v2` target) Readers are _canonical by construction_, not by a side condition.**
> `[D13]` makes `dec` accept exactly `enc`'s image, so the backward law becomes
> _true_ rather than _conditional on the input_.

**But the rule is not enforced by the shipped pure decoder, and the repo says so.**
`README.md:1005` (the law table):

> | `varint` | ⛔ **FALSE** over the library's decoder — overlong LEB128 (`[D13]`); over the **canonical** reader: open (the value's lower bound, F60) | ✅ over the canonical reader, at full `wfcv = [0, 2^35)` — but see `[W10]`: the C path only reaches 2^32 |

and `src/Data.Codec.Types.fst:4346-4349`, in the `codec_v2` docstring:

> ```
>       - `varint`, `digits_to_int` — their `law_bwd` is **FALSE** over the
>                   library's decoders (`VarintNonCanonical.fst` for overlong
>                   LEB128; `[0x80;0x00]` decodes to `(0,2)` while `enc 0` has
>                   length 1).  The fix is canonical readers (F41/F42, Route A),
>                   not a weaker law; ...
> ```

So: **the shipped `varint.dec` (`Types.fst:1815`, `dec = (fun s -> varint_decode_go s 10 0 0 0)`)
ACCEPTS non-minimal encodings.** `varint_decode_go` has no group-zero test —
`Types.fst:185-193` is the whole body:

```
let rec varint_decode_go (s: byte_seq) (n: nat) (p: nat) (value: int) (shift: nat)
  : Tot (decode_result int) (decreases n) =
  if n = 0 then Inl (mk_decode_error UnexpectedEndOfInput p)
  else if p >= Seq.length s then Inl (mk_decode_error UnexpectedEndOfInput p)
  else let b = U8.v (Seq.index s p) in
    let piece = b % 128 in
    let v' = value + piece * pow2 shift in
    if b < 128 then Inr (v', p + 1)
    else varint_decode_go s (n - 1) (p + 1) v' (shift + 7)
```

The canonical reader is a **spike-only** artifact (`probe-f42/VARINT_*.fst`), not `src/`.
`README.md:308-310` names exactly which rejections live where and says `src/`'s decoder
is not one of them for leading zeros; the same holds for LEB128: "overlong LEB128
(`[0x80;0x00]` -> `None`) | the **leaf's canonical** `varint` reader | `probe-f41/A_Varint.fst`".

**Overflow is documented, per-chunk, in `API.md:280-292`:**

> ```
> Combinator 12: varint — variable-length integer, unsigned LEB128 encoding.
> Encodes values in [0, 2^35) as 1-5 bytes.  wfcv: [0 <= v < 34359738368].
> Decoder uses 10-byte fuel limit (well beyond the 5-byte maximum).
> ...
> C extraction: Pulse layer provides a U32.t-bounded encoder with
> [varint_encode_pred] byte-level specification.
> ```

and `Types.fst:1817-1822` in the `varint` literal itself:

> ```
>   (* wfcv range: [0, 2^35).  Pulse bridge (Data.Codec.Pulse) uses U32.t values
>      limited to [0, 2^32).  Pure values in [2^32, 2^35) are valid per this
>      codec but have no Pulse encode/decode path.  This is intentional for
>      typical protocols which only need 32-bit values over the wire; the headroom
>      ensures all valid U32 values fit comfortably in a 5-byte varint. *)
>   wfcv      = (fun v -> 0 <= v && v < 34359738368);
> ```

**Group-zero terminator rejection is documented only for the Pulse/C layer**, at
`src/Data.Codec.Pulse.fst:780, 790, 800, 811` (the pure spec) and `854, 866, 878, 891` (the `fn`) where each terminating branch carries
`if U8.eq (U8.rem b1 128uy) 0uy { DR_Inl ({ code: EC_ExpectedByte 0uy; pos = i }) }`
(and the `0x80`-prefixed equivalents at stops 3–5), plus the `EC_Overflow` branch at
`Pulse.fst:808-809` (spec) and `888-889` (fn). The pure decoder has **none** of these.

### B2. Is the Pulse/C decoder documented as a lockstep sibling of the pure spec?

**Yes, at three places, and the warning is explicit in the source.**

`src/Data.Codec.Pulse.fst:746-758` (the full warning, quoted exactly):

> ```
> (** varint_decode_expected: pure spec for decode_varint.
>
>     WARNING: hand-maintained duplicate of [decode_varint]'s body — the two
>     MUST stay byte-identical (the [fn]'s postcondition [r ==
>     varint_decode_expected i n s0] is the only safety net, and it is only as
>     strong as this spec faithfully mirrors the impl).  See AGENTS.md / the
>     reviewer-findings W2 follow-up on deriving one from the other.
>
>     Range asymmetry (W1): the 5th byte is constrained to [% 128 <= 15], so
>     the Pulse layer accepts exactly [0, 2^32) — whereas the pure [varint]
>     combinator's wfcv admits [0, 2^35) and [nbytes_of_varint] only returns 6
>     for n >= 2^35.  A 5-byte value whose 5th byte is 16..127 overflows U32 and
>     is rejected with [EC_Overflow].  There is no 6-byte Pulse path and no
>     [lemma_varint_enc_dec_6byte] — the U32-bounded Pulse encode/decode is the
>     deliberate, narrower surface (typical protocols need 32-bit wire values
>     only).
>
>     spec-only — noextract so Custard skips it. *)
> ```

`API.md:553` records the dependency in the public API listing:

> `decode_varint` (whose spec is the `noextract` `varint_decode_expected`).

`API.md:563`:

> `varint_encode_pred` and `varint_decode_expected` are not extracted.

**`AUDIT.md` discusses the duplication risk, and classifies it as unfixed.**
`AUDIT.md:181-184`:

> ```
> ## 7. The Pulse/C layer is a third design under one name
>
> `Data.Codec.Pulse` is a Pulse separation-logic layer (8 leaf codecs, C11
> extraction via Custard) whose spec is *hand-inlined* and *not* the pure
> `.enc`/`.dec` projections — hence its own separate, fragile varint roundtrip.
> ```

`AGENTS.md:303-307` records the posture in one sentence:

> C1 remains resolved as by-design (the anchor module's scoped
> `--admit_smt_queries true` is semantically neutral; anchors add no new VCs —
> see tasks.md). W1/W2 (varint `[0,2^32)` vs `[0,2^35)` range asymmetry and the
> hand-maintained `varint_decode_expected`/`decode_varint` spec/impl pair) are
> **documented**, not "fixed" — a written deferral, not a bug.

**What `[D13]` claims after `71ee296`** (`README.md:296-306`, added in whole by that
commit):

> (`[W8]`). **The Pulse/C decoder is in lockstep (_shipped_):** its
> `varint_decode_expected` and `decode_varint` carry the same group-zero test at
> stops 2–5, so the extracted C **rejects** `[0x80;0x00]` and `[0x80;0x80;0x00]`
> and accepts `[0x00]`, `[0x82;0x01]` exactly as the strict reader does
> (`fstar-codec` `32aa8e8`; evidence `codec-strict-isomorphism` `research.md`
> F80). The **pure** law's proof is what remains open, not the artifact's
> behaviour.

**The claim is true of the Pulse/C layer and false of the pure layer, and the sentence
"exactly as the strict reader does" is what makes it read as though it covers both.**
The strict reader named is the **spike** reader (`probe-f41/A_Varint.fst`), not
`src/`'s `varint.dec` — which has no group-zero test (quote in B1). So after `71ee296`
the C is _stricter_ than the pure spec it is supposed to be a lockstep sibling of, in the
opposite direction from the pre-`32aa8e8` state. `32aa8e8`'s own message says this
explicitly:

> Data.Codec.Pulse's varint_decode_expected and decode_varint did not, so
> the extracted C accepted input the pure spec rejects.

— i.e. the commit **fixed the C to match the spike spec and left the pure `src/` decoder
alone**, which is the (documented) `[D13]` gap. `[D13]`'s new paragraph does not restate
that the pure decoder still accepts, though `README.md:1005` does.

### B3. Is there a conformance table or spec-vs-impl matrix?

**There is a law table, and it is the closest thing; there is no spec-vs-impl conformance
matrix for varint.** `README.md:996-1007`, the `law_bwd`/`law_fwd` table:

> | Combinator      | `law_bwd`                                                                                                                               | `law_fwd`                                                                                                |
> | --------------- | --------------------------------------------------------------------------------------------------------------------------------------- | -------------------------------------------------------------------------------------------------------- |
> | ...             |
> | `varint`        | ⛔ **FALSE** over the library's decoder — overlong LEB128 (`[D13]`); over the **canonical** reader: open (the value's lower bound, F60) | ✅ over the canonical reader, at full `wfcv = [0, 2^35)` — but see `[W10]`: the C path only reaches 2^32 |
> | `digits_to_int` | ⛔ **FALSE** over the library's decoder — leading zero (`[D12]`); ...                                                                   |

The nearest thing to a spec-vs-impl matrix is the three-row table at `README.md:312-318`
("Which layer each rejection lives in"), which is a **rejection-location** table, not a
behaviour matrix:

> | rejection                                 | where it lives                                   | witness                            |
> | ----------------------------------------- | ------------------------------------------------ | ---------------------------------- |
> | leading zero (`"01"` -> `None`)           | the **leaf's canonical** reader (`[D12]`)        | `probe-f41/B_Digits.fst`           |
> | overlong LEB128 (`[0x80;0x00]` -> `None`) | the **leaf's canonical** `varint` reader         | `probe-f41/A_Varint.fst`           |
> | empty input (`""` -> `None`)              | **`src/`'s** `digits_to_int_decode_go` (`i > 0`) | `probe-f42/DIGITS_EMPTY_FIXED.fst` |

**Note the asymmetry that table makes visible and does not comment on:** two of the three
rejections live in spike readers and one in `src/`. A conformance matrix would have said
so per row; this table says it per witness path, and the reader has to know that
`probe-f41` ≠ `src/` to see it.

`check-readme-parity.sh` (per `CHANGELOG.md:58-62`) asserts anchor definition, lemma
counts, and section headings — **not** behaviour agreement between layers:

> `check-readme-parity.sh` — asserts the eight `##` sections match
> `../lean-codec/README.md` in name and order, that the published lemma counts
> match the three-form enumeration (`62 let + 31 let rec + 9 fn = 102`), that
> all 33 anchors (`[D1]`–`[D13]`, `[S1]`–`[S9]`, `[W1]`–`[W10]`, `[O1]`) are defined exactly
> once, ...

### B4. 32-bit vs 2^35 — the documented resolution

**The resolution is: they are different layers with different domains, stated as a gap,
not closed.** `README.md:681-696` (`[W10]`, added by the commit described at
`CHANGELOG.md:27-29`):

> **[W10] _The C tier's domain is narrower than the pure spec's_.**
> `varint.wfcv` admits `[0, 2^35)` (`Data.Codec.Types.fst`, in the `varint`
> literal, which says so explicitly), but the Pulse path is `U32.t`-valued, i.e.
> `[0, 2^32)`. Values in `[2^32, 2^35)` therefore have a pure specification, a
> proved `roundtrip`, and **no encode/decode path in the extracted C** — so a C
> consumer that trusts `wfcv` gets a codec that cannot round-trip part of its own
> domain.
>
> The source calls the headroom intentional ("typical protocols which only need
> 32-bit values over the wire"), and that may be the right call, but it is a gap
> between the specification and the artifact, and it is stated here rather than
> cited as a capability. Narrowing `wfcv` to `[0, 2^32)` is a design decision for
> `codec-strict-isomorphism`, not a documentation repair; until it is made, this
> entry stands — and it is **open work, not a settled limitation**, ...

`README.md:1132-1136` lists it as an **unmet requirement** of the speed criterion:

> | gap                                                           | state                                                                             |
> | ------------------------------------------------------------- | --------------------------------------------------------------------------------- |
> | **the C tier's domain is narrower than the spec's** (`[W10]`) | pure `varint.wfcv` is `[0, 2^35)`; the C path is `U32.t`-valued, i.e. `[0, 2^32)` |

And `README.md:755` files the remedy as scheduled:

> | `[W10]` | **a C domain as wide as the pure spec's** | scheduled — a design decision for `codec-strict-isomorphism` |

`CHANGELOG.md:26-29` records that the entry _replaced_ an earlier framing:

> Adds **`[W10]`**: `varint.wfcv` reaches `2^35` but the Pulse/C
> path is `U32.t`, so `[2^32, 2^35)` has a spec and no runtime path — previously
> cited as headroom, now stated as a gap.

### B5. Performance claim for varint

**There is none, and the repo says so in its own words.** `README.md:1137-1141`:

> Until a measurement exists, this document makes **no throughput claim**. A
> number invented here would be precisely the defect the migration exists to
> remove. The honest reading is: the artifact is built, linked and callable today;
> its _speed relative to hand-written C_ has not been established by this
> repository, and closing that gap is scheduled work, not a caveat.

`README.md:1135` names the specific missing artifact:

> | **the cost of the strict-law migration is unmeasured** (ledger item 6) | no benchmark harness exists in this repository; the added work is one comparison on an already-loaded register (an _estimate_, not a result) |

`grep -rn -i 'bench\|ns/\|ns per\|throughput' --include=*.md --include=Makefile --include=*.sh .`
(excluding `LICENSE.md`) returns **three** hits, all in `README.md` at 1135/1137 and
the word "benchmark harness" above. **No `ns` figure, no benchmark file, no
`bench` target anywhere in the repository.** `test/` holds five `Data.Codec.Test.*.fst`
files and no timing code.

### B6. `&`/shift vs `%`/`*` in the varint path

**Spec (`src/Data.Codec.Types.fst`) — `%`, `*`, `+`, `/` only. No shift, no `&`.**

`Types.fst:185-193` (decode, quoted in full in B1) uses:
`b % 128`, `value + piece * pow2 shift`, `shift + 7`.

`Types.fst:199-205` (encode) uses:
`v % 128`, `v / 128`, `nat_of_int ((v % 128) + 128)`.

`Types.fst:159-161` (`pow2`): `if n = 0 then 1 else 2 * pow2 (n - 1)`.

**C-emitting (`src/Data.Codec.Pulse.fst`) — `U32.rem`, `U32.mul`, `U32.add`, `U32.div`, `%` only. No shift, no `&`.**

Decode dispatch, `Pulse.fst:768-771`:
`U32.uint_to_t (U8.v b0 % 128)`, `U32.add v0 (U32.mul (U32.uint_to_t (U8.v b1 % 128)) 128ul)`,
`U32.rem (uint8_to_uint32 b0) 128ul`.

Terminator tests, `Pulse.fst:779-781` (spec) / `853-855` (fn):
`if U8.eq (U8.rem b1 128uy) 0uy { DR_Inl ({ code: EC_ExpectedByte 0uy; pos = i }) }`.

Overflow test, `Pulse.fst:808-809` (spec); the `fn` body at `Pulse.fst:887-889` says the same:
`if U32.gt b4_val 15ul { DR_Inl ({ code = EC_Overflow; pos = i }) }`.

Values come from literal constants, not shifts — `Pulse.fst:813` and `Pulse.fst:893`:
`U32.add v3 (U32.mul b4_val 268435456ul)` (268435456 = 2^28).

The **encoder**, `Pulse.fst:399-400, 455-459`:
`U32.rem n 128ul \`U32.add\` 128ul`, `U32.div n 128ul`,
`U32.rem (U32.div n 2097152ul) 128ul \`U32.add\` 128ul`, `U32.div n 268435456ul`.

**Operators appearing:** `%` (F\* `mod`, Pulse `U32.rem`, `U8.rem`), `*` / `U32.mul`,
`+` / `U32.add`, `/` / `U32.div`, and `>=`/`<` comparisons. `grep -n '"<<\|>>\|land \|& '`
over both files returns only `&&` boolean conjunctions (`Types.fst:221, 254, 258, 641,
663, 812, 862, 1165, 1268, 1300, 1337, 1376, 1423, 1790, 1793, 1796, 1799, 1823`).
**Zero bitwise-shift and zero bitwise-and operators in the varint path.**

(One is in the `pow2` comment, `Types.fst:154`, as prose.)

---

## Part A findings — the Lean implementation, measured

All probes run as instructed:

```
cd /Users/user/_/lean-basen && printf '<code>' > /tmp/vp/pN.lean \
  && nix develop --command lake env lean /tmp/vp/pN.lean
```

### A1. Overflow: `varintValue` is **unbounded `Nat`, with no bound anywhere**

Measurement /tmp/vp/p1.lean, verbatim output (the shell prints one banner line first —
`basen dev shell — lean (version` — which is the devshell's `echo`, not Lean):

```
some 34359738367
some 4294967295
some 8589934591
some 4398046511103
some 151115727451828646838271
```

mapped to the inputs:

| input                             | `varintValue`                                |
| --------------------------------- | -------------------------------------------- |
| `[0xFF,0xFF,0xFF,0xFF,0x7F]`      | `some 34359738367` (= 2^35 − 1)              |
| `[0xFF,0xFF,0xFF,0xFF,0x0F]`      | `some 4294967295` (= 2^32 − 1)               |
| `[0xFF,0xFF,0xFF,0xFF,0x1F]`      | `some 8589934591` (**= 2^33 − 1**)           |
| `[0xFF,0xFF,0xFF,0xFF,0xFF,0x7F]` | `some 4398046511103` (= 2^42 − 1)            |
| 10-byte `…0xFF,0x7F`              | `some 151115727451828646838271` (= 2^70 − 1) |

A 13-byte probe (/tmp/vp/pe.lean) confirms it keeps going:
`some 2475880078570760549798248447` (= 2^90 − 1).

Confirmed by `#check` (/tmp/vp/p2.lean):

```
varintValue : List UInt8 → Option Nat
varintEncode : Nat → List UInt8
varintRun : List UInt8 → Option (List UInt8 × UInt8)
shiftFold : List Nat → Nat
```

**`grep -n '2\^\|4294967296\|2 \*\* 32\|UInt32\|U32\|2\^35\|34359738368' BaseN/Varint.lean`
returns nothing** (exit 1). There is **no** 32-bit bound, **no** 2^35 bound, **no**
`EC_Overflow` analogue, and no `UInt32`/`U32` anywhere in the module. `varintValue` accepts
every well-terminated input at any width, and does not accept a 2^32 value _and_ a
2^70 value differently — it accepts both.

Lean is **strictly more permissive** here than both fstar layers: fstar's pure spec bounds
at 2^35 (`Types.fst:1823`) and its C bounds at 2^32 (`Pulse.fst:808-809`).

### A2. Canonicity / group-zero terminator: Lean **accepts everything**

Probes (/tmp/vp/p1.lean), verbatim:

```
some 1
some 0
some 16384
some 128
```

mapped:

| input                | `varintValue` | canonical form of that value (`varintEncode`)                       |
| -------------------- | ------------- | ------------------------------------------------------------------- |
| `[0x81, 0x00]`       | `some 1`      | `[0x01]` (`#eval varintEncode 1` → `[1]`)                           |
| `[0x80, 0x00]`       | `some 0`      | `[0x00]` (`#eval varintEncode 0` → `[0]`)                           |
| `[0x80, 0x80, 0x01]` | `some 16384`  | `[0x80, 0x80, 0x01]` (`#eval varintEncode 16384` → `[128, 128, 1]`) |
| `[0x80, 0x01]`       | `some 128`    | `[0x80, 0x01]` (`#eval varintEncode 129` → `[129, 1]`)              |

**All four are accepted.** Non-minimal inputs `[0x81,0x00]` (value 1, canonical `[0x01]`,
length 1) and `[0x80,0x00]` (value 0, canonical `[0x00]`, length 1) decode, so Lean's
decoder accepts byte strings **its own encoder never emits**. `[0x80,0x80,0x01]` and
`[0x80,0x01]` are minimal and are correctly accepted.

The exact sentence documenting this is `BaseN/Varint.lean:71-73`:

> ```
>   * any canonicity law about *which* byte strings decode to a value — a non-minimal
>     encoding such as `[0x81, 0x01]` for `1` is accepted, which is LEB128's own reading
>     and a property of the format rather than of this layer;
> ```

**That sentence contains a factual error which the same file corrects 341 lines later.**
`[0x81, 0x01]` has groups `[1, 1]` and decodes to **129**, not 1 — and it is _minimal_
for 129. The module's own `example` at `Varint.lean:410-411` says so:

```
/-- `[0x81, 0x01]` — groups `[1, 1]`, value `129`. -/
example : varintValue [0x81, 0x01] = some 129 := by decide
```

The correct non-minimal witness is `[0x81, 0x00]` for 1 (groups `[1, 0]`, value 1,
canonical `[0x01]`), which the module _does_ pin at `Varint.lean:413-414` — for a
different purpose (the palindromic-symmetry discussion) — and which the header sentence
does not cite. **The header's example is wrong and the body's is right.**

### A3. Consumed length: **not returned; it is not recoverable from any public signature**

`grep -n 'varintRun\|consumed\|Suffix\|remaining' BaseN/Varint.lean` returns
`varintRun` and nothing else relevant — no `Suffix`, no `consumed`, no `remaining`.

Exact signatures:

```
varintRun    : List UInt8 → Option (List UInt8 × UInt8)
varintValue  : List UInt8 → Option Nat
varintEncode : Nat → List UInt8
```

**`varintRun` returns `(members, terminator)` but not the remainder**, and `varintValue`
projects to `Nat`, discarding even the members. A caller with a cursor therefore cannot
advance it from any of these: the only route is `varintRun_reassemble`
(`Varint.lean:206-209`), which is an **existential**:

```
theorem varintRun_reassemble : ∀ (bs : List UInt8) (ms : List UInt8) (t : UInt8),
    varintRun bs = some (ms, t) → ∃ rest, bs = ms ++ t :: rest
```

— it proves a `rest` exists but does not compute it. To advance a cursor a caller must
recompute the split itself (`ms.length + 1`) from the `ms` that `varintRun` returns,
which is _possible_ (`ms` is returned) but is not what the module offers.

Contrast fstar's `varint_decode_go` (`Types.fst:185-186`), which returns
`decode_result int = either decode_error (int & nat)` — the value **and** `out_pos`
(`Types.fst:192`: `if b < 128 then Inr (v', p + 1)`) — as an ordinary return, and
`Pulse.fst`'s `decode_result_c` with an explicit `n` field (`Pulse.fst:772`:
`DR_Inr ({ n = 1ul; value = v0 })`). fstar's consumed-count laws are
`lemma_varint_decode_inr_bound` (`Types.fst:561-563`, `out_pos <= p + n /\ out_pos > p`)
and `lemma_varint_decode_consumed_le_len` (`Types.fst:590-593`).

The module says the stream layer is elsewhere, `Varint.lean:359-363`:

> `varintValue` decodes the **first** numeral and never inspects what follows, so
> `[0x05, 0x80, 0x80]` is `some 5` with two bytes of truncated continuation discarded,
> and `[0x81, 0x01, 0x82, 0x02]` is `some 129` with a whole second numeral discarded.
> Rejecting either is the stream layer's job, and this layer does not claim it.

Both of those examples are confirmed by probe (/tmp/vp/p1.lean): `varintValue [0x05, 0x80, 0x80]`
→ `some 5`, and `varintRun [0x81, 0x01, 0x82, 0x02]` → `some ([129], 1)`.

### A4. Performance shape

**Carrier.** `grep -n 'List\|Array\|ByteArray\|Seq' BaseN/Varint.lean` shows **`List`
exclusively** — `List UInt8` in, `List Nat` intermediate, `Option Nat` out. **No `Array`,
no `ByteArray`, no `Seq`, no `Bytes n`** in the module. (`#check` in A1 confirms.)

**`varintValue` takes `List UInt8`, not `Bytes n`.** A caller holding a `Bytes n`
(`Codec/Codec.lean:72`: `abbrev Bytes (n : Nat) : Type := Fin n → UInt8`) must first
materialise a `List UInt8` of length `n` — a full copy — because `BaseN/Varint.lean`
imports only `BaseN.Radix` and mentions no length-indexed carrier.

**The rest of `basen` decodes from `Bytes n` and returns `Option (List α)`.**
`BaseN/Common.lean:492-493`:

```
def decodeFull (r : Run α) {n : Nat} (s : Bytes n) : Option (List α) :=
  Codec.decodeFull r.elem r.step n s
```

with the docstring at `Common.lean:490-491`: "Yields `Option (List α)` over a `Bytes n`".
So `basen`'s run layer is already `Bytes n → Option (List α)`; `Varint.lean` is not part
of it, which `Varint.lean:210-213` concedes ("a numeral does not own the whole byte
string, which is precisely what a `Codec`-level `Run` would add and this layer does not
claim").

**Zero `@[inline]` and zero `@[extern]`:**
`grep -c '@\[inline\]\|@\[extern\]' BaseN/Varint.lean` → **`0`**.
There is no `Array`-based path either (see carrier, above).

**Is the decode allocating? Yes — and the input is already a `List`, so every step is a
cons cell.** Trace through `Varint.lean:265-268`:

```
def varintValue (bs : List UInt8) : Option Nat :=
  match varintRun bs with
  | none => none
  | some (ms, t) => some (shiftFold ((ms ++ [t]).map group))
```

For a **5-byte** input, counting the heap objects that are _not_ the caller's input list:

1. `varintRun` (`Varint.lean:100-106`) recurses over `bs` and, **on the way out**, builds
   `some (c :: ms, t)` at each level — a fresh `List UInt8` cons plus a `Prod` plus an
   `Option.some` per continuation byte. For 5 bytes: **4 cons cells + 4 `Prod`s + 4
   `some`s + 1 `Prod` + 1 `some` at the base**.
2. `ms ++ [t]` — `init`-append. It walks `ms` and conses a **second** fresh
   `List UInt8` of length `ms.length + 1`, **plus one extra cons for the singleton `[t]`
   that is then discarded by the append**. For 5 bytes: **5 cons** for the result + **1
   cons** for `[t]`.
3. `.map group` — a **third** list, `List Nat`, one cons per element. 5 cons + 5 `Nat`
   boxed cells.
4. `shiftFold` (`Varint.lean:108`) — `gs.foldr`; no allocation (the fold is strict through
   `Nat`), but it **re-walks** the list a second time after `map` built it.

So for 5 bytes: **≈ 4 + 2 (Option/Prod at base) + 6 + 5 + 5 ≈ 22 heap objects**, and the
input list is walked **four** times (`varintRun`, `++`, `map`, `foldr`). None of this
survives the optimiser as anything but allocation, and the module carries no
`@[inline]` for `group` or `shiftFold`, both of which are one-liners the compiler would
otherwise have to inline on its own.

**Is `varintRun`'s `List UInt8 members` avoidable?** It is avoidable **in a different
formulation**, and the module already has the ingredients to avoid it. `varintRun` holds
`ms` because the fold is `shiftFold` over `(ms ++ [t]).map group` — _least-significant
group first_, so the fold's `acc * 128 + g` needs the list built left-to-right. A single
pass that returns the value and the consumed count together (`Nat × Nat`, no list) would
remove steps 1–3 entirely: the value is `Σ gₖ·128^k` computed by Horner from the
highest-index group, which one accumulator and one length counter compute as the bytes are
read. **But that reformulation is not this module's:** `varintRun`'s `ms` is returned
because `varintRun_member_high` / `varintRun_reassemble` are stated over it, and
`varintRun_reassemble` is the module's honesty law about what a numeral owns. The
allocation is the price of the _run decomposition as a value_, which the module chose in
order to state that law. The cheapest fix that keeps every existing theorem is a
`shiftFold`-free value path used only when the decomposition is not needed; the module has
no such path now.

### A5. Is there a C reference to benchmark against?

**No. There is no varint C reference anywhere.**

- `ls /Users/user/_/lean-codec/Codec/*.c` → exactly two files: `Codec/ByteSlice.c`
  (Layer 2, `@[extern]`, not in the axiom gate) and `Codec/CRef.c` (bench reference).
- `grep -n -i 'varint\|leb128' Codec/CRef.c` → **no match** (exit 1). `CRef.c` is
  `codec_cRefByteMany` only: "Decode `a` (a `ByteArray`) as many `Codec.byte`: one value
  per byte" (`CRef.c:48`), and it exists for one ratio — the per-byte `Codec.byte`
  cursor loop. `CRef.c:16-22` states the rule that would govern a new reference:

  > `AGENTS.md` records that quoting a ratio against `memcpy` is a category error —
  > `memcpy` moves a byte, a parser does per-element work — and that "the honest
  > reference is a hand-written C parser, which this repo does not yet measure". This
  > is that reference, and nothing else.

- `AGENTS.md:...` ("Do not add a second such file, and do not move or delete this one")
  restricts `Codec/`'s non-library `.c` to exactly one, so a varint C reference could
  not be added beside `CRef.c` without amending that rule.
- `Varint.lean` itself: no `@[extern]`, no FFI (`grep -c '@\[inline\]\|@\[extern\]'` → 0).

So **a varint throughput figure for `basen` cannot be compared to C today, and no figure
for either package exists** (fstar: B5 above; basen: no bench, `BaseN/Varint.lean` has no
timing code).

### A6. Axioms check

**Method:** (i) `#print axioms` on the ten spine theorems, in one probe
(/tmp/vp/ax.lean), verbatim below; (ii) `grep -n 'Classical\|sorry\|admit\|native_decide'
BaseN/Varint.lean` → **no match** (exit 1); (iii) the gate's own `#guard_msgs` blocks
pin every law (`Axioms.lean:2900-2917` etc., `grep -n 'Varint' Axioms.lean` returns 30+
lines of `#print axioms BaseN.Varint.*`).

Verbatim (/tmp/vp/ax.lean):

```
'BaseN.Varint.varintValue_varintEncode' depends on axioms: [propext, Quot.sound]
'BaseN.Varint.varintValue_no_terminator' does not depend on any axioms
'BaseN.Varint.varintValue_none_iff' depends on axioms: [propext]
'BaseN.Varint.varintRun_reassemble' depends on axioms: [propext]
'BaseN.Varint.shiftFold_natGroups' depends on axioms: [propext, Quot.sound]
'BaseN.Varint.varintRun_emit' depends on axioms: [propext, Quot.sound]
'BaseN.Varint.varintValue_ne_toNat_128' depends on axioms: [propext]
'BaseN.Varint.varintRun_member_high' depends on axioms: [propext]
'BaseN.Varint.natGroups_lt' depends on axioms: [propext, Quot.sound]
'BaseN.Varint.shiftFold_lt' depends on axioms: [propext, Quot.sound]
```

**Zero `Classical.choice`. Zero `sorry`. Every law is `[propext, Quot.sound]`-or-clean.**
The module's own closing sentence (`Varint.lean:84-85`) is accurate: "Every law here is
`[propext, Quot.sound]`-only, stdlib-only."

---

## Divergence table

| property                             | fstar-codec behaviour                                                                                                                                                                                                                                                          | basen behaviour                                                                                                                                                | agreed?                                                                                                                                                       | source                                                                  |
| ------------------------------------ | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ | -------------------------------------------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------- |
| **overflow bound (pure spec)**       | rejects? **No** — `varint_decode_go` has no upper bound; `wfcv = [0, 2^35)` bounds _encoding_, not decoding. `[0xFF,…,0x7F]` 5-byte → the arithmetic yields the value; `nbytes_of_varint` returns 6 for `n ≥ 2^35` and "the 6-byte case is unreachable for valid codec values" | **no bound at all**, encode or decode: `varintValue [0xFF×10,0x7F] = some (2^70−1)`, class-13 → `2^90−1`                                                       | **no** — fstar caps `wfcv` at 2^35, basen caps nothing                                                                                                        | `Types.fst:1823`, `Types.fst:1464-1470`, probe A1                       |
| **overflow bound (C / Pulse)**       | **rejects** as `EC_Overflow` when the 5th byte's `% 128` is `> 15`, i.e. domain is `[0, 2^32)`                                                                                                                                                                                 | n/a — no C path exists, so no bound exists                                                                                                                     | **no**                                                                                                                                                        | `Pulse.fst:808-809`; A5                                                 |
| **group-zero terminator**            | **pure `src/`: ACCEPTS** (`[0x80;0x00]` → `Inr (0,2)` per `Types.fst:4347-4348`); **Pulse/C: REJECTS** `EC_ExpectedByte` at stops 2–5                                                                                                                                          | **ACCEPTS** (`varintValue [0x80,0x00] = some 0`)                                                                                                               | **no** — three layers, two behaviours; basen matches `src/`, not the C                                                                                        | `Types.fst:185-193`, `Pulse.fst:779-781`, `README.md:312-318`, probe A2 |
| **non-minimal encoding**             | `src/`: accepted (`[0x80;0x00]` decodes to `(0,2)`); canonical reader: **rejects** (spike-only, `probe-f41/A_Varint.fst`)                                                                                                                                                      | **accepted** — `[0x81,0x00] → some 1` while `varintEncode 1 = [0x01]`; documented at `Varint.lean:71-73`                                                       | **yes, for `src/`; no, for the canonical reader** — and basen _agrees with the shipped decoder_, not with the documented design                               | `Types.fst:4346-4349`, `README.md:1005`, probe A2                       |
| **consumed length**                  | **returned**: `decode_result int = either decode_error (int & nat)` — value **and** `out_pos`; C: `decode_result_c` with `n` field; bounds proved (`lemma_varint_decode_inr_bound`, `..._consumed_le_len`)                                                                     | **not returned**: `varintValue : List UInt8 → Option Nat`; `varintRun` returns `(members, terminator)` but not the remainder; only an existential `∃ rest` law | **no** — a cursor can be advanced in fstar, cannot in basen without recomputing the split                                                                     | `Types.fst:186,193`, `Pulse.fst:789`, `Varint.lean:206-209,265`         |
| **type carrier**                     | `byte_seq = Seq byte` (spec), `Pulse.Lib.Array.array U8.t` (C), `U32.t` values/offsets                                                                                                                                                                                         | `List UInt8` in, `Option Nat` out; **zero** `Array`/`ByteArray`/`Bytes n`/`Seq` in the module                                                                  | **no**                                                                                                                                                        | `Pulse.fst:762`, `Common.lean:492`, grep A4                             |
| **dedup (spec vs impl duplication)** | **acknowledged as a risk and unfixed**: "hand-maintained duplicate … the two MUST stay byte-identical … only as strong as this spec faithfully mirrors the impl" — _documented_, not "fixed", per `AGENTS.md:304-307`                                                          | n/a — no second implementation; **one** decoder, and the module states what it does not claim (`Varint.lean:60-79`)                                            | **not applicable** — but note basen's _single_ implementation is why it cannot drift from itself, and also why it has no spec/impl agreement theorem to state | `Pulse.fst:746-758`, `AUDIT.md:181-184`                                 |

**A note on which column is "right".** On the two rows that are _contract_ questions —
non-minimal encoding and consumed length — the divergence is not basen-vs-fstar, it is
basen-vs-`src/` on one and basen-vs-`src/` on the other, and in both cases **fstar's own
documentation states the stricter behaviour while its shipped decoder implements the
looser one**. basen's decoder matches fstar's shipped decoder; basen's _documentation_
(the header clause at `Varint.lean:71-73`) matches nobody, because its example is wrong
(A2).

---

## CORRECTNESS gaps

Ranked by what a caller would get wrong. The owner's stated priority is "correctness in
this library", so the ordering is by observable-behaviour risk, not by proof obligation.

### C1 (highest). `basen` accepts unbounded varints; there is no overflow contract to state a law about

`varintValue` returns `Option Nat` and accepts **every** well-terminated input at any
width. Measured: 5-byte `0x1F` terminator → `some (2^33−1)`; 10-byte → `some (2^70−1)`;
13-byte → `some (2^90−1)`. `grep` for a bound returns nothing.

Neither fstar layer does this: the pure spec bounds encoding at 2^35 and the C rejects
with `EC_Overflow` above 2^32. **So `basen` cannot express fstar's `EC_Overflow` at all** —
there is no error type, no bound, and no theorem about rejection above a threshold. A
consumer of `basen` that puts a `varintValue` result into a `UInt32` gets silent truncation
(`UInt32.ofNat`), the exact failure `[D13]` and `[W3]` ("`uint8.enc 1000` yields `0xE8`")
were created to remove on the fstar side. **This is a hole, not a design choice that is
documented as one:** `Varint.lean` never mentions a radix limit, a `UInt32`, or an overflow
case. The nearest statement is the module docstring's "Not established, deliberately" list
(`Varint.lean:68-79`), which names **canonicity** and **what follows the numeral** but
**not** width.

### C2. `basen` cannot advance a cursor from any signature it publishes

`varintValue` discards the members; `varintRun` returns them but **not the remainder**.
The only reassembly fact is existential (`Varint.lean:206-209`). A caller must compute
`ms.length + 1` itself. fstar's decoder returns `(value, out_pos)` and _proves_ the bound
(`lemma_varint_decode_inr_bound`: `out_pos <= p + n /\ out_pos > p`). **`basen` proves no
such thing for any signature** — `varintRun_reassemble` is a `∃`, not a computed offset,
and there is no theorem of the form `consumed ≤ length`. A stream parser therefore has to
re-derive the split, and the "stream layer" the module defers to does not exist in
`BaseN/` (no `Varint` run, no `Suffix` use).

### C3. `basen` accepts non-minimal encodings and has a law-shaped hole where a canonicity

theorem should be — **and its own header miscites the witness**

Its decoder accepts `[0x81,0x00]` (`some 1`) and `[0x80,0x00]` (`some 0`), both of which
its encoder never emits (`varintEncode 1 = [0x01]`, `varintEncode 0 = [0x00]`). That is
**defensible and deliberate** — LEB128 does permit it, and the module says so. The gap is
narrower:

**the sentence that documents it cites the wrong witness.** `Varint.lean:71-73` (the
first bullet of "What is established, and what is not", `Varint.lean:66-79`) reads:

> "a non-minimal encoding such as `[0x81, 0x01]` for `1` is accepted"

`[0x81, 0x01]` is groups `[1, 1]` → **129**, and it _is_ minimal for 129. The module's own
`example` at `Varint.lean:410-411` states `varintValue [0x81, 0x01] = some 129`, and
`Varint.lean:26-33` already records that a spliced example of exactly this shape
("an earlier draft of this table contained" the splice) is _the_ defect it was written to
avoid. The correct witness is `[0x81, 0x00]` for 1 — which the file pins elsewhere
(`Varint.lean:413-414`) for a different reason. **This is the repo's documented defect
class ("a number or claim a check never looks at") firing inside the sentence that
declares what the module does not claim** — the claim is prose, nothing reads it, and
the one witness it offers is false. The policy statement itself (a _canonicity law_ is
deliberately not established, because LEB128 permits non-minimal encodings) is correct
and is the module's clearest contract sentence; only its example is wrong. `Varint.lean:26-33`
already records that a spliced bytes/groups example of exactly this shape is the defect
that docstring was written to prevent.

### C4. `basen` is looser than fstar's C on the terminator, in the direction `fstar` just fixed

fstar's `32aa8e8` _tightened_ the C to reject group-zero terminators so the C matches the
spike's strict reader. `basen` accepts them. That is consistent with fstar's **`src/`**
decoder (which also accepts) and inconsistent with fstar's **C** and its **documented
design** (`[D13]`, `[S8]`: "readers are canonical by construction"). So `basen` and
fstar-codec's C disagree on observable behaviour for `[0x80,0x00]`: C rejects with
`EC_ExpectedByte 0uy`, basen returns `some 0`. If a future `basen` C path is modelled on
`Pulse.fst`, this difference becomes a cross-package bug.

### C5 (lowest, and it is not a bug). `basen` carries different _types_, so "agreement"

is not well-typed

fstar decodes `Seq byte`/`Array U8.t` to `int`; basen decodes `List UInt8` to `Nat`.
`int` can be negative (fstar's `value : int`, `Types.fst:185`; `pow2` returns `int`,
`Types.fst:158-161`) and `Nat` cannot. The domains differ at the type level before any
behaviour question is asked, which is why the divergence table has two "no" rows that are
carrier disagreements rather than semantic ones.

---

## PERFORMANCE gaps

No measurement exists for either package (fstar: `README.md:1137`, "no benchmark harness
exists in this repository"; basen: no bench, no `@[extern]`). So this section is what
_would_ stop `basen` from being close to C, named, with no number attached.

**P1. The carrier is `List UInt8`, and every call copies the input into it.**
`varintValue : List UInt8 → Option Nat`. A caller with a `Bytes n`
(`Fin n → UInt8`) or an `Array UInt8` must materialise a `List` first — one cons per byte,
n + 1 allocations for a length-n buffer, before the decode begins. `basen`'s own run layer
already works over `Bytes n` (`Common.lean:492`), so **`Varint.lean` is the only decoder
in `BaseN/` that cannot be handed the library's own substrate.**

**P2. `varintRun` allocates a decomposition to project a `Nat` out of it.**
Per continuation byte: one `List` cons, one `Prod`, one `Option.some`. Those exist only so
`varintRun_member_high` / `varintRun_reassemble` can be stated. **Named cause: a law about
the decomposition being stated over a value the decoder must build to use.** Not "boxed
scalars" — `Nat` here is unboxed enough that the fold is not the cost; the cons cells are.

**P3. The list is rebuilt twice more after the decomposition.** `ms ++ [t]` builds a
second `List UInt8` (and a discarded singleton `[t]`), then `.map group` builds a
`List Nat`. **Named cause: `shiftFold` takes `List Nat` (least-significant first) rather
than consuming the byte list directly**, so the value needs an intermediate list of the
_same length as the input_ on top of the decomposition it already has. A left fold over
`bs` accumulating `(acc, k)` would need neither.

**P4. Four separate traversals of a 5-byte input.** `varintRun`, `++`, `map`, `foldr`.
**Named cause: the fold and the split are two functions where one pass would do.** The
split decides _where_ to stop; the fold needs exactly that information.

**P5. No `@[inline]`, no `@[extern]`, no `Array` path — measured, not assumed.**
`grep -c '@\[inline\]\|@\[extern\]' BaseN/Varint.lean` → `0`. `group` and `highBitSet` are
one-line `def`s with no inlining hint.

**P6. There is no C reference to compare against, and the repo's rule prevents adding one
beside `CRef.c`.** `CRef.c` is `codec_cRefByteMany` only; `AGENTS.md` says "Do not add a
second such file." A varint C yardstick is therefore a _rule amendment_ first and a
benchmark second — which matters, because fstar's entire varint performance posture is
"unmeasured" (`README.md:1135`), so there is no cross-package number to adopt either.

---

## REFUTED

### R1. "`varintValue [0xFF,0xFF,0xFF,0xFF,0x1F]` is ≥ 2^32, i.e. the probe that should

show fstar's `EC_Overflow`."

**Refuted.** That input is `some 8589934591 = 2^33 − 1`, and 2^33 − 1 **< 2^35**, so it is
inside fstar's pure `wfcv` and is _not_ the overflow witness against the pure spec. It
_is_ above 2^32, so it _would_ be `EC_Overflow` on the Pulse/C path
(`Pulse.fst:808-809`, 5th-byte group 31 > 15). The overflow witness against the **pure**
spec is `[0xFF,0xFF,0xFF,0xFF,0x7F]` → `some 34359738367 = 2^35 − 1` — still inside! — so
the smallest input outside fstar's pure range is a **6-byte** one, e.g.
`[0xFF×5, 0x01]` (= 2^35). Evidence:

```
#eval varintValue [0xFF,0xFF,0xFF,0xFF,0x1F]   →  some 8589934591
#eval (varintValue [0xFF,0xFF,0xFF,0xFF,0x1F]) == some (2^33 - 1)  →  true
#eval (varintValue [0xFF,0xFF,0xFF,0xFF,0x0F]) == some (2^32 - 1)  →  true
#eval (varintValue [0xFF,0xFF,0xFF,0xFF,0x7F]) == some (2^35 - 1)  →  true
```

So the brief's label "(this is >= 2^32 — fstar would reject as EC_Overflow)" is right
about the **C** and wrong about the **pure spec**. Both are true statements; they are
about different layers, which is `[W10]`.

### R2. "`varintValue` is bounded because `shiftFold_lt` proves a range."

**Refuted.** `shiftFold_lt` (`Varint.lean:310-312`) states
`shiftFold gs < 128 ^ gs.length` — a bound _as a function of the group count_, not a bound
on the group count. With no limit on `gs.length` there is no limit on the value, which is
exactly what the 10- and 13-byte probes show. The lemma is true and carries no width
contract.

### R3. "`basen`'s non-minimal acceptance is the same defect fstar's `[D13]` fixes."

**Refuted as stated.** fstar's `[D13]` fixes the _law_ (`law_bwd` is false over a
non-canonical reader), and it does so by narrowing the reader in a **spike**. `basen`
states **no `law_bwd`** at all — its law is `varintValue_varintEncode`
(`Varint.lean:340`), one direction only, `[propext, Quot.sound]`-only, and **true as
stated**. There is no circularity and no false law in `Varint.lean`. The gap is that
`basen` has no _decoder-canonical_ theorem and no _encoder minimality_ theorem — but it
does not claim either, and the module says so. **The only actual defect is the miscited
witness in that very sentence (C3).**

### R4. "`varintRun` cannot be used to advance a cursor because it returns no remainder."

**Refuted — partially.** `varintRun` returns `ms`, and `ms.length + 1` is the consumed
count, so a caller _can_ compute it. What is missing is a **theorem** stating it (no
`consumed ≤ length`, no non-emptiness) and any signature that returns it directly. So the
defect is "no computed-offset API and no consumed-bound law", not "impossible" (C2,
softened).

### R5. "`AUDIT.md` does not discuss the hand-maintained-duplicate risk."

**Refuted.** `AUDIT.md:181-184` (§7, "The Pulse/C layer is a third design under one name")
names it as "_hand-inlined_ and _not_ the pure `.enc`/`.dec` projections — hence its own
separate, fragile varint roundtrip", and `AGENTS.md:304-307` calls the pair "**documented**,
not 'fixed' — a written deferral, not a bug". The risk is recorded twice, in two files, in
the terms that matter.

### R6. "`fstar-codec` records a varint throughput figure somewhere."

**Refuted.** `grep -rn -i 'bench\|ns/\|ns per\|throughput'` over `*.md`, `Makefile`,
`*.sh` (excluding `LICENSE.md`) returns three hits, **all** stating that no measurement
exists (`README.md:1135`, `1137`). There is no benchmark file, no `bench` target, no `ns`
number for varint or for any other combinator.

### R7. "There is a spec-vs-impl conformance matrix for varint."

**Refuted.** What exists is (a) a `law_bwd`/`law_fwd` table (`README.md:996-1007`) and
(b) a three-row _rejection-location_ table (`README.md:312-318`). Neither compares `src/`
behaviour to `Pulse.fst` behaviour row by row; the `[D13]` paragraph is the closest thing,
and it asserts agreement rather than testing it. `check-readme-parity.sh` asserts anchors,
lemma counts and headings — not behaviour. **No conformance check exists in either
repository for varint**, which is why the divergence in this report had to be found by
reading `Pulse.fst` against `Types.fst` by hand.

---

## Summary

**`basen`'s varint is a different object from `fstar-codec`'s, correctly and by its own
statement**, with one arithmetic-free defect (a miscited witness at `Varint.lean:71-73`)
and two contract holes it never claims to fill (no width bound; no computed consumed
offset). On the two questions the owner's priority names — canonicity and overflow —
**`basen` is looser than every fstar layer, and `fstar`'s own documentation is looser than
its own C**, so there is no single "correct" behaviour to converge on: three
implementations, three domains. The single number worth carrying is that the value
returned for a 5-byte `0x1F` terminator is `some (2^33 − 1)` — inside fstar's pure
`wfcv`, **outside** its C's — which is precisely `[W10]` expressed as a probe rather than
a paragraph.
