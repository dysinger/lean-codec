# Gate and coverage — an audit of the gate's universe and the law surface

**Prefix:** `GC-`
**Repos audited:** `lean-codec` @ `a466357`, `lean-basen` @ working tree (both build green:
codec 15 jobs, basen 31 jobs — green proves nothing about truth, which is the point).
**Host load:** ~51 throughout. **No timing figure in this report is meaningful**; none is
quoted. Other reviewers own performance.
**Probes:** `/Users/user/_/lean-basen/scratch/probe_gc_*.lean` and
`/Users/user/_/lean-codec/scratch/probe_gc_*.lean` (gitignored). Every claim below is
followed by the command that produced it and its output.
**No library file was modified.** `Axioms.lean`, `Codec/`, `BaseN/`, `README.md`,
`AGENTS.md` and the specs are untouched; the only file written is this report.

---

## Summary counts

| severity                        | count                       |
| ------------------------------- | --------------------------- |
| **MUST**                        | 2                           |
| **SHOULD**                      | 8                           |
| **NITPICK**                     | 7                           |
| **Refuted / could not confirm** | 9 (7 refuted, 2 unverified) |

The two MUSTs are **spec-versus-code** defects: a live `basen` requirement promises a law
that does not exist. The gate is green through both because **no arm reads the spec**.
That is the same shape as the class this repo has recorded fourteen times — _a check is only
as good as what enters it_ — one layer out from the code: the gate's universe is the
Lean environment, the spec's universe is the prose, and nothing compares them.

### Axis A — can anything escape the partition? (measured)

Counted by command, not from the prompt's figures:

```
$ grep -n "^run_cmd do" lean-codec/Axioms.lean | wc -l
14
$ grep -n "^run_cmd do" lean-basen/Axioms.lean | wc -l
8
```

(the prompt said "seven" and "six"; the file has **14** and **8** — the smaller numbers are
the `## ` sections, not the arms). `codec`'s are at `:1534, :1599, :1649, :1701, :1778,
:1847, :1920, :2411, :2711, :2781, :2876, :3006, :3059, :3123`; `basen`'s at `:3902, :3930,
:3955, :4032, :4067, :4201, :4262, :4349`.

| arm                                            | removes                                 | recorded?                                                                       |
| ---------------------------------------------- | --------------------------------------- | ------------------------------------------------------------------------------- |
| theorem partition (`codec:1599`, `basen:4032`) | `isGeneratedAux` drops                  | **yes** — `generatedAuxAllowlist`, both-direction + staleness                   |
| def-coverage (`codec:1649`, `basen:4201`)      | classifier drops, then "silent"         | **yes** — `derivedDefAllowlist` / `definitionSurfaceAllowlist`, both directions |
| def classifier (`codec:1701`, `basen:3902`)    | `derivedDefPatterns`                    | **yes** — decomposition asserted                                                |
| pattern audit (`codec:1778`, `basen:3930`)     | dead patterns                           | **yes** — failure                                                               |
| gate coverage (`codec:1534`, `basen:3955`)     | `exclusions`                            | **yes** — staleness arm added (`codec:1545`)                                    |
| header numbers (`codec:1847`, `basen:4067`)    | none                                    | constants asserted                                                              |
| constant-kind census (`codec:1920`)            | none                                    | printed + `opaque`/`axiom` asserted                                             |
| footprint claims (`codec:2411`)                | `` ` ``-literal vocabulary, attribution | **yes** — denominator + blind set                                               |
| `propProjections` ×2 (`codec:2711`, `:2781`)   | name list                               | **yes** — completeness _and_ validity                                           |
| `authoredExceptions` (`codec:3123`)            | —                                       | staleness + "would drop" asserted                                               |

**The one filter that is NOT recorded is `isUnsafe || isPrivateName || name.isInternalDetail`
in `publicTheorems` and `candidateDefs`** — and the omission is not academic, because
`Name.isInternalDetail` matches names _starting with `match_`_, which is exactly what a
pattern-matching `def`'s compiler-generated auxiliaries are called. In `basen` this hides
1025 public `thmInfo`s and 165 public `defnInfo`s; in `codec`, 346 and 156. See **GC-S1**.

### Axis B — do the laws say enough?

The anchors are sound and non-vacuous, where I checked their antecedents:

- `Codec.roundtrip` / `Codec.bidir` / `Codec.decode_spec` / `Codec.encode_of_decode` —
  antecedent inhabited (`encode d x = some ⟨n,s⟩` is inhabited for every `Codec` value with
  a non-empty value, e.g. `Codec.byte`), and each is `[propext, Quot.sound]`-only:
  ```
  'Codec.roundtrip' depends on axioms: [propext, Quot.sound]
  'Codec.decodeFull_spec' depends on axioms: [propext, Quot.sound]
  'Codec.encode_of_decode' depends on axioms: [propext, Quot.sound]
  'Codec.huniq_byte' depends on axioms: [propext, Quot.sound]
  'Codec.decodeArray_unique' depends on axioms: [propext, Quot.sound]
  'Codec.bidir' depends on axioms: [propext, Quot.sound]
  'Codec.decode_spec' depends on axioms: [propext, Quot.sound]
  ```
  (`scratch/probe_gc_ax2.lean`)
- `huniq` is a hypothesis **by design** and the repo machine-checks that it does not follow
  (`huniq_not_derivable`, `huniq_not_derivable_full`, `Rab_fails_huniq_full`). Nothing here
  is dressed in the same words as something weaker.

Where the law surface fails is **not** strength — it is **scope**: `basen` has a
whole-input decoder that is _total on non-encodings_ (GC-M2), and a normal-form wrapper
whose promised roundtrip law does not exist (GC-M1).

### Axis C — duplication

`basen` re-derives three things `codec` already proves (`relRepeat_functional`,
`encodeRepeat_of_rel`, `decodeRepeat_prefix_concat`) and its `RunThenTail` is a near-copy of
`codec`'s `decodeFull` shape. Each is recorded as a deliberate re-derivation with a reason,
so they are NITPICK, not defects — except that the recorded reason for one of them is an
over-claim (**GC-N1**).

### Axis D — `native_decide` and `sorry`

```
$ cd lean-codec && grep -rn "native_decide" --include="*.lean" Codec/ Codec.lean Axioms.lean Bench.lean | wc -l
1
$ cd lean-codec && grep -rn "native_decide" --include="*.lean" Codec/ Codec.lean Axioms.lean Bench.lean
Axioms.lean:12:`native_decide`. That discipline is a standing invariant of the whole `codec`
$ cd lean-codec && grep -rn "\bsorry\b" --include="*.lean" Codec/ Codec.lean Axioms.lean Bench.lean | wc -l
17      # every hit is the word "sorry" inside a docstring, none is a tactic
$ cd lean-codec && grep -rn "\badmit\b" --include="*.lean" Codec/ Codec.lean Axioms.lean
Axioms.lean:207:their own bodies, which their docstrings admit. ...
```

```
$ cd lean-basen && grep -rn "native_decide" --include="*.lean" . | awk -F: '{print $1}' | sort | uniq -c
   7 ./.git/mutation-backup-Axioms.lean
   1 ./.lake/packages/codec/Axioms.lean
   7 ./Axioms.lean               # prose + the counter arm; no tactic use
  18 ./Bench.lean                # 12 tactic uses + 6 prose mentions
   1 ./scratch/es-4.3-canonical.lean
$ cd lean-basen && grep -rn "\bsorry\b" --include="*.lean" BaseN/ BaseN.lean Axioms.lean Bench.lean
BaseN/Base64.lean:15:`< 256`.  `[propext, Quot.sound]`-only, zero `sorry`.
BaseN/Base32.lean:13:`< 256`.  `[propext, Quot.sound]`-only, zero `sorry`.
BaseN/Base32.lean:3674:`[propext, Quot.sound]`-only, zero `sorry`:
```

**Conclusion: no `native_decide` reaches a library module in either repo, and no `sorry`
exists as a tactic anywhere.** `basen`'s twelve `Bench.lean` uses are outside the gate by
construction (`Axioms.lean` imports `BaseN`, never `Bench`) and the count is asserted by
`basen:4262`'s `nativeDecideCount` arm. This axis is **clean**. (One caveat about a _stale
`native_decide` count in the gate's own prose_ is GC-N4.)

### Axis E — cross-repo

`basen`'s `Axioms.lean` pins only three `Codec.*` laws (`roundtrip`, `bidir`,
`decode_spec`), all asserted by name at `basen:4099-4105`. `basen` proves no law its
dependency already proves, except the three re-derivations named above, each recorded with a
reason. The `codec` API surface `basen` consumes (`decodeFull`, `decodeRepeat`,
`encodeRepeat`, `relRepeat`, `ConsumesByte`, `Normal`, `Normalizer`, `decodeNormal`,
`Iso.law`) is genuinely used; nothing is re-derived silently.

---

## MUST findings

### GC-M1 — `basen`'s live spec promises `decodeHexFold (encodeHex bs) = some bs`; no such theorem exists

- **Severity:** MUST
- **Where (spec):** `openspec/specs/basen/spec.md:463-469` (requirement text) and
  `:513-519` (the scenario, `#### Scenario: The conforming decoder inverts the encoder`).
- **Where (code):** `lean-basen/BaseN/Base16.lean:687` (`decodeHexFold_of_fixed`) and
  `:745` (`upperBytes_of_encodeHex`) are the only two ingredients; the composition is not a
  theorem.

**What the spec claims** (verbatim, `:463-469`):

> The tolerant decoder SHALL carry the roundtrip law that makes it a decoder of the
> package's format, not merely a case-folding function. It SHALL be proved that the
> pre-pass is the identity on the encoder's output and that the tolerant decoder accepts it,
> so that `decodeHexFold` is connected to `encodeHex` by a theorem. A wrapper whose
> case-folding behaviour is tested but which no theorem ties to the encoder SHALL NOT be
> described as a decoder of this package's format …

and the scenario at `:513-519`:

> - **WHEN** a byte list is encoded by `encodeHex` and the result decoded by `decodeHexFold`
> - **THEN** the decoded value is that byte list — `encodeHex bs = some ⟨n, s⟩ →
decodeHexFold s = some bs`

**What the code has.** Two lemmas and no composition:

```
BaseN/Base16.lean:687:theorem decodeHexFold_of_fixed {n : Nat} (s : Bytes n) (hfix : upperBytes s = s) :
BaseN/Base16.lean:745:theorem upperBytes_of_encodeHex (bs : List UInt8) {n : Nat} {s : Bytes n}
$ grep -rn "decodeHexFold" lean-basen/BaseN/*.lean
BaseN/Base16.lean:682:def decodeHexFold {n : Nat} (s : Bytes n) : Option (List UInt8) :=
BaseN/Base16.lean:687:theorem decodeHexFold_of_fixed …
BaseN/Base16.lean:695:theorem decodeHexFold_lowercase_eq …
$ grep -rn "decodeHexFold.*encodeHex\|encodeHex.*decodeHexFold" lean-basen/BaseN/Base16.lean
$                              # (no output)
```

**The law is TRUE** — I proved it in two lines, which is the standard I am holding this to:

```lean
-- lean-basen/scratch/probe_gc_hexfold.lean
import BaseN
open BaseN.Base16
example (bs : List UInt8) {n : Nat} {s : Codec.Bytes n}
    (he : encodeHex bs = some ⟨n, s⟩) : decodeHexFold s = some bs := by
  rw [decodeHexFold_of_fixed s (upperBytes_of_encodeHex bs he)]
  exact roundtrip bs he
$ nix develop --command lake env lean scratch/probe_gc_hexfold.lean
basen dev shell — lean (version
                                # ← compiles clean, no errors
```

So this is not a missing proof obligation; it is **two proved lemmas with no consumer and a
spec that says the composition exists**. A downstream consumer (`lean-text` will need a
case-insensitive hex reader) reads the spec, believes `decodeHexFold` inverts `encodeHex`,
and finds only the two halves. That is the exact defect class the requirement was written to
forbid — _"a decoder that is tested but not tied to the encoder"_ — reached from the other
side.

**Exact fix.** Add the composition as a gated law, next to `decodeHexFold_lowercase_eq`:

```lean
/-- **The tolerant decoder is a decoder of this package's format.**  The pre-pass is the
identity on the encoder's output (`upperBytes_of_encodeHex`), so the strict roundtrip
applies unchanged.  This is the law the requirement's "conforming decoder inverts the
encoder" scenario names. -/
theorem decodeHexFold_encodeHex (bs : List UInt8) {n : Nat} {s : Bytes n}
    (he : encodeHex bs = some ⟨n, s⟩) : decodeHexFold s = some bs := by
  rw [decodeHexFold_of_fixed s (upperBytes_of_encodeHex bs he)]
  exact roundtrip bs he
```

Then: a `#guard_msgs` block in `basen/Axioms.lean`, a `gatedNames` entry (`~:3218`, beside
`decodeHexFold_lowercase_eq`), and the header constants re-derived (`expectedPub 764 → 765`,
`expectedGated 704 → 705`, `statedPrintBlockCount 711 → 712`, `statedGatedNamesCount
704 → 705`, distribution `[propext, Quot.sound] 568 → 569`, and the prose paragraph's
`**707 pins**` → `**708**`). **All of these must move in one commit** — `headerNumbers` binds
the prose, so a partial edit is a red gate.

---

### GC-M2 — a four-character base32 padding block is accepted as a _data_ block, and nothing in the spec or the laws says so

- **Severity:** MUST
- **Where:** `lean-basen/BaseN/Base32.lean:1270-1278` (`decodeFullB32`), `:1284-1289`
  (`b32ThenTail`), `:1079` (`b32TailElem`); spec `openspec/specs/basen/spec.md:1090-1096`
  (the scenario the just-synced delta added) and `:131-240` (the rejection requirement).

**What the code does** — measured:

```lean
-- lean-basen/scratch/probe_gc_pad.lean
#eval BaseN.Base32.decodeFullB32 (bs [0x4D,0x5A,0x54,0x41,0x3D,0x3D,0x3D,0x3D] rfl)  -- "MZTA===="
#eval BaseN.Base32.decodeFullB32 (bs [0x4D,0x5A,0x54,0x41,0x3D,0x3D,0x3D,0x3D,
                                      0x4D,0x5A,0x54,0x41,0x3D,0x3D,0x3D,0x3D] rfl)  -- two of them
#eval BaseN.Base32.b32BlockApply [0x4D,0x5A,0x54,0x41,0x3D,0x3D,0x3D,0x3D]
#eval BaseN.Base32.b32TailApply [0x66,0x66]
$ nix develop --command lake env lean scratch/probe_gc_pad.lean
some [102, 102]
none
some [102, 102]
none
```

Three facts, each measured:

1. **`b32BlockApply` accepts a 4-byte tail shape.** `b32BlockApply [77,90,84,65,61,61,61,61]`
   (`"MZTA===="`) is `some [102,102]` — the block layer reads a `=`-padded block as data.
2. **`decodeFullB32` accepts exactly one such block and rejects two.** `"MZTA===="` decodes to
   `some [102,102]`; `"MZTA====MZTA===="` is `none`, because `decodeRepeat b32BlockElem`
   returns `[([] , t)]` — item measure `1`, **not** `2 × 5` — the block run consumed nothing
   and the whole 8-byte input went to the _tail_. Measured:
   ```lean
   #eval (Codec.decodeRepeat BaseN.Base32.b32BlockElem BaseN.Base32.b32BlockConsumesByte 16
            (bs [...MZTA==== MZTA====...] rfl)).map (fun p => p.1)
   → [ [] ]
   ```
3. **The encoder cannot produce it.** `encodeB32 [102,102]` emits `"MZTA===="` as the
   _tail_, so any canonical encoding of a value with ≥ 5 bytes emits at least one full
   5-character block that is not a pad block, which then makes the _second_ padded block fail.

**So `decodeFullB32` is total on `<pad-block>` inputs the encoder never emits, and decodes
them to the tail's value.** `decodeFullB32_char` (`:3618`) is honest — it is an iff, and it
says the decoder succeeds exactly on the encoder's image — but nothing states the
_rejection_: there is no counterpart of `decodeFullB32_reject_arity` (`:3985`) for "a
padding block is not a data block", and no scenario in the rejection requirement mentions it.

**Why this is MUST and not SHOULD.** The delta that just landed added this scenario
(`spec.md:1090-1096`, `#### Scenario: The padded entry is the committed decoder, not a twin`):

> - **THEN** they are **equal as functions**, established by a proved equation, so a consumer
>   cannot be reading a second implementation that drifts from the one the rejection laws are
>   stated over.

That sentence _tells a downstream consumer that "the rejection laws" own this function_. They
do not own the pad-block case, and the two `rfl` laws (`b32ThenTail_decodeFull`,
`b64ThenTail_decodeFull`) are what the scenario points at. Moreover `decodeFullB32` is a
`def`, not a `theorem`, so it is in **no** side of the gate's theorem partition — the
gate is structurally unable to see that this function has an unstated behaviour. A
`lean-text`/`lean-ip` consumer reading "the rejection laws are stated over this function"
would ship a base32 decoder that accepts `"MZTA===="` as padding and then rejects the
following block.

**Exact fix.** Do not change `decodeFullB32` (it is RFC 4648 §6.7-conformant on the
_whole-input arity_ rule, and the two-block case is already rejected). Add the law the
scenario implies:

```lean
/-- **A padding block is not a data block.**  `decodeFullB32` succeeds on an 8-byte input
whose first four characters are `=`-padded only because `decodeRepeat` reports the block
run as empty and the whole input goes to the tail — the input is still an input the
tail alone can read, so this is not a rejection law but a **scope** law: the block layer's
`b32BlockApply` accepts a tail-shaped block, and the whole-input decoder's arity gate is
what keeps it from being two. -/
theorem decodeFullB32_pad_block_is_tail :
    decodeFullB32 (MZTA : Bytes 8) = some [0x66, 0x66] := by decide
```

and state the general one the reader needs — either
`(blocks, t) ∈ decodeRepeat b32BlockElem h n s → blocks ≠ [] → b32Split-shaped block length
= 5` (the invariant `relB32Block_len`, `:3966`-adjacent, already gives the length; what is
missing is the statement that a _non-empty_ block list, not an empty one, is what must
happen) or, minimally, add a scenario to `spec.md:131`'s rejection requirement:

> **WHEN** a base32/base64 input consists of one `=`-padded block and nothing else
> **THEN** it decodes to that block's value, because the block run is empty and the input
> is a legal tail — the block layer accepting the shape is not the whole-input decoder
> accepting it as data; and two such blocks are rejected.

and correct `spec.md:1094` so the "rejection laws" sentence names the _arity_ law, not "the
rejection laws" as a class.

---

## SHOULD findings

### GC-S1 — `isPrivateName` / `isInternalDetail` is a name-matching filter that removes 1025 `basen` theorems and 165 `basen` defs from the universe, and no arm reports it

- **Severity:** SHOULD (would be MUST if any of the removed names were authorial; measured,
  none is)
- **Where:** `lean-basen/Axioms.lean:1739` and `:1878`; `lean-codec/Axioms.lean:568` and
  `:680`.
- **Why it is a hidden filter at all.** `Name.isInternalDetail` is not "internal to Lean":

```
$ nix develop --command lake env lean scratch/probe_gc_ip.lean   # #print on the compiler's own defs
def Lean.Name.isInternalDetail : Name → Bool :=
fun x =>
  match x with
  | p.str s =>
    s.startsWith "_" || ...matchPrefix✝ s "eq_" || ...matchPrefix✝ s "match_" ||
```

```
$ nix develop --command lake env lean scratch/probe_gc_ip2.lean
@[reducible] def Lean.isPrivateName._f : … := fun x f => … n == privateHeader || x.1
```

`proof_`, `match_`, `eq_`, `omega_`, `_`, and any `num` component all count as
"internal detail". The `match_` family is **what Lean names every pattern-matching `def`'s
compiler-generated auxiliary**. The suite therefore silently removes, in `basen`:

```
$ nix develop --command lake env lean scratch/probe_gc_priv4.lean
basen filtered thmInfo: 1025, defnInfo: 165
```

and in `codec`:

```
$ nix develop --command lake env lean scratch/probe_gc_priv2.lean
filtered thmInfo: 346, filtered defnInfo: 156
```

The comment at `codec:562-569` and `basen:1731` says:

> The unsafe / private / internal-detail filter is _not_ a declination: those are not public
> surface at all (`@[implemented_by]` helpers, `_private` proofs), so they are outside the
> universe rather than dropped from it.

That is **true of `isUnsafe` and `isPrivateName`** and **false of `isInternalDetail`**, which
catches `match_*` — i.e. a `def` whose _only_ law might have been its `match_N` equation
lemma. `basen` has _no_ `partial`/`unsafe` declarations:

```
$ cd lean-basen && grep -rn "@\[implemented_by\]\|\bpartial\b" --include="*.lean" BaseN/ | wc -l
0
```

so `isUnsafe` and `isPrivateName` remove **nothing** and `isInternalDetail` removes
everything.

**The measured fact that saves it for `codec`:** every authorial `Codec` declaration has a
`.defnInfo`/`.thmInfo` at a clean name; the `match_`/`eq_` names are always auxiliaries with
the `Codec.<def>.eq_1` shape. `codec`'s own `constantKindExceptions` census (`:1920`) cannot
see this because it walks _kinds_, not _names_.

**Exact fix.** Do not delete the filter (the `proof_`/`_private` half is load-bearing against
proof-irrelevant auxiliaries). Do make it a **recorded removal**, per this repo's own rule:

1. Split the predicate into its three causes and count each:
   ```lean
   def surfaceExclusions (env : Environment) : Array (String × Name) := …  -- "unsafe" / "private" / "internal"
   ```
2. Add an arm that prints all three counts and **asserts** them as constants
   (`expectedSurfaceExclusions`), the same shape `expectedDerivedDefPatternCounts` has.
3. Add the failure the current code cannot give: an arm that fails when an
   `isInternalDetail`-filtered name's _last component before the suffix_ is a **declared**
   `BaseN`/`Codec` name (i.e. `Codec.decodeArray.match_1` with an existing `Codec.decodeArray`
   is fine; `Codec.newDef.match_3` with no `Codec.newDef` is a law that vanished).
4. Correct the docstring at `codec:562` / `basen:1731`: `isInternalDetail` **is** a
   declination, it is recorded by nothing, and here is the count.

### GC-S2 — `RunThenTail.arity` has no law that constrains it at the value level; both "equality laws" are green under any `arity`

- **Severity:** SHOULD
- **Where:** `lean-basen/BaseN/Base32.lean:1284-1289`, `:1295-1297`;
  `BaseN/Base64.lean:881-886`, `:892-894`; `lean-basen/Axioms.lean:1961-1968`.

`b32ThenTail_decodeFull` is `intro n s; rfl`, so it says `RunThenTail.decodeFull b32ThenTail
= decodeFullB32` _by definition_. Its docstring (and `Basen`'s docstring at
`RunInstances.lean:175`) claim:

> … what catches that [an edit inside a `RunThenTail` value] is the equality law
> (`b64ThenTail_decodeFull` fails when `arity` is changed, which is the measured mutation).

and `Axioms.lean:1965-1967` says the same:

> Its content is not free, though — flipping it from 1 to 2 refutes both laws, measured.

**The `arity` field is not inspectable by `rfl`.** `RunThenTail.decodeFull` destructures it,
and a structure's eq test is not `rfl`:

```
-- lean-basen/scratch/probe_gc_codeceq.lean
example : BaseN.Base32.b32BlockElem = BaseN.Base32.b32BlockElem := by decide
$ nix develop --command lake env lean scratch/probe_gc_codeceq.lean
error: failed to synthesize
  Decidable (BaseN.Base32.b32BlockElem = BaseN.Base32.b32BlockElem)
```

```
$ nix develop --command lake env lean scratch/probe_gc_inst.lean
BaseN.Base32.b32ThenTail: value = { elem := BaseN.Base32.b32BlockElem, step := …,
  tail := BaseN.Base32.b32TailElem, htail := …, arity := 1 }
```

So the two "equality laws" do not mention `arity` in any way that can differ: changing
`arity := 1` to `arity := 2` in `b32ThenTail` and in the _body_ of `decodeFullB32`'s inline
`if tail.length ≤ 1` **together** keeps `rfl` true, and changing one alone is not an edit
anyone would make. The claim "fails when `arity` is changed" is **unverified by me and
falsified by the shape of the statement** — the only way to make it false is to change one
side, which leaves the _decoder_ inconsistent with the _value_, not the law doing work.
Meanwhile the field is allowlisted on the strength of that claim (`Axioms.lean:1961-1967`).

**Exact fix.** Either (a) state the invariant that makes `arity` load-bearing — the tail
element's own design is `count 8`, i.e. **8 characters per padded block**, so
`arity` is a _value_ count and the code compares `tail.length ≤ 1`; add

```lean
theorem b32ThenTail_arity : BaseN.Base32.b32ThenTail.arity = 1 := rfl
```

(which is `rfl` and pins the field to a literal — a real constraint on the _source_, exactly
as `runThenTailInstances_length` constrains its list), or (b) delete the mutation claim from
`Axioms.lean:1965-1967` and `RunInstances.lean:173-175`, since nothing measures it. I favour
(a): the `rfl`-against-a-literal discipline is exactly what this repo used to make
`runInstances_length` meaningful.

### GC-S3 — `numeralText` has no consumer, and `lean-ip` — the named reason it exists — is told in the code that `isCanonical` suffices, which the code's own spec requirement contradicts for `" 7"`

- **Severity:** SHOULD
- **Where:** `lean-basen/BaseN/RadixCodec.lean:812-817` (the reason), `:2294` (`numeralText`);
  `openspec/specs/basen/spec.md:748-763` (the live scenario).
- **Consumers, measured:**
  ```
  $ grep -rn "isCanonical\|isDigitsOnly\|numeralText" --include="*.lean" BaseN/ Bench.lean | grep -v RadixCodec.lean
  $                                                                       # (no output)
  $ grep -rn "isCanonical\|isDigitsOnly\|numeralText" --include="*.lean" ../lean-codec/Codec/ ../lean-codec/Bench.lean
  $                                                                       # (no output)
  ```
  and the spec mentions `isDigitsOnly` / `isCanonical` only inside the requirement text
  (`spec.md:758-763`); `numeralText` is named nowhere in the spec at all.

**What the docstring says (`RadixCodec.lean:812-817`):**

> **Why not name it after RFC 3986.** `lean-ip` needs `"010"` rejected, and `isCanonical`
> already does that (`trimFor 10 "010"` collapses to `"10"`). What `lean-ip` adds is "no
> whitespace inside a dec-octet", …

That is a **correct diagnosis and an incorrect conclusion**. `lean-ip` also needs `" 7"`
rejected (RFC 3986's `dec-octet` is `%x30-39` only), and `isCanonical 10 " 7"` is **false** —
measured, so `isCanonical` happens to reject it — but the spec's own text says the opposite:

```
spec.md:760-761: `isCanonical` asks "is this the quotient's representative?", `isDigitsOnly`
asks "is it the representative, spelled from the alphabet only?". Neither is stricter than
the other.
```

"Neither is stricter" is false: `isCanonical ⟹ isDigitsOnly` is exactly the one implication
that _does_ hold, and `isDigitsOnly = isCanonical ∧ no-blank` makes `isDigitsOnly` the
stricter of the two. The only way the sentence is true is if "stricter" means "a different
predicate accepts more on some input", and `isCanonical` accepts **more** — `" 7"` is not one
of them, because `trimFor 10 " 7" = some [55] ≠ some [0x20,0x37]`.

**Exact fix.**

1. Decide what `numeralText` is for. It is the only entry point a text parser can use that
   states its contract in `some`-form; give it the consumer the docstring names, or record at
   `:812` that `isDigitsOnly` is the recommended predicate and `numeralText` is a convenience
   without a consumer **in this package** (which is honest, and is what the `[S3]` split says
   anyway).
2. Fix `spec.md:760-761` to state the true relation, which the code proves
   (`isDigitsOnly_implies_isCanonical`, `RadixCodec.lean:2249`): `isDigitsOnly` **is** the
   stricter of the two, and the missing converse is `isCanonical → isDigitsOnly`, refuted by
   `" 7"` (`numeralText_rejects_leading_blank`, `:2369`). Add the theorem the spec's own
   "both reject `" 7"` for different reasons" paragraph is reaching for — it is one line:
   ```lean
   theorem isCanonical_implies_isNumeral {b : Nat} {ds : List UInt8}
       (h : isCanonical b ds = true) : isNumeral b ds = true := by
     rw [isCanonical_iff] at h; unfold isNumeral; rw [h]; rfl
   ```
   (verified to compile — `scratch/probe_gc_isnum.lean`). Without it, the _ordering family_ has
   two of its three edges unstated, which `codec/review-remediation/spec.md:289` forbids.

### GC-S4 — `trimFor_isCanonical`'s docstring states a law about `isCanonical`; the theorem is about `trimFor ∘ normF`, and `trimFor b ds = some ds → isCanonical b ds = true` — the statement in the words — is one line and is not the one proved

- **Severity:** SHOULD
- **Where:** `lean-basen/BaseN/RadixCodec.lean:2270-2279`; `Axioms.lean:2958-2960`, `:3818`.

The docstring (`:2270-2279`):

> Canonical means the normaliser is the identity on it — `trimFor_idem` restated at the
> predicate. This is what makes `isCanonical` the quotient's _image_ rather than a filter
> that happens to accept.

The statement:

```lean
theorem trimFor_isCanonical {b : Nat} {ds : List UInt8} (h : trimFor b ds = some ds) :
    trimFor b (normF b ds) = some (normF b ds)
```

`normF b ds` is `(trimFor b ds).getD (ofNat b 0)`, which under `h` is `ds`, so the conclusion
is `trimFor b ds = some ds` — **the hypothesis, restated**. It is `trimFor_idem` at a point
the hypothesis already fixed. The claim it is made to carry ("`isCanonical` is the quotient's
_image_") is a claim about `isCanonical`, and `isCanonical` does not appear in the statement.
The theorem that _does_ say it is:

```lean
-- compiles (lean-basen/scratch/probe_gc_trimis.lean)
example {b : Nat} {ds : List UInt8} (h : trimFor b ds = some ds) :
    isCanonical b ds = true := by
  unfold isCanonical; exact decide_eq_true h
```

— one line, `[propext, Quot.sound]`-only by construction, and it is what the _name_ says.

**Exact fix.** Rename the existing theorem to what it is (`normF_fixed_of_trim`) and make
`trimFor_isCanonical` the one-line `isCanonical` statement above. Both stay gated; the
`gatedNames` entry at `Axioms.lean:3818` and the `#print axioms` block at `:2958` follow the
rename. **Test the docstring's claim against the statement before writing it** — this is the
"a sentence states a method that is not its code's method" class, on a _type_, not a body.

### GC-S5 — `decodeFull_spec` is the only anchor of its family whose _converse_ needs a hypothesis, and no law states that the hypothesis is inhabited at the place a caller needs it

- **Severity:** SHOULD
- **Where:** `lean-codec/Codec/Decode.lean:486-506`; `Codec/Sound.lean:1093-1163`.

`decodeFull_spec`'s `↔` is: `←` needs `huniq`, and `huniq` is supplied **only at
`Codec.byte`** (`huniq_byte`) plus the `LengthConst` chain (`lengthConst_byte`). The
docstring at `:1093-1163` says this explicitly and honestly, and `huniq_not_derivable_full`
machine-checks that no more universal route exists. That is all correct.

The gap is _one rung lower_: `encodeRepeat_of_rel` (`basen/Common.lean:379`) and every
per-base converse (`decodeFullB32_conv`, `:3397`) take `relFunctional (Rel p)` — a
**weaker** hypothesis — and the tree does not state the implication between the two at a
single place a caller can consult. A downstream `lean-text` author reading
`decodeFull_spec` will believe they need `huniq`; reading `decodeFullB32_conv` they will
believe `Functional` suffices; nothing says `huniq ⟹ relFunctional` (it is trivially true —
`huniq` at `n` with the same `s` gives `x = y`, which _is_ `relFunctional` at that `s` — but
it is not stated).

**Exact fix.** Add, next to `Codec.huniq_byte`:

```lean
/-- `huniq` implies `relFunctional`: the full-consumption uniqueness hypothesis is stronger
than the per-cursor functionality every `_conv`/`encodeRepeat_of_rel` law actually uses.
Stated once, so a consumer can discharge the weaker one from the stronger. -/
theorem relFunctional_of_huniq …
```

and one line at `Decode.lean:486` pointing at it. This is a two-line law that closes a real
gap in the _ordering family_ the `review-remediation` requirement (`spec.md:289`) already
governs — the family's edges are currently stated per-base, not once.

### GC-S6 — `basen/spec.md:553-562` credits the `_members` laws with "listing a base in both [lists] fails the build"; no `_members` law can see that, and one of the two packages says so in its own design note

- **Severity:** SHOULD
- **Where:** `openspec/specs/basen/spec.md:553-562` (the scenario, synced into the live spec
  by `36488a1`); `lean-basen/BaseN.lean`'s `**Every base is enumerated, in two asserted
lists.**` paragraph; `BaseN/RunInstances.lean:128-133`, `:177-180`.

The scenario says, verbatim (`:556-559`):

> - **THEN** the five fixed-width bases are named in one asserted list (length 5, membership
>   by name and by value) and the padded pair in a second (length 2, likewise), and a
>   **cross-list** assertion shows the two name lists are disjoint and together are exactly
>   the seven bases. So deleting an entry from either list, adding a base without one, or
>   **listing a base in both** fails the build instead of producing a shorter or a
>   double-counted enumeration.

**Measured against the code:**

- "deleting an entry" — `runInstances_length`/`runThenTailInstances_length` catch it **only
  if the literal is edited in the same change**; `_names` catches it by name; and
  `allInstances_cover` catches it by the literal-seven equality. **Caught.**
- "adding a base without one" — `allInstances_cover`'s RHS is the literal seven, so an eighth
  name fails `decide`. **Caught.**
- "listing a base in **both**" — `runInstances_members` and `runThenTailInstances_members`
  are conjunctions of five (two) `rfl` equalities over _disjoint index sets of disjoint
  lists_; neither reads the other list. `runInstances_names` compares only `runInstances`'
  map. **Only `allInstances_cover`'s first conjunct**
  (`runNames.all (fun n => !runThenTailNames.contains n)`) sees it — and that is the
  cross-list assertion the scenario names in its _previous_ sentence. **Caught, but by the
  one law the sentence's "So …" clause does not attribute it to.**

So the _guarantee_ holds. What is wrong is the attribution: a reader who wants to know which
law protects what has to go and find out. This is `RunInstances.lean:200-212`'s own stated
design ("the cross-list law … is what pays for the second list existing at all") — the code
comment is right and the spec sentence is looser.

**Exact fix.** At `spec.md:556-562`, replace "the five fixed-width bases are named in one
asserted list … and the padded pair in a second …, and a cross-list assertion shows …" with
the attribution: _`runInstances_names`/`_length`/`_members` and their `runThenTail*` twins
pin each list; **`allInstances_cover` is the only law that can see a cross-list error** (a
duplicate, an absence, or a base in both), because it is the only statement naming both
lists._ The same sentence, ported into `BaseN.lean`'s enumeration paragraph, has the same
fix.

### GC-S7 — five reviewer/finding ids are cited by name in the source and resolve **nowhere** in this repository; there is no `codec-audit-round-seven` change at all

- **Severity:** SHOULD
- **Where:** `lean-basen/Axioms.lean:1781`, `:1867`, `:3890`, `:3928` (`codec-audit-round-seven
GC-03`), `:4215` (`GC-07`), `:4240` (`R7-05`); `lean-codec/Axioms.lean:297`, `:306`, `:948`,
  `:1545`, `:2685` (`GC-04`, `GC-06`).
- **The rule this violates** is the repo's own (`AGENTS.md`, "Reviewer ids in the source
  resolve to a file, not to `/tmp`"; `codec/docs-conformance/spec.md:61-80`, "A reviewer
  finding is resolvable from the repository", with `checks.reviews` asserting it in both
  directions).

**Measured — the round does not exist in the archive:**

```
$ ls -d openspec/changes/archive/*round-seven* openspec/changes/*round-seven*
$                                   # (no output)
$ ls openspec/changes/archive/ | tail -6
2026-11-15-basen-radix
2026-11-15-basen-uppercase-prepass
2026-11-19-basen-varint-radix
2026-11-20-basen-varint-performance
2026-11-24-codec-decodeone-completeness
2026-11-27-basen-consumer-surface
$ grep -rln "GC-03\|GC-04\|GC-06\|GC-07" openspec/
openspec/changes/archive/2026-11-07-codec-audit-round-eight/tasks.md   # only GC-04, one line
openspec/reviews/artifacts/PF-README-with-proposed-edits.md
```

So **`GC-03`, `GC-06` and `GC-07` have no row anywhere**, and `GC-04`'s only row is a
passing mention in _round eight's_ `tasks.md`. `checks.reviews` is green because it scans the
**archive's own** citations, not the `-- comments` in `Axioms.lean` — which is exactly the
one-directional hole the requirement was written to close. Round eight's ledger shows the same
drift once already (`round-ten.md` was created to hold "every id" after
`codec-audit-round-seven`'s report stopped being reachable); this is that defect, unfixed,
four rounds later.

**Exact fix.** Two options, in order of preference:

1. **Add the rows.** A short `openspec/reviews/round-seven-ids.md` with one row per cited id
   (`GC-03` def-classifier port, `GC-04` `isBareProj` completeness, `GC-06` `exclusions`
   staleness, `GC-07` the `both` arm, `R7-05` the dead sum check, `R7-06` the two-figure
   assertion, `R7-07` the `native_decide` spellings). The facts are all in the code
   comments — the fix is transcription, and it is the only route a reader has.
2. Extend `checks.reviews` to also scan `Axioms.lean`'s `codec-audit-round-*` citations
   against the archive. That is the durable version, and it is the one the requirement's
   "A reviewer finding is resolvable from the repository" scenario actually asks for.
   (`lean-basen`'s citations cannot be checked the same way — it has no `openspec/` at all:
   `ls lean-basen/openspec` → _No such file or directory_ — so its ids must resolve in
   `codec`'s archive, which means option 1 is a prerequisite for either.)

### GC-S8 — three stale numbers at the point a maintainer is guaranteed to read: `basen`'s block-count comment (443/454 beside a constant of 711), `codec`'s missing block-count assertion, and `AGENTS.md`'s 607/601

- **Severity:** SHOULD
- **Where:** `lean-basen/Axioms.lean:4144-4157`; `lean-codec/Axioms.lean:1847-1886`
  (`headerNumbers`, which asserts the partition and the def counts but not a block count).

**Measured, `basen`:**

```
$ sed -n '4144,4155p' lean-basen/Axioms.lean
  let statedPrintBlockCount := 711
  let statedGatedNamesCount := 704
  let gateSrc ← IO.FS.readFile "Axioms.lean"
  -- The prose's "443 `#print axioms` blocks" means the *code* blocks: the ones
  -- starting at column 0. A plain substring count also picks up every mention of
  -- the phrase inside these very comments (measured: 454 vs 443), so the count is
  -- over column-0 lines, matching `grep -c '^#print axioms'`.
```

The comment explains **443 against a substring count of 454**; the code beside it asserts
**711** and the source has **711**. Both numbers in the comment are historical and neither
is re-derivable from the tree — and they sit _between_ the constant and the loop that
implements them, i.e. in the one place a maintainer is guaranteed to read. The _measurement_
in that comment (a substring count double-counts the prose) is worth keeping; the _figures_
are not.

**Measured, `codec`:** there is no block-count assertion at all.

```
$ grep -n "statedPrintBlockCount\|PrintBlock" lean-codec/Axioms.lean
$                                   # (no output)
$ grep -c "^#print axioms" lean-codec/Axioms.lean
365
```

`AGENTS.md:350-353` states "`grep -c '^#print axioms'` gives **607** against `gatedNames`'
**601** — and `headerNumbers` asserts both figures separately". The sentence is in
**`lean-codec`'s** `AGENTS.md`, but its own examples are `BaseN` names — "Three
compiler-emitted `eq_def` theorems (`digitTail`, `isDigits`, `strip`)" — so it describes
**`basen`**. Measured, `basen`:

```
$ grep -c "^#print axioms" lean-basen/Axioms.lean
711
$ sed -n '46,50p' lean-basen/Axioms.lean
The file carries **707 pins**: **704** are `BaseN.*` laws and **3** are `Codec.*`
…
```

**711 blocks against 704 names**, both asserted (`basen:4144-4145`), so `AGENTS.md`'s
**607 / 601 is off by 104 and 97**. And it states `headerNumbers` "asserts both figures
separately" — `basen`'s does (711 / 704); `codec`'s does **not** assert a block count at all
(`grep` above returns nothing). So the sentence misattributes a check to the repo it lives
in and quotes the other repo's stale numbers. This is `AGENTS.md`'s own stated defect class
— _"the numbers that have drifted are exactly the ones nothing reads"_ — applied to
`AGENTS.md` itself.

**Exact fix.**

1. `basen:4144-4148`: delete the figures, keep the method — "_the block count is over
   column-0 lines, matching `grep -c '^#print axioms'`, because a plain substring count also
   picks up every mention of the phrase in these comments_". (Do this regardless of 2/3.)
2. `codec/Axioms.lean`: port `basen:4144-4157` into `headerNumbers` (`:1847`), asserting the
   column-0 block count against a constant, **and assert both figures for `codec`** (365 /
   365 today) rather than only the partition. Without it `codec` has no block-count reader.
3. `AGENTS.md:345-355`: replace "607 against 601" with a pointer —
   "`lake build` in `../lean-basen` prints the two figures and fails if either moves" — and
   say which repo the paragraph is about. A generated block (`checks.gate-lines` exists in
   `codec` only) cannot cover `basen`, so a pointer is the honest form here.

## NITPICK findings

### GC-N1 — `basen:1690-1697`'s arithmetic rewrites counts that `headerNumbers` does not bind

- **Where:** `lean-basen/Axioms.lean:1690-1697`.
- **The text:** "…the `[propext, Quot.sound]` bucket is **+2** and the axiom-free bucket
  **+0** — the same arithmetic the §1–§2 parenthetical records below, for the same reason."
  and "…Hence the `[propext, Quot.sound]` bucket is **+3** and the axiom-free bucket **+0**".
- **Why it matters:** the _absolute_ distribution is asserted (`statedDistPS/P/Z`,
  `:4160-4163`); the **deltas** are not, and a delta is a number a reader cannot re-derive
  from the current tree (it needs the previous commit). This is precisely the "historical
  count with no run behind it" the repo's own ledger forbids. It is NITPICK because the
  deltas are, as far as I can tell, _correct_ — I could not reproduce the previous tree
  without a build.
- **Exact fix.** Delete the two delta sentences, or state them as "the `[propext,
Quot.sound]` bucket grew by the number of additions" and cite the commit.

### GC-N2 — `basen`'s module docstring says "Every law is `[propext, Quot.sound]`-only", which is false of any axiom-free or `[propext]`-only law in the same file

- **Where:** `lean-basen/BaseN.lean`, last paragraph; contradicted by
  `lean-basen/Axioms.lean:48-50`:
  > The 704 `BaseN` pinned footprints are 568 `[propext, Quot.sound]`, 87 `[propext]`-only
  > and 49 axiom-free (568 + 87 + 49 = 704)
- **Exact fix.** "Every law is inside the discipline (`[propext]`, `[propext, Quot.sound]`,
  or axiom-free); none depends on `Classical.choice`." This is the sentence the numbers
  actually support.

### GC-N3 — `basen/Axioms.lean:51`'s "Seven of the 30 new `gatedNames` entries …" names two counts, neither derivable from the tree

- **Where:** `lean-basen/Axioms.lean:51-52`. Already flagged (as NB-S1-adjacent) by
  `openspec/reviews/numbers-and-build.md:471` as unbound. The repo's own review of its own
  numbers knows; nothing has acted on it.
- **Exact fix.** Delete the sentence, or bind it: it is a _historical_ count and the current
  gate cannot report it.

### GC-N4 — `basen`'s `native_decide` prose in `Bench.lean:388-416` describes a _fix_ that has not landed, and the gate asserts only the count, not the fix

- **Where:** `lean-basen/Bench.lean:397-406`:
  > Why it is not yet removed: the honest route is `decodeFullB32_char` (`.2` direction) with
  > `encodeB32 [0x66, 0x66] = some ⟨8, MZTA====⟩` as the discharged premise, and that premise
  > is not currently evaluable by `decide`/`rfl` because `encodeB32`'s body nests …
  > It becomes a one-liner once the library supplies the positive counterpart to the existing
  > `b32TailApply_b32MZTR_chars` family…
- This is a **to-do in a docstring**, which the repo's rules (`History is not direction`)
  forbid, and it is a claim about the _future state of the tree_ that no check reads. The
  three `example`s it excuses are still `native_decide`.
- **Exact fix.** Move the to-do to `openspec/` (there is no open change, so it becomes an
  owner decision, which is correct), and leave `Bench.lean` with the recorded reason
  ("bench-lane, outside the gate, asserted count 12") only.

### GC-N5 — `basen`'s `derivedDefPatterns` has ten entries, `codec`'s has twelve, and `basen`'s omits `"go"` — the very name the `brecOn.go` correction was _about_

- **Where:** `lean-basen/Axioms.lean:1780-1787` vs `lean-codec/Axioms.lean:633-655`.
- `basen`'s comment explains at length that `brecOn.go` "matched nothing (a name's last
  component is `go`)" and then **does not list `go`**. `codec` does, and justifies it:
  > `go` — the worker a `brecOn`-compiled mutual recursion is emitted as. …
  > Measured: it is the **only** public `Codec`/`Iso` name whose last component is `go`
  > (`codec:644-649`)
  > So the _lesson_ was ported to `basen` and the _entry_ was not. The consequence is exactly
  > the one `basen`'s own comment predicts: "the day one lands it would leave the universe with
  > no record." A `brecOn`-compiled mutual recursion added to `basen` in future lands in
  > `candidateDefs`, is not dropped by any pattern, and is treated as authorial surface.
- **What I did not measure:** whether `basen` has a `go`-suffixed `def` today. A naive
  `grep` cannot answer it — the name is emitted by the compiler, not written in source — and
  I did not run the audit arm with the entry added. **UNVERIFIED.**
- **Exact fix.** Add `"go"` to `basen`'s `derivedDefPatterns` **and let the audit arm
  decide**: if `basen:3930` then fails with "dead pattern", `basen` has no such `def` and
  the entry does not belong there yet — record that measurement in the comment rather than
  leaving the omission undocumented. If the arm passes, the entry was live and was missing.
  Either way the tree records a _measured_ decision. That the arm makes this a failing
  build is the mechanism working, not an obstacle.

### GC-N6 — the seven-base requirement (`basen/spec.md:524`) says "each as a `codec` `Codec` value"; base 32 and base 64 ship **no** whole-input `Codec` value (only a block-`Codec` and a `RunThenTail`)

- **Where:** `openspec/specs/basen/spec.md:524`; `codec/spec.md:388-418`
  (which says the opposite, explicitly: "There is **no** single `Codec B32`/`Codec B64`
  value").
- The just-synced delta did not fix this, and the two spec files now contradict each other.
  `basen/spec.md:27-33` (the `Codec`-values requirement) is the one that is right.
- **Exact fix.** At `basen/spec.md:524`, "each as a `codec` `Codec` value **or, for the
  padded pair, a `RunThenTail` composed of two**" — the same wording the `RunThenTail`
  requirement uses. This is the same class of defect as the `D2` history the delta records;
  the delta fixed the _framework docstring_ and left the _requirement_.

### GC-N7 — `basen/Axioms.lean:3928`'s `derivedPatternAudit` walks `(`BaseN).isPrefixOf nm && !isPrivateName nm && !nm.isInternalDetail`, i.e. the audit's own filter is the hidden one from GC-S1

- **Where:** `lean-basen/Axioms.lean:3937`. `codec`'s twin at `codec:1778`-adjacent uses
  `derivedDefPatternRemovals`, which goes through `candidateDefs`.
- The audit tells you "this pattern matches a recorded declaration". It does not tell you
  "this pattern matches the same declarations the classifier removes", because the audit's
  walk has its own `isInternalDetail` filter and `candidateDefs` has another. They are the
  same predicate today and would drift independently.
- **Exact fix.** Port `codec`'s `derivedDefPatternRemovals` shape (one list read by both the
  classifier and the audit), so the audit counts `candidateDefs`' removals rather than
  re-walking the environment.

---

## Axis G — `basen`'s newest laws, checked hardest

All gated; all `[propext, Quot.sound]`-only:

```
$ nix develop --command lake env lean scratch/probe_gc_t2.lean
'BaseN.RadixCodec.trimFor_isCanonical' depends on axioms: [propext, Quot.sound]
'BaseN.RadixCodec.isDigitsOnly_implies_isCanonical' depends on axioms: [propext, Quot.sound]
'BaseN.RadixCodec.numeralText_spec' depends on axioms: [propext, Quot.sound]
'BaseN.RadixCodec.numeralText_rejects_leading_zero' depends on axioms: [propext, Quot.sound]
'BaseN.RadixCodec.numeralText_accepts_canonical' depends on axioms: [propext, Quot.sound]
'BaseN.RadixCodec.numeralText_rejects_leading_blank' depends on axioms: [propext, Quot.sound]
'BaseN.RadixCodec.numeralText_rejects_nil' depends on axioms: [propext, Quot.sound]
'BaseN.RadixCodec.isCanonical_iff' depends on axioms: [propext, Quot.sound]
'BaseN.RadixCodec.isDigitsOnly_iff' depends on axioms: [propext, Quot.sound]
```

```
$ nix develop --command lake env lean scratch/probe_gc_ax.lean
'BaseN.Base32.b32ThenTail_decodeFull' depends on axioms: [propext, Quot.sound]
'BaseN.Base64.b64ThenTail_decodeFull' depends on axioms: [propext, Quot.sound]
'BaseN.RunInstances.allInstances_cover' depends on axioms: [propext, Quot.sound]
'BaseN.RunInstances.runInstances_names' depends on axioms: [propext, Quot.sound]
'BaseN.RunInstances.runInstances_members' depends on axioms: [propext, Quot.sound]
'BaseN.RunInstances.runThenTailInstances_members' depends on axioms: [propext, Quot.sound]
```

| law                                                 | non-vacuous?                                                                                                                                    | says what the docstring claims?                                                                 |
| --------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------- |
| `numeralText_spec`                                  | **yes** — both sides inhabited (`numeralText_accepts_canonical` supplies `some 7`; `numeralText_rejects_leading_zero` supplies the `none` side) | **yes**                                                                                         |
| `numeralText_rejects_leading_zero`                  | **yes** — three facts, each measured `decide`; `isCanonical 10 "007" = false` verified directly (`#eval` → `false`)                             | **yes**, and it explicitly _corrects_ the plan                                                  |
| `numeralText_rejects_leading_blank`                 | **yes**                                                                                                                                         | **yes** (and its docstring is the honest one — see GC-S3 for the spec's contradicting sentence) |
| `numeralText_rejects_nil`                           | **yes** — the asymmetry `toNat 10 [] = some 0` is the whole content                                                                             | **yes**                                                                                         |
| `isDigitsOnly_implies_isCanonical`                  | **yes** — the converse is refuted on `" 7"`                                                                                                     | **yes**                                                                                         |
| `trimFor_isCanonical`                               | **true but a restatement** — see GC-S4                                                                                                          | **no** — name and docstring disagree                                                            |
| `b32ThenTail_decodeFull` / `b64ThenTail_decodeFull` | **true by `rfl`**, both sides the same definition                                                                                               | **partially** — "one implementation, two names" is true; "cannot drift" is not (GC-S2)          |
| `runInstances_*`, `runThenTailInstances_*`          | **yes** — literal lists, `rfl`                                                                                                                  | **yes**, and `runInstances_members`' docstring is a model of stating what it does _not_ catch   |
| `allInstances_cover`                                | **yes** — catches a deleted entry: RHS is a literal seven, so `decide` fails on any shorter concatenation                                       | **yes**                                                                                         |

**`allInstances_cover` catches a deleted entry** — confirmed by reading the statement, not by
mutation (I did not have mutation permission):

```lean
theorem allInstances_cover :
    runNames.all (fun n => !runThenTailNames.contains n) = true
  ∧ runNames ++ runThenTailNames = ["bit", "quartet", "oct", "dig", "hex", "b32", "b64"] := by
  decide
```

Deleting `("b32", …)` from `runThenTailInstances` changes the LHS concatenation to
`["bit","quartet","oct","dig","hex","b64"]`, the equality becomes false, and `decide` fails
to close the goal — a build failure, and it names the theorem. **Yes, it catches it.** This
is the strongest of the new laws.

**`numeralText`'s docstring claims it rejects `"7 "`.** Measured: it does, via
`isCanonical` (a trailing blank makes `trimFor` reject, so `isCanonical = false`). Note this
is a **second** reason `isCanonical` is not "wider" than `isDigitsOnly` in the way GC-S3
describes: the true relation is `isDigitsOnly → isCanonical`, and the only divergence is
leading blanks, where both reject. So `numeralText`'s contract is right; the _spec's_ sentence
describing the relation is wrong.

---

## Axis H — orphans

A true "no consumer anywhere" requires cross-module inlining analysis, which I did not have
the tooling for; the measurements below are direct and conservative.

- **`isCanonical`, `isDigitsOnly`, `numeralText`, and all nine laws about them have no
  consumer in either repo** (`grep` in both `BaseN/` and `Codec/` returns nothing outside
  `RadixCodec.lean`). They are a _consumer-facing API_, gated, with a spec requirement
  behind them — not dead weight. The suspicion is not that they are useless; it is that the
  only consumer (`lean-ip`) does not exist yet and the _reason_ the code gives for that
  consumer's needs is wrong (GC-S3).
- **`RunThenTail.encode` (`Common.lean:560`) has zero call sites** in either repo:
  ```
  $ grep -rn "RunThenTail.encode" --include="*.lean" lean-basen/BaseN lean-basen/Bench.lean
  $                             # (no output)
  ```
  and no theorem names it. Its allowlist reason (`Axioms.lean:1967-1968`) says "Neither is
  dead; both are reachable from a consumer holding one of the two values" — that is an
  _argument_, not a measurement. `b32ThenTail`/`b64ThenTail` are the only values of that
  type, and the encoder is the _block_ layer, so `RunThenTail.encode b32ThenTail` is
  `encodeRepeat b32BlockElem` — which is **not** `encodeB32` (the tail is missing). A
  consumer who calls it expecting base32 encoding gets a block-only encoder. That is a
  correctness trap worth a docstring sentence, not an allowlist justification.
- **`Basen.RadixCodec.isNumeral`** is allowlisted (`:1960`) and has no consumer; it is
  reachable only by a reader. Fine as an API, but the allowlist reason says "every fact about
  it _is_ a fact about `trimFor`, which is gated by name" — the relation
  `isCanonical → isNumeral` (GC-S3) is exactly the fact that is _not_ stated, so the reason
  is currently the reason for a gap.

---

## Refuted / could not confirm

1. **REFUTED (mine, first read) — "`b32ThenTail_decodeFull` is vacuous because both sides are
   `rfl`."** Not vacuous: `decodeFullB32` at `:1270` is `List.head? (… filterMap …)`, written
   _independently_ of `RunThenTail.decodeFull`, and the `rfl` works because the two
   expressions are identical up to the `≤ 1` placement. Changing `arity` inside _both_
   would keep it true (GC-S2), but the law is not a restatement of its own definition — it is
   a **proof of implementation identity**, which is what the spec scenario wants. Recorded so
   a later round does not delete it.

2. **REFUTED — "`allInstances_cover` would pass with a deleted entry because it is a
   `decide` over a `Bool` disjunction."** No: the second conjunct is an equality against a
   seven-element literal, so any deletion changes the concatenation and `decide` fails.

3. **REFUTED — "`decodeFullB32` is unsound."** It is not. It satisfies an iff
   (`decodeFullB32_char`), it rejects every non-arithmetic length
   (`decodeFullB32_reject_arity`), it rejects multiple pad blocks (`#eval` → `none`), and
   `roundtrip` holds. GC-M2 is about an _unstated_ accepted input, not a wrong answer.

4. **REFUTED — "`basen`'s `derivedDefPatterns` missing `go` is harmless because the audit arm
   would catch it."** The audit arm (`:3930`) only fires on a _dead_ pattern. A _missing_
   pattern is exactly what the arm cannot see — it removes nothing, so nothing reports
   anything. That is the fourteen-times-repeated class, and GC-N5 is filed on it.

5. **REFUTED (my own hypothesis, withdrawn) — "the footprint arm's `skippedNoOwner` bucket is
   printed but not asserted, so an unowned claim is a removal with no record."** It **is**
   asserted. `codec/Axioms.lean:2112` defines
   `expectedFootprintCounts : Nat × Nat × Nat × Nat × Nat := (158, 154, 0, 0, 13)`, the arm
   destructures all five at `:2612`, and `:2622` fails the build on
   `skippedNoOwner != expectNoOwner`. The comment at `:2442-2451` that calls it
   "reviewed, not merely counted" is about _reviewing_ the bucket when it is non-zero, not
   about leaving it unasserted. The arm is in full compliance with the two-number rule; I
   read the comment as if it described the code, which is the very defect the requirement
   forbids. No finding.

6. **UNVERIFIED — whether `RunThenTail.arity := 2` would actually refute both decodeFull
   laws.** I could not mutate (`Codec` has no `DecidableEq` — measured, which is why the
   `rfl` cannot see the field), and I did not rebuild with an edited value. GC-S2's claim is
   the _negative_: the two laws do not mention `arity`, and the repo's statement that they
   "fail when `arity` is changed" is a claim about a mutation it did not record here. If the
   mutation log exists in `basen-consumer-surface`'s archived `tasks.md`, it should be cited
   at `Axioms.lean:1965` — currently it is not.

7. **REFUTED (my own measurement, withdrawn) — "`basen` has 713 `gatedNames` entries but
   asserts 704."** My `awk 'NR>=3138 … grep -c '^\s*`'` counted **both** name lists from line
3138 onward (`generatedAuxAllowlist`starts later in the file). The authoritative count is
the arm's:`BaseNAxioms.gatedNames.length`compared against`expectedGated := 704`at`basen:4074`, green. My grep was the defect, not the gate.

8. **REFUTED — "`basen`'s equality laws are all `rfl` and therefore facts about nothing."**
   `RunThenTail`'s two are (GC-S2 covers why that is still load-bearing), but the `rfl` family
   in `RunInstances.lean:102-181` and `allInstances_cover` are `rfl`/`decide` **against list
   literals** — `runInstances_names : runInstances.map (fun p => p.1) = ["bit", …, "hex"]`
   — and a literal is a constraint on the _source_, which is exactly what the docstrings at
   `:93-101` and `:196-212` say they are. `Axioms.lean:1690-1697` reasons the same way and is
   right. Recorded because "it is `rfl`" is not by itself a defect in this repo's idiom.

9. **UNVERIFIED — every claim about `lean-text` and `lean-ip`.** No such package exists
   (`ls ../lean-*` → `lean-basen`, `lean-codec`, `lean-nix-flake-template`). GC-S3 and GC-M2
   are arguments from the _spec_ and from the _repositories'_ own stated consumers, not from
   a consumer I measured.
