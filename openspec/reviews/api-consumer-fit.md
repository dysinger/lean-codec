# API consumer fit — an adversarial read from the `lean-ip` chair

**Prefix:** UX-
**Repo heads audited:** `lean-codec` `a466357`, `lean-basen` `db8bf7a`
**Host load during the session:** `load averages: 50.38 19.77 8.49` at start,
`33.42 37.18 29.51` at end. **No timing in this report is meaningful** and none is
quoted.
**Builds:** both green as delivered. Every claim below comes from a command run in
this session; probes live under `lean-codec/scratch/` and `lean-basen/scratch/`
(gitignored) and are transcribed inline.

This is not a soundness audit. Ten prior rounds produced zero soundness defects and
I found none either. **This is an audit of the surface**, from the position of
someone who has to ship `lean-ip`, `lean-text` and a varint layer on top of it — and
who does not get to change the library.

---

## 0. What I actually did (so the findings have a denominator)

I wrote four codecs and one stream reader, the way a consumer would, and measured
the glue:

| probe                                            | what                                                                                    | outcome                                                                           |
| ------------------------------------------------ | --------------------------------------------------------------------------------------- | --------------------------------------------------------------------------------- |
| `scratch/probe08-octet.lean` (`basen`)           | IPv4 dec-octet as a real `Codec (Fin 256)`, `Iso.law` **proved**, `#print axioms` clean | **71 lines**, of which **~46 are glue**                                           |
| `scratch/probe31-dotted.lean` (`basen`)          | the same octet wired through `decodeWholeOneBytes`                                      | **fails to round-trip**, and nothing in the library says why                      |
| `scratch/probe37-e2e.lean` (`basen`)             | full end-to-end `Codec UInt8` for a 1–2-digit numeral + `decodeWholeOneBytes`           | **round trip is broken** (`some 55` / `none`) and **no named theorem catches it** |
| `scratch/probe09c.lean` / `probe10/11` (`basen`) | IPv6 group, case-insensitivity, UTF-8 lead + continuation run                           | pre-pass does **not** compose; `takeWhile` returns all prefixes                   |
| `scratch/probe15-varint.lean` (`basen`)          | a varint stream via `varintValueBytes`                                                  | **works, is the best-designed surface in either repo**                            |
| `scratch/probe18-choice.lean` (`codec`)          | `ConsumesByte (choice ps)` — needed by every alternation codec                          | **does not exist**; I had to prove it (12 lines)                                  |

**Denominator for the "glue" figures:** the IPv4 octet probe is 71 lines. The
_payload_ — the grammar `choice [count 1, count 2, count 3]` plus the value rule —
is 6 lines. Everything else is either a law the library has and does not export a
usable form of, or a law that does not exist at all.

---

## 1. MUST findings

### UX-1 (MUST) — `lean-basen`'s README states a scope fact that is false of the tree, and the falsity is its own reason

**`lean-basen/README.md:33`** reads:

> There is **no `Nat`/`Int`-valued codec anywhere in this tree**, so the failure
> `../fstar-codec` records as `[D12]` — a numeral reader that accepts `"01"` while its
> encoder emits `"1"`, making `Iso.law` _false_ rather than merely unproved — **cannot
> arise here**.

**Measured** (`scratch/probe41-scope.lean`):

```
BaseN.RadixCodec.numeralText : Nat → List UInt8 → Option Nat
BaseN.Radix.ofNat : Nat → Nat → List UInt8
BaseN.RadixCodec.numeralIso : (b : Nat) →
  BaseN.Radix.IsRadix b → Iso Nat (Normal (List UInt8) (BaseN.RadixCodec.normF b))
BaseN.Varint.varintValue : List UInt8 → Option Nat
```

and the `[D12]` failure the paragraph says cannot arise, arising in the _lax_ half of
the very module that then fixes it:

```
#eval BaseN.Radix.toNat 10 [0x30,0x31]        -- some 1   ("01" reads as 1)
#eval BaseN.Radix.ofNat 10 1                  -- [49]     ("1")
#eval BaseN.RadixCodec.numeralText 10 [0x30,0x31]  -- none  (the strict reader)
```

This is not a proof defect: `numeralText` and the `Normal`-quotiented `numeralIso`
are _exactly_ the fix, and `basen-radix`, `basen-varint-radix` and
`basen-consumer-surface` all landed after this paragraph was written. **It is a prose
defect of the class this project has recorded nine times: a sentence beside a tree
that moved.** The paragraph is the first thing on the README's second page and it
tells a `lean-ip` author _the opposite_ of where the numeral layer lives.

**Second half of the same defect, and worse for a consumer:** `numeralText`,
`isDigitsOnly`, `isCanonical` and `numeralIso` — the entire numeral API — are
mentioned **nowhere** in `lean-basen/README.md` or `lean-basen/AGENTS.md`:

```
$ grep -rn "numeralText" README.md AGENTS.md
(exit 1)
```

The only prose that documents them is `RadixCodec.lean`'s module header (a 100-line
essay, findable only by opening the file) and `BaseN.lean`'s facade docstring. The
README's table of contents, its usage section, and its "The substrate and proof
discipline" section all predate the numeral layer.

**Fix.** Replace `README.md:28-38` with a scope paragraph that states the current
tree: _seven digit-block codecs (`Codec (List UInt8)`) plus one numeral layer
(`digitVal`/`toNat`/`ofNat`/`trimFor`/`isCanonical`/`isDigitsOnly`/`numeralText`, and
`numeralIso` over the `Normal` quotient); the lax fold accepts `"01"` and the strict
reader rejects it, which is why both exist._ Add a "Numerals" section to `README.md`
under "Usage" naming `numeralText`/`ofNat` as the pair a text format should call.
For the `[D12]` claim, keep it — but stated as _resolved by two functions_ rather than
_impossible here_.

---

### UX-2 (MUST) — `isCanonical` means the OPPOSITE of what its name reads like, and the README never says so

**`BaseN/RadixCodec.lean:824`:**

```lean
def isCanonical (b : Nat) (ds : List UInt8) : Bool := decide (trimFor b ds = some ds)
```

Measured (`basen/scratch/probe16-surprises.lean`):

```
#eval BaseN.RadixCodec.trimFor 10 [0x30,0x30,0x37]      -- some [55]  ("007" -> "7")
#eval BaseN.RadixCodec.isCanonical 10 [0x30,0x30,0x37]  -- false
#eval BaseN.RadixCodec.isDigitsOnly 10 [0x30,0x30,0x37] -- false
```

`isCanonical "007" = false`. That is a _defensible_ definition — canonical means
"fixed point of the normaliser", i.e. already the representative — but it is the
inverse of the reading almost every consumer will take. "Is `007` canonical?" in the
sense of _"does `007` denote the canonical form of `7`?"_ is **yes**, and that is the
sense RFC 3986, RFC 4291 and every text-parsing tutorial use. The library's meaning
is **"is this spelling already reduced?"**

The module header does explain this at length (`BaseN/RadixCodec.lean` lines ~790–830)
and the departure is honest and recorded. **The problem is that the explanation is
100 lines inside a `.lean` file and the README says nothing.** Meanwhile
`BaseN.lean`'s facade docstring — the file a consumer imports first — does state it:

> `isCanonical 10 "007" = false` … because neither is a fixed point. The strict reader
> accepts **neither**.

So the fact is true, documented, and in the wrong place. A consumer who reads the
README (198 lines, second page, the natural first stop) concludes `isCanonical` is the
"no leading zeros" test and then discovers it also rejects `"7"`'s neighbour `" 7"`
for a _different_ reason than `isDigitsOnly` does.

**Fix — the API change, not the prose.** `isCanonical` is a name that means "has this
been reduced?", and that is what it should be called:

```lean
def isReduced (b : Nat) (ds : List UInt8) : Bool := decide (trimFor b ds = some ds)
abbrev isCanonical := isReduced    -- deprecated alias; keep the theorems' names
```

and add the predicate a consumer actually wants, which the library does **not**
currently expose as a function:

```lean
/-- `isNumeralSpelling b ds` — `ds` names a number, and is spelled in the alphabet only.
    Accepts `"7"`, `"255"`; rejects `"007"`, `" 7"`, `"7 "`, `""`, `"x"`. -/
def isNumeralSpelling (b : Nat) (ds : List UInt8) : Bool := (numeralText b ds).isSome
```

`numeralText` already _is_ that predicate; what is missing is the name that says so.
This is 3 lines and removes a naming trap from the first 10 minutes of every
downstream session.

---

### UX-3 (MUST) — the library's own numeral reader silently imposes the radix's canonicality rule, which is wrong for every wire format that is not positional-decimal

`numeralText 16 "0007"` returns `none` because `"0007"` is not reduced at radix 16.
The RFC 3986 `hexdig` production is `HEXDIG / "0" HEXDIG / …` — it has **no**
leading-zero rule, and `"0007"` is a legal IPv6 group in every implementation. Measured
(`basen/scratch/probe09c.lean`):

```
#eval hexGroupValue [0x30,0x30,0x30,0x31]              -- some 1   (correct for RFC 3986)
#eval BaseN.RadixCodec.numeralText 16 [0x30,0x30,0x30,0x31]  -- none  (the library's answer)
```

So the one function a text-format author will reach for ("read a numeral strictly")
returns a **wrong** answer for the second-commonest numeral in the internet's
addressing syntax. The fix a consumer must write is:

```lean
def hexGroupValue (ds : List UInt8) : Option Nat :=
  if 1 ≤ ds.length ∧ ds.length ≤ 4 then BaseN.Radix.toNat 16 (upperHex ds) else none
```

— i.e. **by-pass `numeralText` entirely**, arity-check by hand, and use the _lax_ fold.
This is the "strict reader" whose whole purpose is to be used by text parsers, being
unusable by a text parser.

Note the library _knows_ this: `BaseN/RadixCodec.lean`'s comment above
`numeralText`'s section says

> **Why not name it after RFC 3986.** `lean-ip` needs `"010"` rejected, and
> `isCanonical` already does that … What `lean-ip` adds is "no whitespace inside a
> dec-octet", which is a fact about the RFC's `dec-octet` production, not about this
> quotient.

That paragraph predicted the `lean-ip` consumer and got it half right. It correctly
says the _dec-octet_ rule is `lean-ip`'s. It misses that the **hex** side needs the
opposite of `numeralText`'s rule, so `lean-ip` will use `numeralText` for octets and
must _not_ use it for groups — one API, two contradictory uses, in one grammar
(`RFC 3986` §3.2.2).

**Fix.** Add the arity-parameterised reader; `numeralText` is `readNumeral` plus the
canonicality conjunct, and the arity variant is what every wire grammar wants:

```lean
/-- Read 1..`hi` digits of radix `b`, alphabet-only, with no canonicality rule.
    `readNumeralDigits 10 3 "255" = some 255`; `… 10 1 "0" = some 0`;
    `… 16 4 "0007" = some 7`; `… 10 3 "256" = some 256` (no bound — the caller's). -/
def readNumeralDigits (b hi : Nat) (ds : List UInt8) : Option Nat

/-- `readNumeralDigits` with an inclusive value bound — the dec-octet rule. -/
def readNumeralNat (b hi : Nat) (n : Nat) (ds : List UInt8) : Option (Fin (n+1))
```

Both are `toNat` composed with a length/alphabet guard, so both are 5-line
definitions with 20-line law proofs, and `numeralText` becomes
`readNumeralDigits b _ ds` filtered by `isReduced`. Landing this turns ~25 lines of
`lean-ip` glue into zero and removes the "which reader do I use for hex?" trap. State
in the docstring that `numeralText`'s canonicality is a _decimal_ rule, not a numeral
rule.

---

### UX-4 (MUST) — the inverse of `toNat` is not exported, so every `Iso.law` over a numeral is unprovable from what the library states

This is the sharpest finding in the report: **the single theorem that stands between
a consumer and a proved `Iso` is `fixed_eq_ofNat` (`BaseN/RadixCodec.lean:1745`), and
its shape is not the one a consumer needs.** What a consumer writes is:

```lean
-- want: ds is a numeral spelling, fold reads n  ->  ds is literally ofNat n
theorem eq_ofNat_of_toNat {b n : Nat} (hr : IsRadix b) {ds : List UInt8}
    (hd : isDigitsOnly b ds = true) (h : toNat b ds = some n) : ds = ofNat b n
```

What the library proves is `fixed_eq_ofNat` with `hfix : trimFor b ds = some ds` —
_derivable_ from `hd` via `isCanonical_iff` and `isDigitsOnly_iff`, which are both
public. **So it is one `rw` away.** But it needed four rewrites through three
different predicate-encode lemmas on my first attempt, and I burned two compile cycles
finding them (`scratch/probe06-octet.lean` first draft, `probe08-octet.lean` working).
That is a two-hour discovery cost for a one-line consequence.

The same is true at the other end: `isDigitsOnly b (ofNat b n) = true` — "the encoder
emits a strict numeral" — is **not stated anywhere**, and it is the `←` half of every
octet `Iso`. Measured (`basen/scratch/probe05.lean`), it is five lines whose every
ingredient exists:

```lean
theorem isDigitsOnly_ofNat {b n : Nat} (hr : IsRadix b) :
    isDigitsOnly b (ofNat b n) = true := by
  rw [isDigitsOnly_iff, isCanonical_iff]
  refine ⟨trimFor_ofNat hr, ?_⟩
  rw [List.any_eq_false]
  intro x hx
  rw [ofNat_isBlank_false hr x hx]
  simp
```

`trimFor_ofNat` and `ofNat_isBlank_false` are both public. **Nobody has joined them.**

**Fix.** Both, in `BaseN/RadixCodec.lean`, with the `gatedNames`/`#guard_msgs` pair the
gate requires:

```lean
/-- `ofNat` emits a strict numeral: the encoder's image is inside the reader's domain. -/
theorem isDigitsOnly_ofNat {b n : Nat} (hr : IsRadix b) :
    isDigitsOnly b (ofNat b n) = true

/-- The fold's inverse at the reader's domain: a strict numeral that folds to `n`
    is literally the numeral `ofNat` emits. This is the `Iso.law`'s `→` half. -/
theorem eq_ofNat_of_toNat {b n : Nat} (hr : IsRadix b) {ds : List UInt8}
    (hd : isDigitsOnly b ds = true) (h : toNat b ds = some n) : ds = ofNat b n
```

Together these are ~12 lines and they convert the IPv4 octet's 30-line `Iso.law` proof
into a 3-line one. **Every integer leaf in `lean-ip`, `lean-text` and the varint layer
needs both**, so the cost is paid once per consumer instead of once in the library.
This is the clearest case in the audit of _the glue being the defect_.

---

### UX-5 (MUST) — `ConsumesByte (choice ps)` does not exist, so the _correct_ decoder is unreachable for the most natural IP description

Every alternation-shaped IP description is `choice [d₁, d₂, d₃]` (octet arity 1/2/3,
IPv6 group arity 1–4, the four UTF-8 lead classes). `decodeWhole`/`decodeWholeOne` —
**the only proved, non-head-committing decoders** — require a `ConsumesByte`. The
library supplies `altConsumesByte`, `isoConsumesByte`, `seqConsumesByte`,
`countSuccConsumesByte`, `satisfyConsumesByte`, `byteConsumesByte`, `emptyConsumesByte`,
and **nothing for `choice`**:

```
$ grep -n "choiceConsumesByte\|ConsumesByte (choice" codec/Codec/*.lean
(no output)
$ #check @Codec.choiceConsumesByte
error(lean.unknownIdentifier): Unknown constant `Codec.choiceConsumesByte`
```

Measured cost (`codec/scratch/probe18-choice.lean`; the file compiles clean,
`[propext, Quot.sound]`-only):

```lean
theorem choiceConsumesByte {α : Type} :
    ∀ (ps : List (Codec α)), (∀ p ∈ ps, ConsumesByte p) → ConsumesByte (choice ps)
  | [], _ => by
      intro x n s t hmem
      exact absurd hmem (by
        have : decode (choice ([] : List (Codec α))) s = [] := rfl
        rw [this] at hmem; simp at hmem)
  | p :: ps, h => by
      intro x n s t hmem
      have hd : decode (choice (p :: ps)) s = (decode p s) ++ (decode (choice ps) s) := rfl
      rw [hd] at hmem
      rcases List.mem_append.1 hmem with h1 | h2
      · exact h p (by simp) x s t h1
      · exact choiceConsumesByte ps (fun q hq => h q (by simp [hq])) x s t h2
```

**Twelve lines and one new `Suffix`-free induction.** It is a direct recursion over
`choice`'s own definition. It is missing because `choice` was added as a convenience
and nothing downstream had yet needed to decode one _whole_.

And this is exactly where UX-6 bites: the _wrong_ decoder (`decodeFullArray`,
`decodeOne`) needs no such proof, so **the API makes the incorrect choice the easy
one.**

**Fix.** `choiceConsumesByte` in `Codec/Combinators.lean` beside `Rel_choice`, plus
`manyUpTo`'s version (`ConsumesByte (manyUpTo n p)` is **false** at `n = 0` for the
`count 0` arm — it needs `1 ≤ n`, which is itself worth a theorem stating the
precondition), and an `optional`/`maybe` note (`ConsumesByte (optional p)` is false).
Add `ConsumesByte (choice ps)` to the "three generic primitives" table in
`README.md:1548`, which currently lists `seqConsumesByte`/`isoConsumesByte` as if the
set is complete.

---

### UX-6 (MUST) — two decoders both named `decode…` disagree on the same input, and one of them is documented as wrong only in a 2247-line README

Measured (`codec/scratch/probe29-final-surprises.lean`):

```lean
def amb : Codec (List UInt8) := Codec.choice [Codec.count 1 Codec.byte, Codec.count 2 Codec.byte]

#eval Codec.decodeArray    amb #[10,20] 0   -- [([10], 1), ([10, 20], 2)]
#eval Codec.decodeFullArray amb #[10,20] 0  -- (some ([20], 1))      <-- consumed 1 of 2
#eval Codec.decodeWhole     amb ambCB #[10,20]  -- some [[10], [20]]  <-- consumed 2 of 2
```

`decodeFullArray` (`Codec/Packed.lean:149`) takes `head?` of the candidate list and
**reports success having consumed less than the buffer.** `decodeWhole` searches. Both
are exported; both are named "the full-array decoder"; both are `Option`-valued. The
difference is documented **only** in `README.md:1743` ("Do not use `decodeFullArray`
for full consumption") and in `decodeWhole`'s docstring (`Codec/Packed.lean:1334`).

A consumer who does `#check` or autocompletes `Codec.decodeFull` in an editor sees:

```
Codec.decodeFull        -- the spec, needs ConsumesByte, slow
Codec.decodeFullArray   -- head-committing, WRONG for whole buffers
Codec.decodeFullArrayFast
Codec.decodeFullArrayRoot
Codec.decodeFullArraySearch
Codec.decodeOne         -- committed, completeness UNPROVED
Codec.decodeWhole       -- correct, fast
Codec.decodeWholeOne    -- correct, single value
```

**Seven names, three of which are traps, and the trap flag lives in prose the editor
does not show.** This is precisely the "a claim whose stated method is not its code's
method" class, in the consumer's face rather than in a task file.

**Fix.** This is an API change, not a doc change. The head-committing decoders should
not be exported under a name a consumer can reach by guessing:

1. make `decodeFullArray` and `decodeOne` **`private`** (they have no in-library
   consumer that is not the gate — verify with `grep -rn "decodeFullArray\b" Codec/`
   before doing it; `decodeFullArrayFast`/`Root`/`Search` are the wired path and stay);
2. or, if they must stay public, rename them to carry the defect:
   `decodeFirstArrayHead` / `decodeOneCommitted`, so autocomplete shows the caveat;
3. add to `Codec.lean`'s module docstring a **"which decoder"** table. That docstring
   is 30 lines and lists seven modules; a consumer reads it _first_ and it says
   nothing about the seven decoders. This is UX-14.

---

### UX-7 (MUST) — there is no roundtrip law at the wired surface, so a broken codec is silent

Measured (`basen/scratch/probe37-e2e.lean`): I built a two-arity numeral codec and
got

```
decodeWholeOneBytes oneTwo oneTwoCB' b1   -- some 55
decodeWholeOneBytes oneTwo oneCB' b2      -- none      <-- for "37", which it encodes
encodeWhole oneTwo (0x37:UInt8)           -- some #[55]
```

**The bug was mine** (a `choice` over two arities with an `Iso` that only renders one).
But nothing in either library _named the law that would have caught it_. The
statements that exist are:

```
Codec.roundtrip        : encode d x = some ⟨n, s⟩ → (x, Suffix.empty n) ∈ decode d s
Codec.decodeWholeOne_eq: decodeWholeOne d h a = some x ↔ decodeFull d h a.size … = some [x]
Codec.encodeWhole_eq   : Option.map toList (encodeWhole d x) = Option.map ofFn (encode d x)
```

Composing those three _should_ give the consumer's law, and it is the consumer's job
to compose them — but the surface they run is `decodeWholeOneBytes`/`encodeWhole`, and
there is **no** `theorem decodeWholeOne_encodeWhole`. `Bench.lean:869` checks it _at
run time_, which is evidence, not a theorem, and it is not in `Codec/`.

**Fix.** One theorem, stated at the pair a consumer runs, in `Codec/Packed.lean`:

```lean
/-- **The wired round trip**: what the encoder emits is what the single-value decoder
    reads back. The law the bench checks at run time, as a theorem. -/
theorem decodeWholeOne_encodeWhole {α : Type} (d : Codec α) (h : ConsumesByte d)
    (x : α) (a : Array UInt8) (he : encodeWhole d x = some a) :
    decodeWholeOne d h a = some x
```

and its `Bytes` twin. Without this, **a consumer's only feedback about a wrong codec
is an `#eval` that returns `none`,** which is what happened to me and would happen to
anyone shipping `lean-ip`.

---

### UX-8 (MUST) — failure is a bare `Option`, so a foundation gives a _parser_ and a _diagnostic_ cannot be built on it

Every entry point in both repos returns `Option`: `numeralText`, `ofTotal`-less
`Iso.apply`, `Iso.unapply`, `encode`, `decodeWholeOne`, `varintValue`,
`decodeWhole`. Measured (`basen/scratch/probe19-errors.lean`), six distinct causes
collapse to `none`:

```
Codec.decodeFull digElem digConsumesByte 3 "25x"   -- none  (wrong alphabet)
Codec.decodeFull digElem digConsumesByte 3 "256"   -- none  (overflow)
Codec.decodeFull digElem digConsumesByte 2 "25"    -- none  (wrong arity)
BaseN.RadixCodec.numeralText 10 "007"              -- none  (not canonical)
BaseN.RadixCodec.numeralText 10 " 7"               -- none  (a blank)
BaseN.Varint.varintValue [0xFF]                    -- none  (truncated)
```

For a _proof library_ whose thesis is `Iso.law` as a field, this is defensible: the
partiality is the domain, and the domain of each function is a theorem about it. But
`lean-ip` is a **parser** — its whole product is "accept/reject, and say why". A
`Some`/`None` foundation gives it a boolean.

**What I would demand, stated as the minimum and not as a wish:**

1. **A failure position.** `Option α` loses _where_. A consumer that hits `none` after
   a 16-byte AAAA payload and cannot say which group failed has to re-walk the buffer
   with hand-written index arithmetic — i.e. write the parser twice. Add, beside each
   entry point (not replacing it):

   ```lean
   /-- A decode failure with the cursor it failed at. `none`-shaped results stay;
       this is the diagnostic face of the same function. -/
   structure ParseError where
     cursor : Nat
     byte   : Option UInt8
   def decodeWholeOneBytes? (d : Codec α) (h : ConsumesByte d) (s : Bytes n) :
       Except ParseError α
   ```

   This is _derivable_ from `decodeArray` — the candidate list is empty exactly when
   nothing matched, and the furthest-reaching failure is a fold over it — so it is
   maybe 40 lines in `Codec/Packed.lean`, proved equal to `decodeWholeOneBytes` on the
   `Except.error`-vs-`none` split. **It can be built entirely on what exists**, which
   is what makes demanding it reasonable.

2. **A rejection reason enum** for the numeral layer, not a `Prop`:
   `Inductive Reason | notInAlphabet | leadingZero | blank | tooLong | overflow` plus
   `readNumeralDigits? : … → Except Reason (Fin (n+1))`, with a theorem that
   `.toOption` of it is the current function. Then `lean-ip` can emit
   "`192.168.001.1`: group 3 has a leading zero", which is the difference between a
   library and a toy.

3. **Nothing that weakens the `Option` surface.** The `Option` functions stay and stay
   proved; the `Except` functions are the same computation with a richer error. Both
   sets gated.

I do **not** think the `Option`-only surface is unacceptable — I think it is
**incomplete**, and that a downstream format parser cannot be written on it without
re-deriving the failure position itself.

---

### UX-9 (MUST) — the read side of the pre-pass does not compose with the write side, so case-insensitivity has no path through `Codec`

`BaseN/Common.lean:805` gives `upperBytes : Bytes n → Bytes n` and
`upperNormalizer : Normalizer (Bytes n) upperBytes`. `Codec.decodeNormal`
(`Codec/Normal.lean`) consumes a `Normalizer` — but only for an `Iso α (Normal S norm)`
whose `S` is **the whole input**. So:

```lean
Codec.decodeNormal : Normalizer S norm → Iso α (Normal S norm) → S → Option α
```

It is `Iso α (Normal S norm)`, i.e. **the whole buffer must be the normal form's
carrier.** For a hex _group_ — a suffix of a larger address — that shape does not
apply, because the normal form of the address is not the normal form of each of its
groups. Measured (`basen/scratch/probe09b.lean`): the only route is to normalise by
hand at the boundary —

```lean
def upperHex (ds : List UInt8) : List UInt8 := ds.map BaseN.Common.upperByte
def hexValue (ds : List UInt8) : Option Nat := BaseN.RadixCodec.numeralText 16 (upperHex ds)
```

— and `BaseN.Common.upperByte` is a `basen`-internal function with **no `Codec`-level
equivalent**, so a `lean-ip` author writing a `Codec (List UInt8)` for `hexdig` must
either (`a`) write the `Codec` over an uppercase-only alphabet and normalise the entire
input before decoding — which changes the _type_ of the thing being decoded — or
(`b`) fold case into the `satisfy` predicate, which then cannot be an `Iso` (lowercase
would be two spellings of one value, exactly the `[D4]` problem) and so cannot round-trip.

**This is the documented `[D4]`/`Normal` answer and it is correct in theory.** The
finding is that **the mechanism has no composition operator**: there is no
`mapInput : (S → S) → Codec α → Codec α` or `normalizeOn : Normalizer → Iso α β → Iso α β`
that lifts a normaliser _inside_ a description. A consumer building a multi-field
format must normalise the whole buffer (fine for base16/32, wrong for a mixed
grammar like an IP address where case matters in the hostname and not in the
numerals).

**Fix.** Either state in `Codec/Normal.lean`'s "What this layer does NOT do" section
that case-normalisation is a **whole-input** operation and a mixed-case grammar needs
its own normaliser held at the format layer (it currently says nothing about this and
the omission is why I tried it), or add the operator:

```lean
/-- Lift a byte-wise normaliser inside a description: every `satisfy` sees the
    normalised byte, and every `Iso`'s *encoder* output is normalised. Requires the
    normaliser to be byte-wise, which is what makes the lifting an `Iso` on the nose. -/
def mapInput (f : UInt8 → UInt8) (hf : ∀ c, f (f c) = f c) : Codec α → Codec α
```

with the roundtrip law. The second is more work and is genuinely what `lean-ip` needs;
the first is 5 lines of prose and would have saved me a probe.

---

### UX-10 (MUST) — `Iso.ofTotal` needs two round-trip proofs, so it does not cover the leaf it advertises, and the README's own table says it does

`README.md:1550` and `Codec/Iso.lean:87` advertise `Iso.ofTotal` as the answer to
"writing a leaf's `law` by hand". Its actual signature:

```
Iso.ofTotal (f : α → β) (g : β → α) (hgf : ∀ a, g (f a) = a) (hfg : ∀ b, f (g b) = b)
```

— **two total round-trip proofs**. That covers a _bijection_. It covers **no** value
codec that is not a bijection on its whole type, and every leaf a consumer writes is
one: an octet rejects `"256"`, a hex group rejects `"g"`, a UTF-8 lead rejects
`0x80`. `Iso.lean:82-86` says this explicitly ("gives no way to express a _partial_
leaf"), and that is honest — but the README table (`README.md:1550`) says the missing
primitive "blocked writing a leaf's `law` by hand", which reads as though it now
solves that. It does not. I measured it (`basen/scratch/probe02-ip.lean`):

```
Iso.ofTotal (fun x => ()) fun x => 46
has type (∀ (a : UInt8), 46 = a) → (∀ (b : Unit), () = b) → Iso UInt8 Unit
```

**So a leaf is still hand-written.** My proved one-digit leaf
(`basen/scratch/probe36-iso3.lean`) is 25 lines of which 14 are the `Iso.law` case
analysis; the two-arity octet's `law` is 20 lines. **Every `lean-ip` leaf will be like
this.**

**Fix.** Add the constructor that covers a _partial_ leaf, whose hypotheses are the
ones that are actually provable:

```lean
/-- An `Iso` from a partial pair that is inverse **on its domain** — the leaf form,
    as distinct from `ofTotal`'s bijection form. `hfg`/`hgf` are the domain-restricted
    round trips (`apply a = some b → unapply b = some a` and conversely), which is
    `Iso.law` split into its two usable halves. -/
def ofPartial (f : α → Option β) (g : β → Option α)
    (hl : ∀ a b, f a = some b → g b = some a) (hr : ∀ a b, g b = some a → f a = some b) :
    Iso α β
```

This is 3 lines (`law := fun a b => ⟨hl a b, hr a b⟩`) and it is the shape every leaf
proof naturally has: `apply` then invert, `unapply` then invert. It removes a case
split from every leaf. Rename `ofTotal`'s README row to say "a _bijection_, which a
rejecting leaf is not".

---

## 2. SHOULD findings

### UX-11 (SHOULD) — `manyUpTo` and `decodeTakeWhile` both return the empty run first, so `.head?` is wrong for both

Measured (`codec/scratch/probe29-final-surprises.lean`):

```
#eval (Codec.decodeArray (Codec.manyUpTo 2 Codec.byte) #[1,2] 0)
  -- [([], 0), ([1], 1), ([1, 2], 2)]
#eval ((Codec.decodeTakeWhile (fun c => decide (c < 0x80)) two).map (fun p => p.1))
  -- [([], 2), ([65], 1), ([65, 66], 0)]
```

`manyUpTo`'s docstring (`Codec/Combinators.lean:208`) **does** record this, in a
paragraph that says "a first-result consumer therefore gets the empty list" — good.
`decodeTakeWhile`'s docstring says "**enumerates every run** of `p`-satisfying bytes
(all prefixes, the full backtracking union of `many (satisfy p)`)" and does **not**
say the order. A consumer reading "takeWhile" expects the **maximal** run (every
`takeWhile` in every other language returns the longest prefix). For UTF-8's
continuation run — where the length is fixed by the lead byte anyway — this does not
bite, but for "read the port number until the colon" it bites hard.

**Fix.** One sentence in `decodeTakeWhile`'s docstring: _"Shortest-first, like
`manyUpTo`: `.head?` is the empty run. The maximal run is `.getLast?`."_ And add
`theorem decodeTakeWhile_nil_mem : ([], Suffix.id n s) ∈ decodeTakeWhile p s` so the
fact is a law rather than a paragraph — the library's own rule (a claim beside a check
nobody reads). The same sentence in `relTakeWhile`.

### UX-12 (SHOULD) — `RunThenTail.decodeFull` takes `head?` of its candidate list with no theorem bounding the multiplicity

`BaseN/Common.lean:551`:

```lean
def decodeFull (r : RunThenTail (List UInt8)) {n : Nat} (s : Bytes n) : Option (List UInt8) :=
  List.head? ((decodeRepeat r.elem r.step n s).filterMap fun p =>
    match Codec.decodeFull r.tail r.htail p.2.remaining p.2.bytes with
    | some ts => if ts.length ≤ r.arity then some (p.1.flatten ++ ts.flatten) else none
    | none => none)
```

I built a `RunThenTail` with a **variable-width** tail (`choice [count 1 byte, count 2 byte]`,
arity 2) and measured (`basen/scratch/probe25-htail.lean`): it decodes 3/4/5/6-byte
inputs correctly — **because `p.1.flatten ++ ts.flatten` reassembles the whole buffer
whatever the split.** So the `head?` is harmless _for the value_. But:

- there is no theorem saying "at most one candidate survives" or "every surviving
  candidate flattens to the same list";
- the docstring does not say the split is invisible;
- an `#eval` on a 4-byte input with arity 2 gives **two** surviving candidates that
  flatten identically — `decodeRepeat`'s `[10] ++ [20,30]` and `[10,20] ++ [30]` —
  and `head?` picks one by accident of ordering.

For base32/64 the uniqueness comes from the arity being tight and the tail being a
fixed-width pad decoder, and the `rfl` proofs against `decodeFullB32`/`B64` are the
real evidence. **But the value's docstring says nothing about this**, so a consumer
building a _third_ padded format on `RunThenTail` inherits the `head?` with none of
the reasoning.

**Fix.** Add to `RunThenTail.decodeFull`'s docstring: _"`head?` of the candidate list;
safe for the two instantiations in this package because [the tail is a fixed-width pad
decoder and the arity bound admits at most one], and because the surviving candidates
flatten to the same list. Neither is a theorem — a third padded format must prove
its own uniqueness before reusing this value."_ Or, better, prove
`decodeFull_unique_candidates` for the fixed-width-tail case and state the class of
instantiations it covers.

### UX-13 (SHOULD) — `varintValue` has no way to tell "truncated" from "empty", and `varintValueBytes` returns `Nat` consumed rather than a `Suffix`

The best-designed surface in either repo — `varintValueAt : List UInt8 → Option (Nat × Nat)`
is exactly the shape a stream reader wants, and I wrote a two-numeral stream loop in
8 lines (measured, `basen/scratch/probe15-varint.lean`):

```lean
def twoVarints (s : Bytes 4) : Option (List Nat) :=
  match BaseN.Varint.varintValueBytes 4 s with
  | none => none
  | some (v1, c1) =>
    match BaseN.Varint.varintValueBytes (4 - c1) (Codec.bdrop c1 s) with
    | none => none
    | some (v2, c2) => some [v1, v2]
```

**Two nits, both worth fixing before three things depend on it:**

- `varintValue`/`varintValueAt` return the same `none` for `[]` (no numeral at all —
  end of stream) and `[0xFF]` (truncated — an error). A stream loop cannot terminate
  on vs. diagnose. The library _has_ `varintValue_none_iff`
  (`BaseN/Varint.lean:425`) which states the condition; expose it as the discriminating
  function: `varintTruncated : List UInt8 → Bool := fun bs => ! varintValue bs.isSome && bs ≠ []`.
- `varintValueBytes` returns `Option (Nat × Nat)` where the `Nat` is a _consumed count_,
  but every other `Bytes`-indexed function in the ecosystem returns a `Suffix n`. So
  the stream loop above re-slices with `bdrop` **and re-computes the next length as
  `4 - c1`** — meaning the type index must be threaded by hand and the "length is in
  the type" claim of the substrate is lost precisely at the stream layer, which is
  where it matters most. Add `varintValueSuffix {n} (s : Bytes n) : Option (Nat × Suffix n)`.

### UX-14 (SHOULD) — `Codec.lean`'s module docstring lists seven modules and not one entry point; there is no "start here"

`Codec.lean` (30 lines) says:

```
  * `Codec.Iso` — partial isomorphisms with the inverse law as a field
  * `Codec.Codec` — the description interface over bytes, plus `Rel`
  …
```

and then "See the repository `README.md` for the full design". **A consumer's first
import is `Codec`, and its docstring does not name `decodeWholeOneBytes`,
`decodeWhole`, `ConsumesByte`, or a single law.** The working "start here" in this
repo is `README.md:1743` — 1743 lines into a 2247-line file — plus
`README.md:2237` "Getting started", which is four lines of `nix develop` and
`lake build` and no API at all.

Measured (`codec/scratch/probe40-discovery.lean`): the names a consumer guesses
(`decodeWholeOneBytes`, `decodeWholeBytes`, `seqConsumesByte`, `isoConsumesByte`)
**do** exist and work — the surface is good. It is just **undiscoverable without
reading 1700 lines or grepping.**

**Fix.** Two things, both small:

1. `Codec.lean`'s docstring gains a "You probably want" block:
   ```lean
   decodeWholeOneBytes : (d : Codec α) → d.ConsumesByte → Bytes n → Option α   -- one value
   decodeWholeBytes    : … → Option (List α)                                   -- a repetition
   encodeWhole         : Codec α → α → Option (Array UInt8)                    -- the other way
   -- and do NOT use decodeFullArray / decodeOne (see their docstrings)
   ```
2. `README.md` gains a `## Start here` _at the top_, above `## The idea, in one
breath`, with the three-step path: build the `Iso` (`ofPartial` when it exists,
   `ofTotal` for a bijection), wrap it in `Codec.iso` over `satisfy`/`count`/`choice`,
   prove `ConsumesByte`, call `decodeWholeOneBytes`. That is the whole of what a leaf
   author needs and it is currently spread over three files and a 2247-line page.

### UX-15 (SHOULD) — `decodeFullArray` and `decodeOne` are live traps reachable by autocomplete; see UX-6 for the fix

Stated separately because the _mechanism_ is distinct from UX-6's "no roundtrip law".
Both functions are correct-as-specified and both are **wrong to call**, and both are
in the `@[default_target]` library with no deprecation and no name-level signal.
`decodeOne`'s own module header says its completeness "is **not proved** … it is
_false_". A function whose specification is a refuted theorem should not be the
second thing an editor offers after `Codec.decode`.

### UX-16 (SHOULD) — `README.md:1592` documents a gap that UX-7 closes, so it should be closed not documented

> It is _not_ a single theorem for the `Bytes`-level `decodeWholeOneBytes` — that one
> has only `decodeWholeOneBytes_eq` (`rfl`) to `decodeWholeOne`, so the `Bytes`-level
> link is a two-step composition nothing names.

This is the library correctly reporting its own gap. `decodeWholeBytes_spec`
**does** exist (`Codec/Packed.lean:1426`) — the `_one` twin does not. It is 6 lines by
the same route (`decodeWholeOneBytes_eq` ∘ `decodeWholeOne_eq` ∘
`decodeWholeBytes_spec_aux`). Add `decodeWholeOneBytes_spec` and delete the paragraph.

### UX-17 (SHOULD) — the two-repo split is right, but three things are on the wrong side of it

**The split is correct.** `codec` = the AST, the interpreters, the laws, the `Iso`
category, the `Normal` mechanism, the packed carrier, the `Bytes` substrate; `basen` =
seven concrete alphabets and one numeral layer. I found **nothing in `basen` that
belongs in `codec`** under `[S3]`, and the departure list is honest about it.

Three things are misplaced _within_ that split, and each costs a consumer:

1. **`upperByte`/`upperBytes` (`BaseN/Common.lean:801-805`) are not a base-N
   operation.** They are the ASCII case fold — the exact thing `lean-text` will need
   for every identifier, keyword and hex literal it parses. They live in `basen` only
   because base16 needed them first. Under `[S3]`'s own reasoning ("`codec` supplies
   the _mechanism_"), a _byte-ordinal_ case fold is not a format. But it is also not a
   _base_, so it belongs in neither as written — it belongs in **`lean-text`**, and
   the `Normalizer` instance (`upperNormalizer`) can stay in `basen` as its first
   consumer. When `lean-text` lands, `upperBytes` will be **copied**, because
   depending on `basen` to fold ASCII case is absurd. **Move it now, while nothing
   depends on it:** a `Codec.Ascii` / `Codec.Text` module with `upperByte`,
   `lowerByte`, `isDigit`/`isUpper`/`isLower`, each with its `decide`-level laws.
   This is the one _correct_ destination in the ecosystem, and it is a boundary
   question the split forces rather than answers.

2. **`isBlank` (`BaseN/RadixCodec.lean`, ASCII 32) is a text concept in a numeral
   module.** Same argument. `isBlank` is "the ASCII space", and a numeral layer that
   owns it forces `lean-text` to either duplicate the byte constant or depend on
   `basen`.

3. **`BaseN.Varint` is not a base-N encoding at all** and does not import
   `RadixAlphabets` — it uses `digitVal 128`, which `Radix.lean` proves is _not_ a
   `IsRadix` (`not_isRadix_128`). Its own header says so at length. It lives in
   `basen` because it uses `digitVal`'s shape. **That is a fine reason and the module
   is the best-designed surface in either repo** — but it should be at the facade
   under a name that says "not a base", or in its own package. A consumer looking for
   a varint will not think to look in `lean-basen`; I found it only because
   `BaseN.lean` re-exports it. At minimum, `lean-basen/README.md` must gain a varint
   section — it has **none** (grep `varint README.md` → nothing).

**What would break if you move them:** nothing today — `upperBytes`,
`upperNormalizer`, `isBlank` have no consumer outside `basen`, and `Varint`'s import
of `Codec.Codec` is only for `Bytes`. Moving is 3 file moves and 2 import edits. Do it
before `lean-text` starts, when the copy is free.

### UX-18 (SHOULD) — `coercion`-shaped surprises: the same `Nat` means three different things across three modules

Measured (`basen/scratch/probe39-argmeaning.lean`):

```
#eval BaseN.Radix.toNat 128 [0x80,0x80,0x01]     -- some 1        (positional, MSB-first)
#eval BaseN.Varint.varintValue [0x80,0x80,0x01]  -- some 16384    (LEB128, LSB-group-first)
```

**Same input, same radix parameter value `128`, two answers 16384 apart.** The library
documents this thoroughly (`BaseN/Varint.lean`'s table, `varintValue_ne_toNat_128`) —
this is not a defect in _documentation_. It is a defect in _typing_: `toNat`'s first
argument is `Nat`, unconstrained, and `toNat 128` is a legal call that means something
different from what a consumer expects because 128 is not a positional radix. The
`IsRadix` inductive exists **precisely** to exclude it, and `toNat` does not take one:

```lean
def toNat (radix : Nat) : List UInt8 → Option Nat     -- BaseN/Radix.lean:182
def ofNat (radix : Nat) (n : Nat) : List UInt8        -- BaseN/Radix.lean:718
```

`toNat_ofNat` and every positional law _do_ take `hr : IsRadix radix`. So the
functions are total at every `Nat` and lawful only at seven, and the type says neither.
`trimFor`'s docstring explicitly says "**no call site may pass 128**" — a discipline
requirement in prose, on a function whose signature permits it.

**Fix.** Either take the witness (`toNat (hr : IsRadix radix)`) — a breaking change for
`basen`'s ~200 internal uses, so no — or add the constraining pair and make the lax
one the internal name:

```lean
/-- The positional fold, at a served radix. The one a format should call. -/
def toNatRadix (hr : IsRadix b) : List UInt8 → Option Nat := toNat b
/-- The digit fold, no radix claim — `digitVal`'s alphabet only. What varint uses. -/
def toNumeral (b : Nat) : List UInt8 → Option Nat         -- rename of `toNat`
```

Naming the _unconstrained_ one `toNat` and the constrained one nothing is the wrong way
round.

---

## 3. NITPICKS

### UX-19 (NITPICK) — `decodeFull` is four different functions in two repos, at three different semantics

```
Codec.decodeFull        : Codec α → ConsumesByte → Nat → Bytes n → Option (List α)
Run.decodeFull          : Run α → Bytes n → Option (List α)
RunThenTail.decodeFull  : RunThenTail (List UInt8) → Bytes n → Option (List UInt8)
decodeFullB32 / B64     : Bytes n → Option (List UInt8)              (basen)
```

All four are "decode this whole thing", all four are `None`-on-failure, all four differ
in _what a "thing" is_ (a value-list, a block-list, a flattened byte list). The last
three take **no `ConsumesByte`** because it is remembered in the structure. Renaming
`Run.decodeFull` → `Run.decodeMany` and `RunThenTail.decodeFull` → `RunThenTail.decodeBlocks`
would at least stop a `#check @decodeFull` from being ambiguous.

### UX-20 (NITPICK) — `Codec.byteConsumesByte` and friends live in `Codec.Decode`/`Codec.Sound`, not `Codec.Combinators`

`byteConsumesByte` is `Codec/Decode.lean:143`, `seqConsumesByte` and
`isoConsumesByte` are `Codec/Sound.lean:159,171`, `countSuccConsumesByte` is
`Codec/Combinators.lean:408`. Three files, no index. A consumer proving productivity
greps and takes what they find. Fine once documented (UX-14), annoying today.

### UX-21 (NITPICK) — the `ℕ`-in-the-type convention is not stated where a consumer meets it

`Bytes n := Fin n → UInt8` is a good substrate and the README's "Representations"
section (line 1189) explains it well. But `decodeFull d h n s`'s `n` and `s : Bytes n`
mean **the caller must already know the length**, and there is no
`decodeFull? : Codec α → List UInt8 → Option (List α)` — a consumer holding a `List`
(a JSON payload, a `String.toUTF8`) must `List.ofFn`-pack it themselves. In `basen`
this is exactly what `varintValueBytes` does _and_ what `varintValue` does; there is
no `toBytes : List UInt8 → Σ n, Bytes n` in `codec`. Add it — 3 lines with
`List.length`:

```lean
/-- Pack a list into the indexed carrier, for callers whose input is a list. -/
def toBytes (l : List UInt8) : Sigma fun n => Bytes n := ⟨l.length, fun i => l.get i⟩
```

### UX-22 (NITPICK) — `#print axioms` discipline does not extend to what I had to prove

Every probe I wrote that the library lacks (`choiceConsumesByte`,
`isDigitsOnly_ofNat`, the octet `Iso.law`) came out `[propext, Quot.sound]`-only, which
is a _good_ sign about the library's lemmas. Worth recording so the next consumer
knows the glue is not opening a choice-leak door.

---

## 4. Judging the names

Names are the API. Here is every name a `lean-ip` author meets, with the reading they
will take and the reading the library means.

| name                        | looks like                                                  | means                                                    | verdict                                           |
| --------------------------- | ----------------------------------------------------------- | -------------------------------------------------------- | ------------------------------------------------- |
| `isCanonical`               | "is this the canonical form of its value" (yes for `"007"`) | "is this _already reduced_" (no for `"007"`)             | **UX-2 — rename**                                 |
| `isDigitsOnly`              | "only digits" (so `"007"` = true)                           | "reduced _and_ no blank" (`"007"` = false)               | confusing; fine once `isCanonical` is `isReduced` |
| `numeralText`               | "the text of a numeral" (a _printer_)                       | a _reader_: text → `Option Nat`                          | **rename to `readNumeral`**                       |
| `ofNat` / `toNat`           | a numeral codec pair                                        | a _positional_ fold, lawful only at `IsRadix`            | UX-18                                             |
| `trimFor`                   | trims whitespace                                            | `trim()` + leading-zero collapse + a quotient normaliser | acceptable; `normalizeNumeral` would be clearer   |
| `numeralIso`                | the numeral codec                                           | the _law_ over the `Normal` quotient, not an API         | fine                                              |
| `decodeFull`                | "decode the whole thing"                                    | four functions (UX-19)                                   | rename the `basen` ones                           |
| `decodeFullArray`           | "decode the whole array"                                    | head-commits, consumed < whole                           | **UX-6 — trap**                                   |
| `decodeOne`                 | "decode one value"                                          | committed choice, completeness refuted                   | **UX-6 — trap**                                   |
| `decodeWholeOne` / `…Bytes` | correct, whole, one                                         | correct, whole, one                                      | good                                              |
| `decodeTakeWhile`           | maximal run                                                 | all prefixes, shortest first                             | UX-11                                             |
| `manyUpTo`                  | at most n                                                   | at most n, shortest first (documented)                   | good                                              |
| `ConsumesByte`              | "consumes a byte"                                           | a `decode`-membership `Prop` (not `Productive`)          | fine, but see `productive_iff_consumesByte`       |
| `Run` / `RunThenTail`       | opaque                                                      | repetition / repetition+terminal tail                    | acceptable                                        |
| `arity` (`RunThenTail`)     | "how many bytes"                                            | "how many _elements_ in the tail"                        | one-line doc fix                                  |
| `upperBytes`                | a `basen` helper                                            | the ASCII case fold every text format needs              | **UX-17 — move**                                  |
| `varintValueAt`             | `List`-indexed                                              | right shape, right name, best surface in the repos       | good                                              |

**`isCanonical` / `isDigitsOnly` discoverability, answering the question directly:** the
distinction is **not** discoverable from docstrings alone in the sense that matters. It
_is_ discoverable — `BaseN.lean`'s facade docstring states both, with the `"007"`/`" 7"`
examples, in about 40 lines. But `BaseN.lean`'s docstring is 140 lines of essay; the
two definitions are 100 lines inside `RadixCodec.lean`'s header; and `lean-basen`'s
README — the natural first read — says **nothing** about either (UX-1). Three copies of
the explanation, none where a consumer starts, and one of them (the README) actively
contradicting the tree. **A consumer will guess, and the guess will be wrong.**

---

## 5. Every surprise, listed

Anchored to a measurement. "Surprise" = a consumer will assume the opposite until
proven otherwise.

1. **`toNat 10 [] = some 0`** — the empty list is "zero" to the lax fold, while
   `numeralText 10 [] = none`. (`probe16-surprises.lean`) Two functions named "read a
   numeral", two answers for empty input.
2. **`ofNat 10 0 = [48]` but `natDigits 10 0 = []`** — the byte encoder emits one digit
   where the `Nat`-level helper emits none. (`probe16-surprises.lean`)
3. **`isCanonical "007" = false`** — UX-2.
4. **`numeralText 16 "0007" = none`** — UX-3.
5. **`decodeArray (alt byte byte) #[1] 0 = [(1,1), (1,1)]`** — no deduplication. Two
   identical results from two identical branches. (`probe29`)
6. **`manyUpTo n p` → empty run first** — documented, but the _name_ reads "at most n"
   and `.head?` giving `[]` is a three-hour bug. (`probe29`)
7. **`decodeTakeWhile p` → empty run first** — **not** documented (UX-11).
8. **`decodeFullArray` reports success after consuming less** — UX-6.
9. **`decodeOne` is committed-choice with a refuted completeness spec** — UX-6.
10. **`decodeWhole` (correct) requires a `ConsumesByte` the library has no lemma for
    under `choice`** — UX-5. The correct decoder is the harder one to reach.
11. **There is no wired roundtrip theorem** — UX-7. The bench checks it; the library
    does not state it.
12. **`RunThenTail.decodeFull` takes `head?`** with no multiplicity theorem — UX-12.
13. **`varintValue []` and `varintValue [0xFF]` are both `none`** — truncation is
    indistinguishable from end-of-stream — UX-13.
14. **`toNat 128` is legal and means LEB128's _opposite_** — UX-18.
15. **`Iso.apply`/`unapply` have no type-level "which side is bytes" tag**, and
    `Iso.inverse` swaps them — a consumer reading a composite `Iso`'s direction from
    its type alone will get `commute`-shaped compositions backwards. (`probe39`)
16. **`Codec.decode` and `Codec.decodeArray` answer the same question with different
    remainder types** (`Suffix n` vs `Nat`) — fine, but a consumer mixing them gets a
    type error with no pointer to the correspondence (there is no
    `decodeArray_eq_decode`-shaped _entry_ in `Codec.lean`'s docstring; `decodeArray_eq`
    exists at `Codec/Packed.lean` and is findable only by grepping).
17. **`Iso.ofTotal` needs two round-trip proofs**, so it is not the leaf constructor
    the README table implies — UX-10.

**Law a consumer will assume exists and does not:** `decodeWholeOne_encodeWhole` (UX-7);
`ConsumesByte (choice ps)` (UX-5); `isDigitsOnly b (ofNat b n)` (UX-4);
`ds = ofNat b n` from `toNat b ds = some n` and a strict spelling (UX-4).

---

## 6. The documentation path

**Is `Codec.lean`'s module docstring enough to start?** No. It is 30 lines listing
seven modules by _file_, not by _entry point_, and it does not name a single function a
consumer calls. "See the repository `README.md` for the full design" is the only
forwarding pointer.

**Must a consumer read 2247 lines?** In practice, yes, or grep. The working "start
here" is `README.md:1743` — **78% of the way down** — where "Do not use
`decodeFullArray`" and the `decodeWhole`/`encodeWhole` signatures are. The section named
"Getting started" (`README.md:2237`) is four lines of `nix develop`. The README's
**first 1700 lines are the departure ledger** (`[D1]`–`[D8]`, `[S1]`–`[S7]`,
`[W1]`–`[W7]`), which is the correct content for _this project's_ purposes (it is the
audit trail) and the wrong content for a consumer's first page.

**Is there a working "start here"?** Yes, and it is excellent — it is
`Codec/Packed.lean`'s `decodeWholeOne` docstring (lines 1440–1458):

> `decodeWhole`/`decodeWholeBytes` answer "how many values does this buffer hold" …
> For a single-value codec (a 2-byte integer, a header, a whole message) that is the
> wrong question, and until this function there was **no wired entry point for it** …
> A buffer holding two values returns `none`, not the first: this is "decode **one**
> value that consumes everything", and silently taking a prefix would be the
> `decodeFullArray` head-projection defect.

Ten lines, complete, and it names the trap. **That paragraph should be on the first
page of the README, verbatim.** The same is true of `Codec/DecodeOne.lean`'s header
(the honest statement that `decodeOne`'s completeness is false) and
`BaseN/RadixCodec.lean`'s docstring above `trimFor` (the leading-zero policy). The
project's best writing is in module headers that a consumer reaches last.

**On `lean-basen` specifically:** its README is 198 lines and is _better structured_
than `codec`'s (status table, usage with `#eval` examples that run, a scoping
paragraph). It is also **stale in the one place that matters most** (UX-1) and silent
on the numeral layer and on varint entirely.

---

## 7. Verdict

### Starting `lean-ip` tomorrow: **I would start, and I would expect to write about 60%

glue for the first week.**

The _proofs_ are sound and the _laws_ are honest — I found no false theorem, no
`Classical.choice` leak in the glue I wrote, and every claim I tested that the library
makes, it makes truthfully (with UX-1's README paragraph as the sole exception, and it
is prose). The substrate (`Bytes n`, `Suffix n`, the packed cursor) is well chosen and
the `[propext, Quot.sound]` discipline holds under a consumer's hands, which is the
hardest thing to get right and the thing the whole project is for.

But **the consumer-facing layer ahead of `lean-ip` is missing about six lean
definitions and six theorems, and their absence means `lean-ip` will re-derive them
in its own namespace, provably, with no gate, silently.** The evidence is my four
probes: of 71 lines to make a proved IPv4 octet, ~46 are things the library has all
the ingredients for and has not joined.

The sharpest single fact: **`lean-ip`'s octet rule — `0 | [1-9]digit{0,2}` and
`≤ 255` — needs `isDigitsOnly_ofNat` and `eq_ofNat_of_toNat` (UX-4), and the library
has neither.** Those two are 12 lines. `lean-ip` will need them at every one of
four octets, four IPv6 group arities, and every port number. That is the definition of
glue that should have been in the library.

I am not about to write 500 lines of glue. I am about to write **`Codec.Ipv4.lean`'s
~250 lines**, of which about 60 are the IP grammar and 190 are the six things below.

### The exact API changes I would demand, in the order I would land them

| #   | change                                                                                               | where                                   | size                      | unblocks                                                           |
| --- | ---------------------------------------------------------------------------------------------------- | --------------------------------------- | ------------------------- | ------------------------------------------------------------------ |
| 1   | `isDigitsOnly_ofNat` + `eq_ofNat_of_toNat` (UX-4)                                                    | `BaseN/RadixCodec.lean`                 | ~12 lines + gate pair     | every numeral `Iso.law` in `lean-ip`, `lean-text`, varint          |
| 2   | `choiceConsumesByte` + the `manyUpTo`/`optional` preconditions (UX-5)                                | `Codec/Combinators.lean`                | ~20 lines + gate pair     | every alternation codec, i.e. all of `lean-ip`                     |
| 3   | `decodeWholeOne_encodeWhole` + the `Bytes` twin (UX-7)                                               | `Codec/Packed.lean`                     | ~15 lines                 | the consumer's only regression net                                 |
| 4   | `decodeWholeOneBytes_spec` (UX-16)                                                                   | `Codec/Packed.lean`                     | ~6 lines                  | naming the `Bytes` link; lets you delete a README paragraph        |
| 5   | `Iso.ofPartial` (UX-10)                                                                              | `Codec/Iso.lean`                        | 3 lines + 1 law           | removes a case split from every leaf a consumer writes             |
| 6   | `readNumeralDigits` / `readNumeralNat` (UX-3)                                                        | `BaseN/RadixCodec.lean`                 | ~40 lines                 | RFC-3986 `hexdig`, `dec-octet`, DNS labels, `lean-text`'s `\uXXXX` |
| 7   | `decodeWholeOneBytes?` — `Except` failure with a cursor (UX-8)                                       | `Codec/Packed.lean`                     | ~40 lines + agreement law | every diagnostic `lean-ip` will ever emit                          |
| 8   | rename `isCanonical` → `isReduced`; `numeralText` → `readNumeral`; add `isNumeralSpelling` (UX-2)    | both repos                              | mechanical + aliases      | removing the naming trap from every future session                 |
| 9   | move `upperByte`/`upperBytes`/`isBlank` out of `basen` (UX-17)                                       | → `codec`'s ascii module or `lean-text` | 3 file moves, 2 imports   | `lean-text` will otherwise copy them                               |
| 10  | item 1 fixes `basen/README.md`'s false scope paragraph and adds the numeral + varint sections (UX-1) | `README.md`                             | prose                     | the only thing standing between a consumer and a wrong first guess |

**Items 1–4 are a single afternoon and they are seven theorems.** If they land before
`lean-ip` starts, `lean-ip` is a grammar and a spec-conformance proof. If they do not,
`lean-ip` will re-derive them in `Ipv4.lean`, `Ipv6.lean` and `Port.lean`, each time by
the same four-rewrite route I had to find by compile cycles, and **none of them will be
in the axiom gate** — which is exactly how the "a check is only as good as what enters
it" class gets a new layer, one level downstream of where nine rounds of adversarial
review have been looking.

---

## 8. Refuted / could not confirm

A refuted hypothesis is a result. These are hypotheses I formed and could **not**
sustain against the code.

- **"`decodeFull`'s `ConsumesByte` argument is burdensome for a leaf."** **Refuted.** For
  a fixed-width leaf it is one call — `countSuccConsumesByte Codec.byte byteConsumesByte 3`
  — and `isoConsumesByte`/`seqConsumesByte` compose. Measured
  (`codec/scratch/probe14-ip-whole.lean`), a 4-byte address decodes end-to-end in three
  lines. The burden is _real but narrow_: only `choice` lacks a lemma (UX-5). I had
  expected every composition to need a hand proof; only the n-ary alternation does.

- **"`decodeWhole` differs from `decodeFull` on some input, i.e. the wired fast path is
  not the spec."** **Refuted.** `decodeWhole_eq` says they are equal, and I measured
  equality on every input I built (`probe32-fullstep.lean`, `probe34-iso.lean`) —
  including the ambiguous two-arity description, where `decodeWhole` correctly returns
  the _two_-element split and `decodeFullArray` returns the one-element one. The
  fast/slow pair is sound; the trap is purely the third function (`decodeFullArray`).

- **"`RunThenTail.decodeFull`'s `head?` is a live defect like `decodeFullArray`'s."**
  **Refuted for the two instantiations in the package, and not provable in general.**
  I built a `RunThenTail` with a variable-width tail and could not make `head?` lose
  input, because `p.1.flatten ++ ts.flatten` reassembles the whole buffer whatever the
  split (`probe25-htail.lean`: correct on 3, 4, 5 and 6 bytes). So it is a
  _documentation_ gap (UX-12), not a defect — **which is why it is a SHOULD and not a
  MUST.** I could not construct a counterexample, and I state that rather than
  claiming one.

- **"`takeWhile` is the right combinator for UTF-8 continuations and it 'just works'."**
  **Refuted.** `decodeTakeWhile` returns all prefixes with the empty one first
  (`probe10-utf8.lean`). But the deeper result refuted the _premise_: a UTF-8 sequence's
  continuation count is fixed by the lead byte, so the right combinator is
  `count k (satisfy isCont)` — not `takeWhile` at all. And `k` is _dependent_ on the lead
  byte, which `Codec` cannot express (no `bind`), so the answer has to be a four-arm
  `alt`/`choice` with the class carried in each arm's `Iso`. **`takeWhile` does not fit
  UTF-8**, and I record that as a design conclusion rather than a defect: it fits
  LEB128's varint run, which is exactly what `Varint.lean` uses it for, and `basen` got
  that right.

- **"The pre-pass complicates; a consumer could not use case-insensitivity at all."**
  **Half-refuted.** It is usable — `upperHex` composed with `toNat 16` reads `"ffff"`
  correctly (`probe09b.lean`). What it does **not** do is compose _inside_ a `Codec`
  (UX-9), so it is usable at the whole-input boundary and not inside a multi-field
  grammar. My first hypothesis ("the pre-pass is broken for consumers") was too strong;
  the measured statement is "the mechanism has no composition operator".

- **"`numeralIso` is what a consumer should call."** **Refuted.** It is the _law_, not the
  API: its codomain is the `Normal` subtype, so a consumer must project `.raw` and
  re-prove. The API a consumer wants is `numeralText`/`readNumeralDigits` (in) and
  `ofNat` (out) — measured, `probe30-numeral.lean`. `numeralIso`'s role is that the
  round-trip law exists at all; calling it directly is wrong.

- **"`codec`'s `README.md` gate block is stale."** **Could not confirm, and out of
  scope.** I did not run `checks.gate-lines` (a long sandboxed build on a host at load
  ~40). The gate exists, `codec-drift-closure` landed it, and I state that I did not
  re-derive its greenness rather than assuming it.

- **"My IPv4 octet round-trip failure was a library defect."** **Refuted — it was mine.**
  `probe31-dotted.lean` decodes `"255"` to `none` from the _wired_ surface while
  `decodeArray` yields `(255, 3)`. I chased this through `decodeFull`,
  `decodeWholeBytes`, `decodeFullArrayRoot` and `decodeFullArrayFast` looking for a
  library bug, and found the cause in my own `octetIso`: the `apply` side rejected a
  value the `unapply` side never produced for that arity. **The library was right at
  every layer.** The _finding_ is that the divergence took four probes and was
  signposted by nothing (UX-7) — which is why it is recorded as a MUST about the
  missing roundtrip law and not as a defect in `decodeWhole`.

---

## Appendix — every probe, and what it settled

All under `scratch/` in the respective repos (gitignored).

| file                      | repo  | settled                                                                      |
| ------------------------- | ----- | ---------------------------------------------------------------------------- |
| `probe00.lean`            | codec | the exported entry-point signatures                                          |
| `probe01-ipv4.lean`       | basen | the `Iso.law` wall; `numeralText`'s behaviour on 8 vectors                   |
| `probe02-ip.lean`         | basen | `Iso.ofTotal` is a bijection constructor only                                |
| `probe05.lean`            | basen | `isDigitsOnly_ofNat`, 5 lines, all ingredients exist (UX-4)                  |
| `probe08-octet.lean`      | basen | **the 71-line proved octet `Codec (Fin 256)`**, `[propext, Quot.sound]`-only |
| `probe09c.lean`           | basen | `numeralText 16 "0007" = none` — wrong for RFC 3986 (UX-3)                   |
| `probe10-utf8.lean`       | basen | `decodeTakeWhile` all-prefixes, shortest first                               |
| `probe11-utf8.lean`       | basen | `Codec` cannot express lead-dependent arity (no `bind`)                      |
| `probe12/probe29`         | codec | `decodeArray` no dedup; `manyUpTo` empty-first                               |
| `probe14-ip-whole.lean`   | codec | the fixed-width wired path works in 3 lines                                  |
| `probe15-varint.lean`     | basen | a varint stream in 8 lines (best surface in the repos)                       |
| `probe16-surprises.lean`  | basen | `toNat [] = some 0`, `ofNat 0 = [48]`, `isCanonical "007" = false`           |
| `probe17/probe29`         | codec | `decodeFullArray` head-commits, measured                                     |
| `probe18-choice.lean`     | codec | **`choiceConsumesByte` does not exist**; 12 lines to supply (UX-5)           |
| `probe19-errors.lean`     | basen | six distinct failures → `none` (UX-8)                                        |
| `probe25-htail.lean`      | basen | `RunThenTail` `head?` is harmless for the value (UX-12 refutation)           |
| `probe31-dotted.lean`     | basen | the wired round-trip failure, and its cause in my glue                       |
| `probe36-iso3.lean`       | basen | a hand-written proved leaf `Iso`, 25 lines, half of it `law`                 |
| `probe37-e2e.lean`        | basen | end-to-end `Codec UInt8` + `decodeWholeOneBytes`; broken, silently           |
| `probe39-argmeaning.lean` | basen | `toNat 128` vs `varintValue`, 16384 apart (UX-18)                            |
| `probe40-discovery.lean`  | codec | the guessed names exist; `choiceConsumesByte` does not                       |
| `probe41-scope.lean`      | basen | **refutes `README.md:33`** (UX-1)                                            |
