# Design

## Context

See `proposal.md` — Why. The measurements that shape every decision below, taken
2026-11-24 against `../lean-basen`:

| fact                                              | value                                                                                                 | how measured                                                                     |
| ------------------------------------------------- | ----------------------------------------------------------------------------------------------------- | -------------------------------------------------------------------------------- |
| bases with `elem` + `ConsumesByte` already proved | **7 of 7**                                                                                            | `grep -o 'def [A-Za-z0-9]*Elem'` / `theorem [A-Za-z0-9]*ConsumesByte` per module |
| `Run` values in the package today                 | **1** (`hexRun`, `Base16.lean:274`)                                                                   | `grep "Run UInt8 :=" BaseN/*.lean`                                               |
| `Run`'s element type                              | polymorphic (`Run α`)                                                                                 | `BaseN/Common.lean:483`                                                          |
| `Run.decodeFull`                                  | the inherited whole-input decoder                                                                     | `BaseN/Common.lean:492`                                                          |
| padded whole-input decoders                       | `decodeFullB32` (`Base32.lean:1273`), `decodeFullB64` (`Base64.lean:870`), both `Option (List UInt8)` | `grep`                                                                           |
| padded pair's `ConsumesByte`                      | `b32BlockConsumesByte` / `b64BlockConsumesByte` both exist                                            | `grep`                                                                           |
| `toNat 10 "010"`                                  | `some 10` — **lax**                                                                                   | `#eval` in a scratch probe                                                       |
| `toNat 10 "10"`                                   | `some 10`                                                                                             | same probe                                                                       |
| `toNat 10 " 1"`                                   | `none` — blank is not a digit                                                                         | same probe                                                                       |
| the canonicaliser                                 | `trimFor` (`RadixCodec.lean:778`), `normF` (`:1917`), `numeralIso` (`:1967`)                          | `grep`                                                                           |

The probe is the load-bearing measurement: it establishes that `toNat` is **lax**
and that the quotient distinction lives only inside `trimFor`. Every decision
below follows from that, and a plan that assumed `toNat` rejected would have
produced a `Codec`-shaped design for an object that is not one.

The probe was a throwaway (`scratch/`, deleted). Nothing in this change depends
on re-running it; the expectation above is what the implementer checks against.

## Goals / Non-Goals

**Goals**

- Seven `Run` values, so `Run.decodeFull r n s` is one call shape for every base.
- The padded pair's composed `Run`, with its decoder proved **equal** to the
  committed `decodeFullB32`/`decodeFullB64`.
- A strict numeral reader whose contract is a biconditional against the lax fold.
- One source enumerating the seven `Run` values, asserted by length and members.

**Non-Goals**

- No `Codec`/`lean-codec` edit. Not one file under `Codec/`.
- No probe of `takeWhile` vs UTF-8 or `alt` vs an IPv6 grammar. Deferred out of
  this change deliberately (proposal, "Why not a probe first").
- No `Base` enum, no radix dispatcher.
- No `cli` binary.
- No change to `toNat`, `trimFor`, `normF`, `numeralIso` or any existing law.

## Decisions

### D1 — `Run` values are records over proved parts, never new proofs

Five of the six new `Run` values are one-line records:

```lean
def bitRun : Run UInt8 := { elem := bitElem, step := bitConsumesByte }
```

**Why not derive them.** `Run` has no constructor that could compute `step` from
`elem`; `ConsumesByte elem` is a proposition about the element's shape and each
base proves it separately (`bitConsumesByte`, `quartetConsumesByte`, …). A `Run`
value that took only an element would either have to invent the witness or carry
it as an obligation at every call site — which is the defect this change removes.

**Why not a `Run.ofElem` taking an implicit witness.** It would move the same
argument to a different bracket. A caller cannot supply `ConsumesByte` without
already knowing which base it holds, so the "one call shape" property survives,
but the value no longer _names_ the base — and the enumeration in D4 would have
nothing to enumerate. A named value per base is both the uniform entry and the
enumerable thing.

**Why `hexRun` is not moved.** It is already correct and already at
`Base16.lean:274`. It is re-declared beside the others for the enumeration's sake
only if the enumeration needs them co-located; the default is to leave it where
it is and let the enumeration module import it. A file move is a diff that
touches a proved module for no behavioural gain.

### D2 — The padded pair gets a `RunThenTail`, because `Run`'s codomain is wrong for it

**RESOLVED 2026-11-24, by measurement. The original decision (shape (b), a `Run`-shaped
value) was FALSIFIED.** This section records the measurement, not a preference.

#### The measurement that decides it

`Run.decodeFull` is `Codec.decodeFull r.elem r.step n s : Option (List α)`
(`BaseN/Common.lean:492`). The padded bases' element is `Codec (List UInt8)`
(`b64BlockElem`, `Base64.lean:448`). Therefore a `Run (List UInt8)`'s `decodeFull` has
type **`Option (List (List UInt8))` — a list of blocks** — while the committed
`decodeFullB64 : {n : Nat} → Bytes n → Option (List UInt8)` returns a **byte** list
(`#check` on both, this session).

So the delta spec's sentence "for the padded pair it is the same" was **false of the
type**, not merely awkward. No spelling of the call fixes that; only overriding the
projection could, and:

- a structure **extending** `Run` **inherits** the projection — `rfl`-proved that
  `@Run.decodeFull (List UInt8) b64Ext.toRun n s = Codec.decodeFull b64BlockElem
b64BlockConsumesByte n s`, i.e. still the block run
  (`scratch/es-3.1-run-cannot-carry-composition.lean`);
- overriding would need `decodeFull`, **`encode`** and **`rel`** — three of the four
  interpretations — because `Run.encode` is `encodeRepeat elem` while `encodeB64` is
  `b64Split_ofBytes` + `encodeRepeat` + tail. A structure with every implementation
  field overridden is a different type wearing `Run`'s constructor, not a
  generalisation of it.

#### Chosen: shape (a), `RunThenTail`, with the element and witness **flattened**

```lean
structure RunThenTail (α : Type) where
  elem : Codec α
  step : ConsumesByte elem
  tail : Codec α
  htail : ConsumesByte tail
  arity : Nat            -- the tail holds at most this many elements
```

Its `decodeFull` is the composition by definition, and both instantiations prove
**equal to the committed decoders by `rfl`**, `[propext, Quot.sound]`-only — measured
in `scratch/es-3.1-runthen-tail-rfl.lean`
(`b64ThenTail_decodeFull`, `b32ThenTail_decodeFull`).

**The flattening is load-bearing.** A first attempt held `blocks : Run α` as a field;
the projections then do not reduce and `decodeFull r.blocks`/`decodeFull r.tail` both
fail to close. Flattening `elem` and `step` directly into the structure is what makes
the `rfl` go through. **Do not "tidy" this into a nested `Run` field.**

#### Why not (b), stated as precedent rather than as taste

This package has **already answered "must every run shape be a `Run`?" with no**.
`varintRun` (`BaseN/Varint.lean:129`) is a plain
`List UInt8 → Option (List UInt8 × UInt8)` recursion, deliberately not a `Run` value,
and `basen-varint-radix`'s archived `design.md` records that an earlier draft asserted
it was `Run`-shaped and that this was **an error to correct**. The repo's established
idiom for "the whole-input shape needs more than the repetition" is _a named function
that composes_ — `decodeHexFold` (`Base16.lean:682`) is `Run.decodeFull hexRun` after a
pre-pass, a bespoke entry point beside `Run` rather than a widened one. `RunThenTail` is
that idiom with a bundle to carry the arity commitment.

#### The cost, paid honestly, and what changes in the spec

The spec's "one call shape" claim becomes **two true statements**:

1. **five fixed-width bases: one `Run` value, one call — `Run.decodeFull r n s`;**
2. **the padded pair: a named `RunThenTail` entry whose decoder is _proved equal_ to
   `decodeFullB{32,64}`** — not the same call, but the same function, reached by a call
   that names the base and nothing else.

The enumeration therefore becomes **two asserted lists** (§3.5), each length- and
member-asserted. Under one list this is structurally impossible: the element types
differ, _and_ the two decoders' codomains differ.

**What this costs:** a consumer holding "some base" cannot write one call without a
sum/closure; it must know which shape it holds. Accepted because the alternative buys
uniformity _of spelling_ by making `Run`'s type lie about what it returns.

### D3 — The strict reader: two named predicates, and the contract is the **`some`-form**

**REVISED 2026-11-24. The contract this section originally stated is FALSE, and the
measurement that shows it is below.** `numeralText b ds : Option Nat` is still the right
object shape (not an `Iso`, not a `Codec` — those grounds are unchanged and at the end of
this section); what changed is the _contract_ and the _number of predicates_.

#### The measurement

Run against the built library this session (radix 10; `'7'` is `[55]`, `' 7'` is
`[32,55]`, `'007'` is `[48,48,55]`):

| input   | `trimFor 10` | `toNat 10` |
| ------- | ------------ | ---------- |
| `"7"`   | `some [55]`  | `some 7`   |
| `"007"` | `some [55]`  | `some 7`   |
| `" 7"`  | `some [55]`  | **`none`** |
| `"  7"` | `some [55]`  | **`none`** |
| `""`    | `none`       | `some 0`   |
| `"0"`   | `some [48]`  | `some 0`   |

Three facts follow, and each kills one candidate contract:

1. **`trimFor` absorbs leading blanks** (`" 7"` → `[55]`), so the live spec's
   "three spellings are one value" scenario **is** satisfied and `README.md:1017`
   (`trimFor 10 "  7" -> some [55]`) **is correct**. An earlier session mis-typed the
   byte vector as `[32,53,55]` (`" 57"`) and briefly believed the README was wrong.
   It is not. **This is why the rule is "the command wins", not "the command confirms".**
2. **`"007"` IS canonical under `trimFor`** — it collapses to `[55]`. So a contract
   stated as `numeralText b ds = toNat b ds ↔ trimFor b ds = some ds` is false on
   `"007"` (left `none`, right `some [55] = some [48,48,55]` is `False`). **That is the
   input the reader exists to reject**, so the false form cannot be the contract at all.
3. **`toNat` rejects a leading blank** (`" 7"` → `none`) while `trimFor` accepts it.
   So `trimFor`'s domain is strictly _larger_ than `toNat`'s.

#### The contract: the `some`-form

```lean
theorem numeralText_spec (hr : IsRadix b) :
  numeralText b ds = some n ↔ trimFor b ds = some ds ∧ toNat b ds = some n
```

Equivalently, by `trimFor_idem`, `numeralText b ds = some n ↔ trimFor b ds = some ds ∧
toNat b ds = some n` reduces to _"the normaliser accepts it, and the lax fold yields
exactly this number"_. **Take the `some`-form, not an `isSome` form**: `isSome` on both
sides is satisfied by `none`/`none`, which hides which number is produced.

Consequence, falling out rather than added as a case: **`""` is rejected**
(`trimFor b [] = none` while `toNat b [] = some 0`).

#### Two predicates, because one name cannot mean two things

- **`isCanonical b ds := trimFor b ds = some ds`** — the canonical-form predicate.
  This is `basen`'s own semantics: the quotient's image.
- **`isDigitsOnly b ds`** — canonical **and** containing no blank. This is a
  _numeral-internal_ fact ("the spelling uses only alphabet bytes"), stated as such.

`numeralText` uses **`isDigitsOnly`**, because that is what a text parser wants and it is
the conservative default: it rejects `" 7"` as well as `"007"` as well as `""`.

**The two must be named separately and related by a theorem**
(`isDigitsOnly → isCanonical`), because `" 7"` is a genuine fork: `basen`'s quotient
says it denotes `7` (information-free leading whitespace, and `trimFor` proves it),
while a wire-format grammar says a blank is not in the alphabet. **Neither is "stricter";
they are different predicates.** Naming one `numeralText` and letting callers guess is
the `[D9]` "two predicates, no coercion" cost paid again in the opposite direction.

#### Why `basen` does not name it after RFC 3986

`lean-ip` needs `"010"` rejected — **`isCanonical` already does that**
(`trimFor 10 "010"` collapses to `[49,48] ≠ [48,49,48]`), and `isDigitsOnly` inherits it.
What `lean-ip` adds is "no whitespace in a dec-octet", which is a fact about **RFC 3986's
`dec-octet` production**, not about `basen`'s numeral quotient. `[S3]`/`[W5]` put concrete
formats in their own packages; `basen` implements RFC 4648 plus its own base-2/4/8/10
specs and must not silently acquire a URI grammar. So the predicate is named for what it
is (`isDigitsOnly`) and `lean-ip` cites the RFC when it _chooses_ it.

#### Unchanged: why a function and not an `Iso` or a `Codec`

**Not an `Iso`:** the reader is not injective on the raw syntax (`"007"` has no image),
so its inverse law would be the lax law plus a guard — weaker than `numeralIso`, which is
already proved. **Not a `Codec`:** a numeral's length is not bounded by the description,
so the natural `Codec` encoding is the `relRepeat` triple, which returns a run where
`lean-ip` wants a `Nat`.

### D4 — The enumeration: one list for the five, a second for the padded pair

**AMENDED 2026-11-24 — §2 landed with the five-list only; §3 adds the second.**

Landed (§1–§2, `BaseN/RunInstances.lean`):
`runInstances : List (String × Sigma (fun α => Run α))` over the five fixed-width bases,
with `runInstances_names` (a `rfl` against the literal `["bit","quartet","oct","dig","hex"]`),
`runInstances_length` (`= 5`) and `runInstances_members` (the value at each index is _that_
base's `Run`). The preferred `Sigma` shape worked; **the `List Nat` fallback was not
needed.**

**§3 adds a second asserted list for the padded pair**, because under D2 they are
`RunThenTail`, not `Run` — one list over both types is impossible without a sum. The
second list mirrors the first's three laws:
`runThenTailInstances` + `_names` + `_length` (`= 2`) + `_members`.

**Why two lists and not one sum-typed list.** A sum would let a `Run` value masquerade in
the `RunThenTail` slot or vice versa; two lists keep each shape's membership law exact.
The cost is that "every base has an entry" is now a claim about two lists — so §3.5 also
adds a **cross-list** law asserting the two lists' names are disjoint and together cover
exactly the seven known bases.

**Why the existential at all.** Without it, "the five have a `Run`" is a docstring claim —
the exact defect this repository has closed repeatedly (a completeness claim that fails
silently). With it, deleting `octRun` fails the build (mutation-tested in §2.2).

**What `runInstances_members` does and does not catch** (learned the hard way, recorded in
the file): it fires when a list _slot_ and the named constant beside it diverge. It does
**not** catch a mutation made _inside_ a `Run` value, because both sides read the same
constant. Its docstring now says so; an earlier revision claimed otherwise.

### D5 — Every new public declaration lands pinned in the same commit

The repository's rule: a `BaseN` theorem with no `#guard_msgs` block and no
`gatedNames` entry makes the gate red. Every `Run` value and every new theorem
gets both in the commit that adds it, plus its `Axioms.lean` header-constant
update. There is no partial state.

**This is why the task breakdown has a hard stop after the five unpadded `Run`
values**: that is the last point where the gate is green and the work is
self-contained.

## Risks / Trade-offs

**Both risks that gated §3/§4 have now FIRED and been resolved — see D2 and D3.** What
remains is the risk of _implementing them wrongly_, not of them being wrong.

- **[D2's `rfl` is more than `rfl` in practice]** → Mitigation: measured, not assumed.
  `scratch/es-3.1-runthen-tail-rfl.lean` proves both instantiations by `rfl`,
  `[propext, Quot.sound]`-only, **only with `elem`/`step` flattened into the structure**.
  A nested `blocks : Run α` field was tried and does not reduce. Copy the probe; do not
  re-derive the shape.

- **[D2 tempts an edit to `Common.Run`]** → **Refused, and now unnecessary.** If the
  implementer finds themselves wanting one, that is a signal they are rebuilding shape
  (b), which D2 falsifies. Stop and re-read D2.

- **[The enumeration's two lists drift apart]** → Mitigation: D4's cross-list law (§3.5)
  asserts disjointness and exactly-seven coverage. Without it, two lists are two chances
  to under-count.

- **[D3's contract is stated in the wrong form]** → This defect already shipped once:
  `↔ trimFor b ds = some ds` is false on `"007"`. Mitigation: D3's `some`-form is the
  contract; `tasks.md` 4.1 proves it on the **six** literal rows before `numeralText` is
  defined. If it fails, **report the counterexample, do not weaken the statement**.

- **[The `" 7"` measurement is miscopied]** → **Already happened, twice**, in one session:
  once by a worker (`"007"` claimed to survive `trimFor`; it does not) and once by the
  owner agent (byte vector mistyped as `[32,53,55]`, which is `" 57"`, making a correct
  README look wrong). Mitigation: derive literal byte vectors from `String.toList` in the
  same probe, never by hand. `' 7'` is `[32,55]`; `'7'` is `[55]`.

- **[Scope creep into a `codec` change]** → Mitigation: the proposal names the
  `takeWhile`/`alt` probe as out of scope. A `codec` problem discovered here is recorded
  in `tasks.md` §3.5's Findings section and **not acted on**.

- **[Two-repo commit hazard]** → Mitigation: code commits go to `../lean-basen`, planning
  and spec to this repo, per part. Neither session ends half-committed.

## Migration Plan

`basen`'s public surface only grows. No existing value, law, signature or import
changes, so a consumer on the current surface is unaffected — there is no
migration.

Rollback: each part is its own commit and its own task group; reverting the last
commit restores the prior gate line. The only irreversible step is the spec sync
at archive, and that is checked scenario-by-scenario against the live requirement
before it happens (the archive hazard).

## Open Questions

None that would change the specs or the task breakdown. D2's mechanism and D4's
list shape are the two things left to the implementer's measurement, and both are
stated above with their fallbacks and with what "report instead of improvise"
means.
