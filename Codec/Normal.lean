/- Copyright 2026 Department of Code LLC.
   SPDX-License-Identifier: AGPL-3.0-or-later -/

import Codec.Iso
import Codec.Codec

/-!
# Normal forms: the information-free-variation layer

A binary format often accepts more than one concrete spelling of the same value:
RFC 4648 §8 **permits** a Base16 *decoder* to accept both `6F` and `6f`, because the
case of a hexadecimal digit carries no information. It is a permission, not an
obligation — the standard's own text is _"Base 16 encoding does not require case
insensitivity; however, Base 16 decoders MAY accept lowercase letters."_ — so a
decoder rejecting `6f` is conformant, and an earlier revision of this paragraph said
the RFC *required* both cases (`codec-audit-round-eight` M-1 fixed that claim in
`README.md` and missed this module, which that page cites; corrected here in
`codec-audit-round-nine` §4). **The same shape covers
everything that is syntactically permitted and semantically inert** — a redundant
leading zero in a numeral (`"01"` names the same value as `"1"`, so it is padding,
not a digit), an overlong integer encoding, optional whitespace. In every case the
question "is `"01"` a second image of `1`?" has the same answer: no — it is a lax
*name* for the one canonical image, and the quotient below is what says so.
README `[D4]` answered the
paper's §3.1 remark ("the inverse invariant, read modulo equivalence classes") by
*capturing* a permitted run and re-emitting it verbatim, so that no `Iso` is
lossy. That conclusion is right, but its diagnosis was incomplete: the honest
object is not a relaxed law, it is a bijection with the **quotient of the concrete
syntax by the information-free variation**.

This module supplies that quotient as a *type*.

## The quotient lives in the object, not in the law

A partial isomorphism `Iso α β` (`Codec/Iso.lean`) is a bijection between two
types, with its inverse law carried as a **field**. Category theory puts a
quotient in the **object**; a relaxed law puts it in the **morphism** — and the
latter is exactly the prose invariant `[S1]` exists to abolish. So instead of
weakening `Iso.law` to hold "modulo equivalence classes", we name the quotient:

```
   Iso α (Normal S norm)
```

is an *ordinary* `Iso`, and every theorem about `Iso` — `Iso.trans`, `Iso.inverse`,
the roundtrip laws, `Unambiguous`, `Functional` — applies to it unchanged.

`Normal S norm` is the set of fixed points of `norm`, which for a total idempotent
`norm` is the quotient `S/~` where `s ~ t ↔ norm s = norm t`. Two facts make the
reification faithful rather than merely a subset, and both are proved below:
`fill nz s` reaches every normal form (`fill_surj`), and `norm` on a normal form is
the identity (`fill_fixed`).

## Why a subtype and not Lean's `Quotient`

`Quotient` is non-reducible: no law stated over it can be closed by `simp`/`rfl`,
and `Quot.sound` would enter the axiom gate of every law that touches it. For an
idempotent `norm` the fixed-point subtype is definitionally the same
quotient, keeps the library's "reduce and compute" proof discipline, and stays
`[propext, Quot.sound]`-only (in fact these lemmas report `[propext]` or no
axioms).

**No `Decidable` is required, and none is carried.** An earlier revision said "for
a **decidable** idempotent `norm`"; that describes an *intended instantiation*, not
a field of this structure. `Normalizer` has exactly one field (`idem`) — adding a
`Decidable` field would put a new hypothesis on the `fill`/`fixed` interface, which
is the opposite of the rationale just given for using a fixed-point subtype rather
than a quotient. Deciding the equality is something a *consumer* does when it needs
to compute; it is not part of the interface here.

## The laws: one on the arrow, one on the normalizer

This layer adds **no third law and weakens nothing**. `Iso.law` stays a field
holding unconditionally (untouched, in `Codec/Iso.lean`), and `Normalizer.idem`
states the normalizer is idempotent. The idempotence proof is carried in the
*structure*, not passed at each use: a per-call proof argument would make behaviour
depend on which witness a caller supplies, so two callers with different witnesses
for the same function would obtain only propositionally-equal results — the shape
`[S1]` exists to abolish.

`norm` is a **parameter** of `Normalizer`, not a projection field: with a
projection, `Normal S nz.norm` is opaque at the type level and every lemma needs a
cast; with a parameter, `Normal S norm` and `fill nz s` share one definitional
function.

## What this layer does NOT do

- **It is not an `Iso`.** `decodeNormal` is the normalizer composed *outside* an
  `Iso`. It has no inverse (`norm` is many-to-one), it accepts input the strict
  `Iso` rejects, and it must never be presented as a codec value or a combinator.
- **It does not touch `Unambiguous`/`Functional`.** Those are defined over
  `Codec α` (`Codec/Sound.lean`); this layer lives at the `Iso`, so there is no
  `Codec` for them to range over. The wrapper introduces no alternative results
  because `norm` is a *function* — that is a clarification of domain, not a
  theorem. Widening a decoder's input domain is constrained by the *canonicality*
  of encode, not by unambiguity.
- **A `Bytes n` instantiation preserves length by construction.** The normal formats
  below are stated over an abstract `S`, and **the layer itself is length-agnostic** —
  `norm : S → S` for any `S`, so a `List UInt8` normalizer that shortens its input
  typechecks perfectly (measured: `fun _ => []` is a legal `Normalizer (List UInt8)`).
  What cannot change the byte count is `norm : Bytes n → Bytes n`, which is the
  instantiation every *intended* format uses. An earlier revision of this bullet said
  "it preserves length by construction" and justified it with `norm : Bytes n → Bytes n`
  — a function the layer does not mention, and a claim about every instantiation that a
  `List` carrier refutes (`codec-audit-round-nine` review P4-N1/P4-N6, the third surviving
  site of that refuted spelling). Case folding fits.
  Collapsing a whitespace run does **not**: three blanks to one is not a
  `Bytes n → Bytes n` map, and that variation needs a different carrier rather than
  a different normalizer. It is deliberately out of this layer's scope.
- **A mixed grammar is normalised at the field, not at the buffer.** `decodeNormal`
  takes a `Normalizer S norm` and an `Iso α (Normal S norm)` over the **whole input**
  `S`, so it applies to a buffer and not to a **suffix** of one. Consider the grammar a
  hostname meets — a **hex group** beside a **case-sensitive leg**:

  ```
  addr := hexgroup "<" label      -- hexgroup: [0-9a-f]×2, case is NOT data
                                  -- label   : [A-Z][a-z]*,  case IS data
  ```

  `"6F<Ab"` and `"6f<Ab"` must decode alike (both name the byte `0x6F` followed by
  `"Ab"`), while the label's case is **data** — `"ab"` and `"AB"` are different
  hostnames. A `Normalizer` at the buffer folds the label too: measured, it rewrites
  the bytes of the case-sensitive leg, `[0x61, 0x62]` becoming `[0x41, 0x42]`. That is
  precisely the defect `UX-9` names, and it is why `basen-uppercase-prepass` grew a
  hand-rolled byte map at its boundary rather than reaching for `decodeNormal`.

  The answer is the quotient **per field**, at the field's own **fixed width**: the hex
  group is read through `Iso.fieldNormal` over `Normal (Bytes 2) upperBytes` (the
  case-fold `Normalizer` in this module), and the label is read with `satisfy` directly,
  with no normaliser at all. The length is unchanged by construction, which is the `Bytes
  n → Bytes n` case this layer already calls sound, so no separate length obligation
  arises. **The layer's scope statement is therefore "whole carrier, deliberate", not
  "whole carrier only"**: a consumer that needs the field case has a constructor for it
  (`openspec/reviews/UX-9-DECISION.md`; `codec-consumer-surface` §6).
- **It carries one concrete byte map and no format.** `[S3]` says core ships no concrete
  format, and `upperByte` below is not a violation of it — it is a **byte map**: it knows
  that `a`–`z` fold to `A`–`Z` and nothing about base 16, base 32 or any grammar that
  might use them. It lives here because the fold is the only concrete instantiation core
  needs for its own quotient layer to be testable, and because a consumer building a
  field-level `Iso` needs it **in `codec`** or it must re-write it (`UX-17`). The base-64
  exclusion is measured, in `../lean-basen`'s old home for it: case is *data* there, so
  the map is not a normaliser for that alphabet at all.

## The obligation on a codec that uses this layer

`decodeNormal` on the encoder's own output reproduces the value **only if the
encoder emits a normal form** — `norm s = s` for the encoded `s`. That hypothesis
is not free: without it the wrapper can consume input the strict `Iso` accepted and
make decoding *fail* on its own encoder's output. It is a per-instance obligation,
stated and discharged by each codec (`decodeNormal_of_fixed` is the reusable step).
-/


namespace Codec

/-! ## The quotient -/

/-- The **normal forms** of a normalizer: the quotient `S/~` of a concrete syntax by
the variation `norm` treats as information-free, reified as the fixed points of
`norm`.

`s ~ t ↔ norm s = norm t`, and `normal`/'s `raw` projection exhibits the bijection
with `S/~` — `fill_surj` shows every normal form is reached, so this is a bijective
copy of the quotient, not merely a subset of `S`. -/
structure Normal (S : Type) (norm : S → S) where
  /-- The concrete string this normal form came from (and equals, by `fixed`). -/
  raw : S
  /-- The quotient witness: a normal form is unchanged by `norm`. -/
  fixed : norm raw = raw

/-- Extensionality for `Normal S norm`: two normal forms are equal when their
`raw` strings are. The `fixed` fields agree by proof irrelevance. -/
@[ext]
theorem Normal.ext {S : Type} {norm : S → S} {f g : Normal S norm} (h : f.raw = g.raw) :
    f = g := by
  cases f
  cases g
  simp_all

/-- A normalizer and the one law it owes: idempotence.

`norm` is a **parameter**, not a field, so `Normal S norm` is definitionally the
same type wherever it appears. The law is carried by the *type* rather than passed
at each use — a per-call proof argument would let behaviour depend on which witness
a caller supplies. -/
structure Normalizer (S : Type) (norm : S → S) where
  /-- `norm` fixes its own output, which is what makes the fixed points a quotient. -/
  idem : ∀ x, norm (norm x) = norm x

/-! ## The canonical representative -/

/-- `fill nz s` presents `s` as a normal form: the canonical representative of its
equivalence class. Its `fixed` field is the idempotence law, so `fill` needs no
other hypothesis. -/
def fill {S : Type} {norm : S → S} (nz : Normalizer S norm) (s : S) : Normal S norm :=
  ⟨norm s, nz.idem s⟩

@[simp]
theorem fill_raw {S : Type} {norm : S → S} (nz : Normalizer S norm) (s : S) :
    (fill nz s).raw = norm s := rfl

/-- `norm ∘ fill = id` on the quotient. This is the fixed-point witness, not a
separate law: the property the paper states informally ("modulo equivalence
classes") follows from idempotence alone.

Note the asymmetry, which is the content of the whole layer: `fill ∘ norm` is *not*
the identity, because `norm` forgets which spelling it was given. -/
theorem fill_fixed {S : Type} {norm : S → S} (nz : Normalizer S norm) (s : S) :
    norm (fill nz s).raw = (fill nz s).raw :=
  (fill nz s).fixed

/-! ## Faithfulness of the reification -/

/-- **`fill` is surjective onto the normal forms**: every normal form is the
canonical representative of its own class. Together with `fill_fixed` this shows the
fixed-point subtype is a bijective copy of the quotient `S/~`, not merely a
subset — the reification is faithful. -/
theorem fill_surj {S : Type} {norm : S → S} (nz : Normalizer S norm) (f : Normal S norm) :
    fill nz f.raw = f := by
  apply Normal.ext
  rw [fill_raw]
  exact f.fixed

/-- Two spellings occupy the same quotient class exactly when they normalise
equally. The usable form of "one class, many spellings". -/
theorem fill_inj {S : Type} {norm : S → S} (nz : Normalizer S norm) (s t : S) :
    fill nz s = fill nz t ↔ norm s = norm t := by
  constructor
  · intro h
    simpa using congrArg Normal.raw h
  · intro h
    apply Normal.ext
    simpa using h

/-! ## The normalising decoder (not an `Iso`) -/

/-- The **normalising decoder**: `norm` composed *outside* an ordinary
`Iso α (Normal S norm)`.

This is the lossy half of the layer and it is deliberately **not** an `Iso`: it has
no inverse. **The loss is `fill`'s, not `norm`'s** — `fill` identifies every spelling
in one class, so `fill_inj` (above) says two inputs share a `Normal` exactly when they
normalise equally, and the map from classes to spellings has no inverse. `norm` being
many-to-one is what makes the quotient *exist*; a many-to-one function would be
injective on the quotient, which is the opposite of the problem. (The distinction is
the one `README [D4]` draws for `ignore`: a constancy is not a quotient, and the
converse. An earlier revision of this docstring blamed `norm`; corrected in
`codec-audit-round-nine` §4.) It accepts input the strict `Iso` itself rejects — that
is the entire point (the RFC allows a decoder to accept both cases; see this module's
header, where an earlier revision wrongly made that an obligation), and it is why it
must never be presented as a codec value, a combinator, or an inverse of the encoder.

It introduces no alternative results either: `norm` is a *function*, so one input
still yields at most one value. Widening the input domain is constrained by the
canonicality of `encode`, not by unambiguity. -/
def decodeNormal {S : Type} {α : Type} {norm : S → S} (nz : Normalizer S norm)
    (i : Iso α (Normal S norm)) (s : S) : Option α :=
  i.unapply (fill nz s)

/-- **The wrapper's law**, with its precondition: on an input that is already a
normal form, the wrapper agrees with the strict `Iso`. This is the reusable step for
the per-codec obligation below. -/
theorem decodeNormal_of_fixed {S : Type} {α : Type} {norm : S → S}
    (nz : Normalizer S norm) (i : Iso α (Normal S norm)) (s : S) (hfix : norm s = s) :
    decodeNormal nz i s = i.unapply ⟨s, hfix⟩ := by
  unfold decodeNormal
  rw [show fill nz s = ⟨s, hfix⟩ from Normal.ext (by simp [hfix])]

/-- **The obligation, and what it buys**: if the encoder emits a normal form
(`hfix`) and `apply` reaches it, the normalising decoder reproduces the value.

The hypothesis is *not* free and must be discharged per codec. Without it the
statement is false: `norm` applied before `unapply` can consume input the strict
`Iso` would have accepted, so a normalising decoder can fail on the encoder's own
output. This is the theorem that makes the layer useful — `fill_fixed` alone says
nothing about decoding. -/
theorem decodeNormal_encode {S : Type} {α : Type} {norm : S → S} (nz : Normalizer S norm)
    (i : Iso α (Normal S norm)) (x : α) (s : S) (hfix : norm s = s)
    (h : i.apply x = some ⟨s, hfix⟩) : decodeNormal nz i s = some x := by
  rw [decodeNormal_of_fixed nz i s hfix]
  exact (i.law x ⟨s, hfix⟩).1 h

/-! ## `Iso.fieldNormal`: the quotient at a **field**, not at the buffer

`decodeNormal` above normalises a **whole** `S`; a field of a mixed grammar is a
**suffix** of one, so it cannot reach `decodeNormal` at all. This section is that
case, and it is the thing `UX-9` measured the absence of: `Normal.lean`'s scope
statement was correct that the layer is whole-carrier and said nothing about taking
the quotient **per field**, which is what a hex group inside an address needs.

The constructor is `Iso.fieldNormal`, and it composes with the `Iso` layer rather
than with `Codec` — the consumer's field is an `Iso α (Normal (Bytes k) norm)`, used
at the field's own type inside a `seq`, with the case-sensitive legs read by
`satisfy` directly. Because a `Bytes k` field preserves its length by construction
(the instantiation the module header calls sound), the quotient is well formed and
needs no separate length obligation. The mixed-grammar worked example is in this
module's header.

**The hypothesis is the encoder's, not the law's.** `fieldNormal` takes an `Iso α
(Bytes k)` reading the field on **canonical spellings** plus `hfix` — *the encoder
emits a normal form* — which is exactly the per-codec obligation `decodeNormal_encode`
carries, stated here as a hypothesis because a field's strict `Iso` cannot prove it
for itself. The `Iso.law` is then **unconditional**: the quotient lives in the
object, so no law is relaxed. -/

namespace Iso

/-- **This fixed-width field is read modulo `norm`.** Given the strict reading `i : Iso
α (Bytes k)` and the encoder's normal-form obligation `hfix`, produce the reading into
the quotient `Normal (Bytes k) norm`. `apply` runs the strict `Iso` and presents its
output as a normal form (via `hfix`); `unapply` discards the spelling and runs the
strict inverse on the representative, which is what makes two spellings of one value
produce one `α`.

Deliberately **not** stated with a `Normalizer` instead of `hfix`: `idem` fixes
`norm (norm s) = norm s`, which does not make `apply` land on a fixed point, so the
`apply` half of the law is unprovable from it (measured — the `Normalizer`-only form
leaves `i.unapply (norm s) = some a` open for a plain `s`). The obligation is on what
the *encoder* emits, and that is `hfix`. -/
def fieldNormal {k : Nat} {norm : Bytes k → Bytes k}
    {α : Type} (i : Iso α (Bytes k))
    (hfix : ∀ (a : α) (s : Bytes k), i.apply a = some s → norm s = s) :
    Iso α (Normal (Bytes k) norm) where
  apply a :=
    match h : i.apply a with
    | some s => some (⟨s, hfix a s h⟩ : Normal (Bytes k) norm)
    | none => none
  unapply f := i.unapply f.raw
  law := by
    intro a f
    constructor
    · intro h
      split at h
      · rename_i s hs
        simp only [Option.some.injEq] at h
        subst h
        show i.unapply s = some a
        exact (i.law a s).1 hs
      · rename_i hs
        exact absurd h (by simp)
    · intro h
      have ha : i.apply a = some f.raw := (i.law a f.raw).2 h
      split
      · rename_i s hs
        have hsr : s = f.raw := by rw [hs] at ha; exact Option.some.inj ha
        subst hsr
        congr 1
      · rename_i hs
        rw [hs] at ha
        exact absurd ha (by simp)

/-- The constructor adds no second inverse: at a normal form, `fieldNormal`'s `unapply` is
the strict `Iso`'s applied to the representative. So a consumer can read, encode and read
again with the strict `Iso`'s own law and nothing else. -/
theorem fieldNormal_unapply {k : Nat} {norm : Bytes k → Bytes k} {α : Type}
    (i : Iso α (Bytes k))
    (hfix : ∀ (a : α) (s : Bytes k), i.apply a = some s → norm s = s)
    (f : Normal (Bytes k) norm) :
    (Iso.fieldNormal i hfix).unapply f = i.unapply f.raw :=
  rfl

/-- **`apply` lands only on canonical spellings.** Whatever a value encodes to through
`fieldNormal` is exactly what the strict `Iso` encoded it to, and that is a normal form.
This is the write-side fact `hfix` buys, and it has real content: the strict `Iso` alone
cannot state it, because it has no notion of `norm`. A consumer reads it as "the field's
encoder never emits a non-canonical spelling". -/
theorem fieldNormal_apply_canonical {k : Nat} {norm : Bytes k → Bytes k} {α : Type}
    (i : Iso α (Bytes k))
    (hfix : ∀ (a : α) (s : Bytes k), i.apply a = some s → norm s = s)
    (a : α) (f : Normal (Bytes k) norm)
    (h : (Iso.fieldNormal i hfix).apply a = some f) :
    ∃ s, i.apply a = some s ∧ norm s = s ∧ f.raw = s := by
  have h' : (match h : i.apply a with
             | some s => some (⟨s, hfix a s h⟩ : Normal (Bytes k) norm)
             | none => none) = some f := h
  split at h'
  · rename_i s hs
    have hf : (⟨s, hfix a s hs⟩ : Normal (Bytes k) norm) = f := Option.some.inj h'
    exact ⟨s, hs, hfix a s hs, by rw [← hf]⟩
  · exact absurd h' (by simp)

end Iso

/-! ## A concrete byte map: the ASCII case fold

Moved here from `../lean-basen` (`codec-consumer-surface` §6.1), which reverses
`basen-uppercase-prepass`'s archived D1 — and that decision **asked for the reversal**:
it put the fold in `basen` with the rider _"Revisit when a second one appears"_, because
promoting an abstraction on one instance is the trap that produced seven `:= rfl`
theorems in `basen-radix` §8.4. `UX-9` is the second instance: a hex group **inside a
mixed grammar** needs the fold at a **field**, and a consumer of `codec` cannot reach a
`basen`-internal function at all. `basen` re-exports every name below, so its imports
and its `upperNormalizer` instance are source-compatible.

**It is a byte map, not a format** (`[S3]`): nothing here knows a radix, a digit set or
a padding character. What it knows is that `a`–`z` carry no information in an alphabet
that spells them twice, which is true of RFC 4648's base 16 and base 32 and **false of
base 64** — `TWFu` and `twfu` are four different bytes, not one value in two
spellings. So the map is not a normaliser for that alphabet, and a base-64 consumer
must not reach for it.
-/

/-- `upperByte c` — the byte for `a`–`z` moved to `A`–`Z`; every other byte fixed. -/
def upperByte (c : UInt8) : UInt8 :=
  if 97 ≤ c.toNat ∧ c.toNat ≤ 122 then UInt8.ofNat (c.toNat - 32) else c

/-- The case fold lifted pointwise over a byte string. `Bytes n` in, `Bytes n` out —
that is what makes it usable as a **field** normaliser, and why the layer's length
objection does not bite here. -/
def upperBytes {n : Nat} (s : Bytes n) : Bytes n := fun i => upperByte (s i)

/-- On a byte that is **not** a lowercase letter, `upperByte` is the identity. Stated
as its own equation so callers never unfold `upperByte` at a `Bool`-valued `if`. -/
theorem upperByte_eq_self_of_not_lower (c : UInt8)
    (h : ¬ (97 ≤ c.toNat ∧ c.toNat ≤ 122)) : upperByte c = c := by
  unfold upperByte
  rw [ite_eq_right h]

/-- `upperByte`'s value, as the `if` it is defined by. -/
theorem upperByte_toNat (c : UInt8) :
    (upperByte c).toNat =
      (if 97 ≤ c.toNat ∧ c.toNat ≤ 122 then c.toNat - 32 else c.toNat) := by
  unfold upperByte
  by_cases h : 97 ≤ c.toNat ∧ c.toNat ≤ 122
  · have hlt : c.toNat - 32 < 256 := by omega
    rw [ite_eq_left h, ite_eq_left h, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt]
  · rw [ite_eq_right h]
    rw [ite_eq_right h]

/-- A lowercase byte is moved into the uppercase range. -/
theorem upperByte_lower (c : UInt8) (h : 97 ≤ c.toNat ∧ c.toNat ≤ 122) :
    (upperByte c).toNat = c.toNat - 32 :=
  by rw [upperByte_toNat, ite_eq_left h]

/-- **The fold is idempotent.** Uppercasing an already-uppercased byte is the
identity, so `upperBytes` is a normaliser in this module's sense and may be used with
`decodeNormal` or `Iso.fieldNormal`. -/
theorem upperByte_idem (c : UInt8) : upperByte (upperByte c) = upperByte c := by
  by_cases h : 97 ≤ c.toNat ∧ c.toNat ≤ 122
  · have hv := upperByte_lower c h
    exact upperByte_eq_self_of_not_lower (upperByte c) (by rw [hv]; omega)
  · exact congrArg upperByte (upperByte_eq_self_of_not_lower c h)

/-- `upperBytes` is idempotent, pointwise. -/
theorem upperBytes_idem {n : Nat} (s : Bytes n) :
    upperBytes (upperBytes s) = upperBytes s := by
  funext i
  exact upperByte_idem (s i)

/-- **The fixed-width case-fold `Normalizer`** — `Bytes n → Bytes n`, so the quotient
is well formed without a separate length obligation (the instantiation this module's
"What this layer does NOT do" calls sound). This is the normaliser a **field** of a
mixed grammar uses, through `Iso.fieldNormal`: the mixed-grammar worked example is in
this module's header, where a hex group is normalised and a case-sensitive leg is not.

`idem` is `upperBytes_idem`, which is `upperByte_idem` pointwise — the fold's own
idempotence, not a restatement about `Bytes`. Declared a `theorem` because `Normalizer`
has one `Prop` field, so the structure is a `Prop` (`basen` declared it the same way,
and this name is the one it re-exports). -/
theorem upperNormalizer {n : Nat} : Normalizer (Bytes n) upperBytes where
  idem := upperBytes_idem

end Codec
