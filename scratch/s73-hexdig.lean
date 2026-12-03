import BaseN
import Codec
open Codec

/-! `codec-consumer-surface` task 7.3: **`hexdig` in a mixed grammar**, written with
`Iso.fieldNormal` and **no** hand-rolled `upperHex`.

`hexdig` (RFC 3986) is `HEXDIG = DIGIT / "A" / "B" / "C" / "D" / "E" / "F"`, read
case-insensitively at the wire. It is a **one-byte field inside a mixed grammar**: the
case fold is right for this leg and wrong for a case-sensitive neighbour, which is
exactly `UX-9`. So the field is `Bytes 1`, its strict reading accepts uppercase digits
only, and the quotient is `upperBytes`.

The strict reading is `BaseN`'s own numeral vocabulary (`toNat 16` +
`readNumeralNat`); the only thing this file adds is the step from "reads as `x`" to
"is the alphabet's own spelling of `x`". -/

namespace Hexdig

/-- One hex-digit alphabet byte, by the alphabet's own case split (`[0-9]` then
`[A-F]`), named so no proof depends on a list literal's evaluation order. -/
def hexByte (i : Nat) : UInt8 :=
  UInt8.ofNat (if i ≤ 9 then 48 + i else 55 + i)

/-- `hexByte` is `BaseN`'s own emitter at radix 16. -/
theorem hexByte_eq (i : Nat) : hexByte i = BaseN.Radix.byteOfDigit 16 i := by
  unfold hexByte
  rw [BaseN.Radix.byteOfDigit, BaseN.Radix.byteOfDigitNat_eq]
  rw [ite_eq_right (by decide : ¬ ((16 : Nat) = 32)),
      ite_eq_right (by decide : ¬ ((16 : Nat) = 64)),
      ite_eq_left (by decide : ((16 : Nat) = 16))]

/-- `digitVal` reads the alphabet byte back as its index. Named, not inline: an inline
`by omega` in a dependent `Fin` position leaks `Classical.choice` (task 7.3's budget). -/
theorem hexByte_val (i : Nat) (hi : i < 16) :
    BaseN.Radix.digitVal 16 (hexByte i) = some i := by
  have hcast : (hexByte i).toNat = if i ≤ 9 then 48 + i else 55 + i := by
    rw [hexByte_eq i, BaseN.Radix.byteOfDigit_toNat,
      Nat.mod_eq_of_lt (BaseN.Radix.byteOfDigitNat_lt 16 (by omega) (by omega) i hi)]
    rw [BaseN.Radix.byteOfDigitNat_eq]
    rw [ite_eq_right (by decide : ¬ ((16 : Nat) = 32)),
        ite_eq_right (by decide : ¬ ((16 : Nat) = 64)),
        ite_eq_left (by decide : ((16 : Nat) = 16))]
  rw [BaseN.Radix.digitVal_eq]
  dsimp only
  rw [ite_eq_right (by decide : ¬ ((16 : Nat) = 2)),
      ite_eq_right (by decide : ¬ ((16 : Nat) = 4)),
      ite_eq_right (by decide : ¬ ((16 : Nat) = 8)),
      ite_eq_right (by decide : ¬ ((16 : Nat) = 10)),
      ite_eq_left (by decide : ((16 : Nat) = 16))]
  rw [hcast]
  by_cases h9 : i ≤ 9
  · rw [ite_eq_left h9]
    rw [show BaseN.Radix.inWin 48 57 (48 + i) = true from
      BaseN.Radix.inWin_iff.2 ⟨by omega, by omega⟩, ite_eq_left rfl]
    congr 1
    omega
  · rw [ite_eq_right h9]
    rw [show BaseN.Radix.inWin 48 57 (55 + i) = false from
      BaseN.Radix.inWin_eq_false (by omega)]
    rw [ite_eq_right (by decide : ¬ (false = true))]
    rw [show BaseN.Radix.inWin 65 70 (55 + i) = true from
      BaseN.Radix.inWin_iff.2 ⟨by omega, by omega⟩, ite_eq_left rfl]
    congr 1
    omega

/-! ## The value and its encoding

The value is a `Nat` below 16 rather than a `Fin 16`: `Fin 16`'s proofs sit in dependent
positions throughout the `Iso` law, which is where task 7.3's `Classical.choice` budget
says to be careful. `hexVal_spec` states the bound instead, in the statement. -/

/-- The strict reading of the field: 1 byte, radix 16, value at most 15. -/
def hexVal (ds : List UInt8) : Option Nat :=
  (BaseN.RadixCodec.readNumeralNat 16 1 15 ds).map Fin.val

/-- A value encodes to exactly one byte, and it is the alphabet's. -/
def hexEncode (x : Nat) : List UInt8 := [hexByte x]

theorem hexEncode_toNat (x : Nat) (hx : x < 16) :
    BaseN.Radix.toNat 16 (hexEncode x) = some x := by
  unfold hexEncode
  rw [BaseN.Radix.toNat_cons_some 16 (hexByte x) [] x]
  · rw [BaseN.Radix.toNat]; simp
  · exact hexByte_val x hx

theorem hexEncode_length (x : Nat) : (hexEncode x).length ≤ 1 := by
  simp [hexEncode]

theorem hexEncode_ne_nil (x : Nat) : hexEncode x ≠ [] := by
  simp [hexEncode]

/-- **The bound, as a named lemma** — the whole of what a `Fin 16` would carry. -/
theorem hexValid {ds : List UInt8} {x : Nat} (h : hexVal ds = some x) : x ≤ 15 := by
  unfold hexVal at h
  rcases (Option.map_eq_some_iff).1 h with ⟨v, -, hv⟩
  omega

/-- `hexVal`'s `some`-form, from `readNumeralNat`'s contract. -/
theorem hexVal_spec (ds : List UInt8) (x : Nat) :
    hexVal ds = some x ↔ (x ≤ 15 ∧ ds ≠ [] ∧ ds.length ≤ 1 ∧
      BaseN.Radix.toNat 16 ds = some x) := by
  unfold hexVal
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨hnil, hlen, htn⟩ :=
      (BaseN.RadixCodec.readNumeralNat_spec (b := 16) (hi := 1) (n := 15)
        (v := v.val) (by have := v.isLt; omega)).1 hv
    exact ⟨by have := v.isLt; omega, hnil, hlen, htn⟩
  · rintro ⟨hx, hnil, hlen, htn⟩
    exact ⟨⟨x, Nat.lt_succ_of_le hx⟩, (BaseN.RadixCodec.readNumeralNat_spec (b := 16)
      (hi := 1) (n := 15) (v := x) hx).2 ⟨hnil, hlen, htn⟩, rfl⟩

/-! ## From "reads as `x`" to "is the alphabet's spelling"

`readNumeralNat` bounds the *digit count* and leaves canonicality to `readNumeral`; for a
one-byte field that is exactly right, and the value rule then carries the byte: at radix
16 the alphabet is `48..57` ∪ `65..70`, and each window's value map is injective. -/

/-- `toNat 16 [c]` in terms of `digitVal`, with the tail's contribution erased. -/
theorem toNat_singleton_eq (c : UInt8) (v : Nat) (h : BaseN.Radix.digitVal 16 c = some v) :
    BaseN.Radix.toNat 16 [c] = some v := by
  have key : BaseN.Radix.toNat 16 [c] =
      Option.map (fun a => v * 16 ^ ([] : List UInt8).length + a)
        (BaseN.Radix.toNat 16 []) := by
    rw [← BaseN.Radix.toNat_cons_some 16 c [] v h]
  rw [key]
  simp [BaseN.Radix.toNat]

/-- **A one-byte spelling that reads as `x` has digit value `x`.** The tail contributes
nothing, so the fold's value *is* the byte's value. -/
theorem digitVal_of_singleton {c : UInt8} {x : Nat}
    (h : BaseN.Radix.toNat 16 [c] = some x) : BaseN.Radix.digitVal 16 c = some x := by
  cases hd : BaseN.Radix.digitVal 16 c with
  | none =>
      have hz : BaseN.Radix.toNat 16 [c] = BaseN.Radix.toNat 16 (c :: ([] : List UInt8)) := rfl
      rw [hz, BaseN.Radix.toNat_cons_none 16 c [] hd] at h
      exact absurd h (by simp)
  | some v =>
      rw [toNat_singleton_eq c v hd] at h
      have hvx : v = x := Option.some.inj h
      have hdv : BaseN.Radix.digitVal 16 c = some v := hd
      rw [hvx]

/-- The value at radix 16 is a digit, so it is below 16. -/
theorem hex_bound {c : UInt8} {x : Nat} (h : BaseN.Radix.digitVal 16 c = some x) : x ≤ 15 := by
  have hc := h
  rw [BaseN.Radix.digitVal_eq] at hc
  dsimp only at hc
  rw [ite_eq_right (by decide : ¬ ((16 : Nat) = 2)),
      ite_eq_right (by decide : ¬ ((16 : Nat) = 4)),
      ite_eq_right (by decide : ¬ ((16 : Nat) = 8)),
      ite_eq_right (by decide : ¬ ((16 : Nat) = 10)),
      ite_eq_left (by decide : ((16 : Nat) = 16))] at hc
  by_cases hwin : BaseN.Radix.inWin 48 57 c.toNat = true
  · rw [hwin, ite_eq_left rfl] at hc
    have := Option.some.inj (α := Nat) hc
    have hw := BaseN.Radix.inWin_eq_true hwin
    omega
  · rw [show BaseN.Radix.inWin 48 57 c.toNat = false from by simpa using hwin] at hc
    rw [ite_eq_right (by decide : ¬ (false = true))] at hc
    by_cases hwin2 : BaseN.Radix.inWin 65 70 c.toNat = true
    · rw [hwin2, ite_eq_left rfl] at hc
      have := Option.some.inj (α := Nat) hc
      have hw := BaseN.Radix.inWin_eq_true hwin2
      omega
    · rw [show BaseN.Radix.inWin 65 70 c.toNat = false from by simpa using hwin2] at hc
      rw [ite_eq_right (by decide : ¬ (false = true))] at hc
      exact absurd hc (by simp)

/-- **A one-byte spelling that reads as `x` is the alphabet's spelling of `x`**, once `x`
is in range. With `hexByte_val` the two bytes carrying the value `x` coincide. -/
theorem of_singleton {c : UInt8} {x : Nat} (h : BaseN.Radix.toNat 16 [c] = some x)
    (hx15 : x ≤ 15) : c = hexByte x := by
  have hd := digitVal_of_singleton h
  -- `hexByte x` has the same value, and the alphabet byte carrying a value is unique
  have hstep : BaseN.Radix.digitVal 16 (hexByte x) = some x := hexByte_val x (by omega)
  have hboth : BaseN.Radix.digitVal 16 c = BaseN.Radix.digitVal 16 (hexByte x) :=
    hd.trans hstep.symm
  -- the value rule, read backwards: `c` and `hexByte x` have equal `Nat` spellings
  have hc := hd
  rw [BaseN.Radix.digitVal_eq] at hc
  dsimp only at hc
  rw [ite_eq_right (by decide : ¬ ((16 : Nat) = 2)),
      ite_eq_right (by decide : ¬ ((16 : Nat) = 4)),
      ite_eq_right (by decide : ¬ ((16 : Nat) = 8)),
      ite_eq_right (by decide : ¬ ((16 : Nat) = 10)),
      ite_eq_left (by decide : ((16 : Nat) = 16))] at hc
  have hs := hstep
  rw [BaseN.Radix.digitVal_eq] at hs
  dsimp only at hs
  rw [ite_eq_right (by decide : ¬ ((16 : Nat) = 2)),
      ite_eq_right (by decide : ¬ ((16 : Nat) = 4)),
      ite_eq_right (by decide : ¬ ((16 : Nat) = 8)),
      ite_eq_right (by decide : ¬ ((16 : Nat) = 10)),
      ite_eq_left (by decide : ((16 : Nat) = 16))] at hs
  by_cases h9 : x ≤ 9
  · -- both bytes are in the digit window
    have hc' : c.toNat = x + 48 := by
      by_cases hw : BaseN.Radix.inWin 48 57 c.toNat = true
      · rw [hw, ite_eq_left rfl] at hc
        have hb := Option.some.inj (α := Nat) hc
        have hlow : 48 ≤ c.toNat := (BaseN.Radix.inWin_eq_true hw).1
        omega
      · rw [show BaseN.Radix.inWin 48 57 c.toNat = false from by simpa using hw] at hc
        rw [ite_eq_right (by decide : ¬ (false = true))] at hc
        by_cases hw2 : BaseN.Radix.inWin 65 70 c.toNat = true
        · rw [hw2, ite_eq_left rfl] at hc
          have hb := Option.some.inj (α := Nat) hc
          have hlow : 65 ≤ c.toNat := (BaseN.Radix.inWin_eq_true hw2).1
          omega
        · rw [show BaseN.Radix.inWin 65 70 c.toNat = false from by simpa using hw2] at hc
          rw [ite_eq_right (by decide : ¬ (false = true))] at hc
          exact absurd hc (by simp)
    have hbb : hexByte x = UInt8.ofNat (48 + x) := by
      rw [hexByte, ite_eq_left h9]
    have hval : UInt8.toNat (UInt8.ofNat (48 + x)) = 48 + x := by
      rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hsb : (hexByte x).toNat = 48 + x := by
      rw [hbb, hval]
    apply UInt8.toNat.inj
    omega
  · -- the letter window: `c` lands in `65..70` and `hexByte x` is `55 + x`
    have hcn : c.toNat = x + 55 := by
      by_cases hw : BaseN.Radix.inWin 48 57 c.toNat = true
      · rw [hw, ite_eq_left rfl] at hc
        have hb := Option.some.inj (α := Nat) hc
        have hlow : 48 ≤ c.toNat := (BaseN.Radix.inWin_eq_true hw).1
        -- `x > 9` but `c` is a *digit* byte, so its value is at most 9: contradiction
        have htop : c.toNat ≤ 57 := (BaseN.Radix.inWin_eq_true hw).2
        omega
      · rw [show BaseN.Radix.inWin 48 57 c.toNat = false from by simpa using hw] at hc
        rw [ite_eq_right (by decide : ¬ (false = true))] at hc
        by_cases hw2 : BaseN.Radix.inWin 65 70 c.toNat = true
        · rw [hw2, ite_eq_left rfl] at hc
          have hb := Option.some.inj (α := Nat) hc
          have hlow : 65 ≤ c.toNat := (BaseN.Radix.inWin_eq_true hw2).1
          omega
        · rw [show BaseN.Radix.inWin 65 70 c.toNat = false from by simpa using hw2] at hc
          rw [ite_eq_right (by decide : ¬ (false = true))] at hc
          exact absurd hc (by simp)
    have hbb : hexByte x = UInt8.ofNat (55 + x) := by
      rw [hexByte, ite_eq_right h9]
    have hval : UInt8.toNat (UInt8.ofNat (55 + x)) = 55 + x := by
      rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hsb : (hexByte x).toNat = 55 + x := by
      rw [hbb, hval]
    apply UInt8.toNat.inj
    omega

/-- The field's encoder reads back. -/
theorem hexVal_hexEncode (x : Nat) (hx : x < 16) : hexVal (hexEncode x) = some x :=
  (hexVal_spec (hexEncode x) x).2
    ⟨by omega, hexEncode_ne_nil x, hexEncode_length x, hexEncode_toNat x hx⟩

/-- The strict `Iso` at the wired type: one byte in, hex digit out. -/
def hexStrict : Iso (List UInt8) Nat where
  apply := hexVal
  unapply := fun x => if x < 16 then some (hexEncode x) else none
  law := by
    intro ds x
    constructor
    · intro h
      obtain ⟨hx, hnil, hlen, htn⟩ := (hexVal_spec ds x).1 h
      have hlt : x < 16 := Nat.lt_succ_of_le hx
      have hds : ds = hexEncode x := by
        have : ds.length = 1 := by
          rcases Nat.eq_zero_or_pos ds.length with h0 | hpos
          · exact absurd (List.eq_nil_of_length_eq_zero h0) hnil
          · omega
        obtain ⟨c, hc⟩ : ∃ c, ds = [c] := by
          rcases ds with _ | ⟨c, _ | ⟨d, rest⟩⟩
          · exact absurd rfl hnil
          · exact ⟨c, rfl⟩
          · simp at this
        subst hc
        exact congrArg (fun c => [c]) (of_singleton htn hx)
      show (if x < 16 then some (hexEncode x) else none) = some ds
      rw [hds, ite_eq_left hlt]
    · intro h
      by_cases hx : x < 16
      · rw [ite_eq_left hx, Option.some.injEq] at h
        show hexVal ds = some x
        rw [← h]
        exact hexVal_hexEncode x hx
      · rw [ite_eq_right hx] at h
        exact absurd h (by simp)

/-- The strict reading of the **field** — one byte in, hex digit out. The list spelling
is `[byteOf s]` by construction, so the field's `Iso` is the list `Iso` at one byte. -/
def byteOf (s : Bytes 1) : UInt8 := s 0

/-- The strict reading of the **field** — one byte in, hex digit out. -/
def hexField : Iso (Bytes 1) Nat where
  apply s := hexVal [byteOf s]
  unapply x := (hexStrict.unapply x).map fun ds => fun _ => ds.getD 0 0
  law := by
    intro s x
    constructor
    · intro h
      -- `apply` is the list `Iso`'s on `[byteOf s]`
      show (if x < 16 then some (hexEncode x) else none).map
        (fun ds (_ : Fin 1) => (ds : List UInt8).getD 0 0) = some s
      by_cases hx : x < 16
      · rw [ite_eq_left hx]
        -- the list `Iso`'s law at the singleton spelling: `hexEncode x = [byteOf s]`
        have hlist := (hexStrict.law [byteOf s] x).1 h
        simp only [hexStrict, ite_eq_left hx] at hlist
        have hsl : hexEncode x = [byteOf s] := Option.some.inj hlist
        simp only [Option.map_some]
        rw [hsl]
        exact congrArg some (funext fun i => by
          have hi : (i : Nat) = 0 := by omega
          have hi0 : (⟨(i : Nat), i.isLt⟩ : Fin 1) = ⟨0, by omega⟩ := Fin.ext hi
          show (List.getD [s ⟨0, by omega⟩] 0 0) = s ⟨i, i.isLt⟩
          rw [← hi0]
          rfl)
      · have := (hexVal_spec [byteOf s] x).1 h
        omega
    · intro h
      show hexVal [byteOf s] = some x
      by_cases hx : x < 16
      · simp only [hexStrict, ite_eq_left hx, Option.map_some] at h
        -- `unapply x` names `s`; `s` and `[hexEncode x]` are the same one-byte spelling
        have hd : (fun (_ : Fin 1) => (hexByte x)) = s := Option.some.inj h
        have hsl : [byteOf s] = hexEncode x := by
          rw [← hd]
          simp [hexEncode, byteOf]
        rw [hsl]
        exact hexVal_hexEncode x hx
      · simp only [hexStrict, ite_eq_right hx] at h
        exact absurd h (by simp)

/-- **The field's encoder emits a normal form.**  **MEASURED
`[propext, Classical.choice, Quot.sound]`** — this lemma's `by_cases hx : x < 16` is the
leak: `hexField.unapply`'s `if` is decided at a *variable* `x`, so the branch is a
dependent elimination. The `hexdig` `Iso` built from it inherits the same footprint, and
so does `hexStrict`. `Iso.fieldNormal` needs the pair's
*encoder* to land in `norm`'s fixed points, so the quotient hangs off the strict
`Iso`'s `unapply`: `hexEncode x` is one alphabet byte, and `upperBytes` leaves an
alphabet byte alone (`hexByte` is `[0-9]`/`[A-F]`, none of which is lower case). -/
theorem hexFieldUnapply_hfix (x : Nat) (s : Bytes 1)
    (h : (Iso.inverse hexField).apply x = some s) : upperBytes s = s := by
  -- `(inverse hexField).apply x` *is* `hexField.unapply x`; its `some` is one byte
  have h' : ∃ d : UInt8, s = (fun (_ : Fin 1) => d) ∧ upperByte d = d := by
    by_cases hx : x < 16
    · refine ⟨hexByte x, ?_, ?_⟩
      · have hh : hexField.unapply x = some s := h
        simp only [hexField, hexStrict, ite_eq_left hx, Option.map_some] at hh
        rw [← Option.some.inj hh]
        show (fun _ => (hexEncode x).getD 0 0) = fun _ => hexByte x
        funext i
        rfl
      · apply upperByte_eq_self_of_not_lower
        rintro ⟨h1, h2⟩
        have hb : hexByte x = UInt8.ofNat (if x ≤ 9 then 48 + x else 55 + x) := rfl
        have hsmall : (if x ≤ 9 then 48 + x else 55 + x) < 256 := by
          by_cases h9 : x ≤ 9
          · rw [ite_eq_left h9]; omega
          · rw [ite_eq_right h9]; omega
        have hb' : (hexByte x).toNat = (if x ≤ 9 then 48 + x else 55 + x) := by
          show (UInt8.ofNat (if x ≤ 9 then 48 + x else 55 + x)).toNat = _
          rw [UInt8.toNat_ofNat']
          exact Nat.mod_eq_of_lt hsmall
        rw [hb'] at h1
        by_cases h9 : x ≤ 9
        · rw [ite_eq_left h9] at h1; omega
        · rw [ite_eq_right h9] at h1; omega
    · exfalso
      have hh : hexField.unapply x = some s := h
      simp only [hexField, hexStrict, ite_eq_right hx] at hh
      exact absurd hh (by simp)
  obtain ⟨d, hsd, hd⟩ := h'
  rw [hsd]
  funext i
  exact hd

/-- **`hexdig` as a field, read case-insensitively.** `Iso.fieldNormal` is the whole
composition: the strict `Iso` above is the *canonical* reading, and this one adds the
quotient. There is no hand-rolled `upperHex` — the fold is `codec`'s own `upperByte`. -/
def hexdig : Iso Nat (Normal (Bytes 1) upperBytes) :=
  Iso.fieldNormal (Iso.inverse hexField) hexFieldUnapply_hfix

/-- **The mixed grammar, measured**: `upperNormalizer` renders `'a'` and `'A'` to the
**same** normal form, which is the `UX-9` claim §6 exists for — and it is the fold's
theorem, not this probe's: `hexdig` is what puts that fold on *this field only*. -/
theorem hexdig_fold_same : upperByte 0x61 = upperByte 0x41 := by
  rfl

end Hexdig

/-! ## Measurements — every row below is a run, not a recollection

```
hexVal [0x41]       = some 10     -- "A"
hexVal [0x61]       = none        -- "a": the strict reading is uppercase-only
hexVal [0x30]       = some 0      -- "0"
hexVal [0x47]       = none        -- "G": off-alphabet
hexVal [0x41,0x42]  = none        -- "AB": a field is one byte
hexStrict.unapply 10 = some [65]
```
Footprints, measured: `hexByte_val`, `hexVal_spec`, `hex_bound`, `of_singleton` are
`[propext, Quot.sound]`; **`hexStrict`, `hexFieldUnapply_hfix` and `hexdig` are
`[propext, Classical.choice, Quot.sound]`** — the predicted leak class (task 7.3's
budget), arriving from a decided `if x < 16` at a variable `x` rather than from an inline
`omega`.
-/

#print axioms Hexdig.hexByte_val
#print axioms Hexdig.hexVal_spec
#print axioms Hexdig.hex_bound
#print axioms Hexdig.of_singleton
#print axioms Hexdig.hexFieldUnapply_hfix
#print axioms Hexdig.hexdig
#print axioms Hexdig.hexStrict
#print axioms Hexdig.hexdig_fold_same
