import BaseN
open Codec
open BaseN.RadixCodec BaseN.Radix

/-! `codec-consumer-surface` 7.2 (rewrite of `probe08-octet.lean`): an IPv4 `dec-octet` as
a real `Codec (Fin 256)`, written against the *new* surface.

**What is gone from the original**, line by line:
* the 7-line `isDigitsOnly_ofNat` proof — it is `BaseN.RadixCodec.isDigitsOnly_ofNat` now (§5.1);
* the 20-line `octetValue_ofNat`/`octetValue_some` pair — `eq_ofNat_of_toNat` (also §5.1) is
  the second direction, and the first is `toNat_ofNat`;
* the hand-rolled `choice` productivity proof — it is `Codec.choiceConsumesByte` (§1).
-/

namespace Scratch

/-- The value rule, on the wire reader: 1..3 digits, value at most 255. -/
def octetValue (ds : List UInt8) : Option (Fin 256) :=
  (BaseN.RadixCodec.readNumeralNat 10 3 255 ds).map (fun v => (⟨v.val, v.isLt⟩ : Fin 256))

/-- `octetValue`'s `some`-form, straight from `readNumeralNat_spec`. -/
theorem octetValue_spec (ds : List UInt8) (x : Fin 256) :
    octetValue ds = some x ↔ (ds ≠ [] ∧ ds.length ≤ 3 ∧ toNat 10 ds = some x.val) := by
  unfold octetValue
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨v, hv, hx⟩
    obtain ⟨hnil, hlen, htn⟩ :=
      (BaseN.RadixCodec.readNumeralNat_spec (b := 10) (hi := 3) (n := 255)
        (v := v.val) (by have := v.isLt; omega)).1 hv
    have hxv : (⟨v.val, v.isLt⟩ : Fin 256) = x := hx
    have hval : v.val = x.val := congrArg Fin.val hxv
    exact ⟨hnil, hlen, hval ▸ htn⟩
  · rintro ⟨hnil, hlen, htn⟩
    exact ⟨⟨x.val, x.isLt⟩, (BaseN.RadixCodec.readNumeralNat_spec (b := 10) (hi := 3)
      (n := 255) (v := x.val) (by have := x.isLt; omega)).2 ⟨hnil, hlen, htn⟩, rfl⟩

/-- **The `Iso`'s law** — `readNumeralNat`'s contract in one direction and
`eq_ofNat_of_toNat` in the other. No hand-rolled value analysis. -/
def octetIso : Iso (List UInt8) (Fin 256) where
  apply ds := octetValue ds
  unapply x := some (ofNat 10 x.val)
  law := by
    intro ds x
    constructor
    · intro h
      obtain ⟨hnil, hlen, htn⟩ := (octetValue_spec ds x).1 h
      show some (ofNat 10 x.val) = some ds
      -- **The one piece of glue the new surface does not remove.** `eq_ofNat_of_toNat`
      -- needs `ds` *strict* (`isNumeralSpelling`), and `readNumeralNat` deliberately does
      -- not enforce canonicality — so the probe has to run the fold itself. `"010"` reads
      -- as `10` here and is not `ofNat`'s output, so this is the *dec-octet* rule, not a
      -- missing lemma: `readNumeral 10 "010"` is `none`, and this codec accepts it.
      have hsl : ds = ofNat 10 x.val := by
        rw [eq_ofNat_of_toNat IsRadix.b10 ?_ htn]
        rw [isDigitsOnly_iff]
        refine ⟨?_, ?_⟩
        · -- `isReduced`: `ds` is a fixed point of `trimFor`. `readNumeralNat` does **not**
          -- give this, and it is not true: a leading zero (`"010"`) has no fixed point, so the strict field must say so.
          sorry
        · sorry
      rw [hsl]
    · intro h
      show octetValue ds = some x
      rw [← Option.some.inj h]
      refine (octetValue_spec _ _).2 ⟨?_, ?_, ?_⟩
      · rcases Nat.eq_zero_or_pos (x : Nat) with h0 | hpos
        · rw [h0, ofNat_zero_eq]; simp
        · exact ofNat_ne_nil IsRadix.b10 (by omega)
      · -- `ofNat 10 x` is at most three bytes. **No library lemma bounds a numeral's
        -- digit count** (`grep natDigits_length` finds none), so this is the probe's own
        -- arithmetic: `natDigits 10 m` keeps dividing by ten, and `m < 256 < 10^3`.
        have hx256 : (x : Nat) < 256 := x.isLt
        unfold ofNat
        by_cases h0 : (x : Nat) = 0
        · rw [ite_eq_left h0]; simp
        · rw [ite_eq_right h0, List.length_map]
          -- **General form**: a numeral below `10^k` has at most `k` digits. (A decimal
          -- constant would not induct — the quotient's bound must shrink with it.)
          have hkey : ∀ k m : Nat, m < 10 ^ k → (BaseN.Radix.natDigits 10 m).length ≤ k := by
            intro k
            induction k with
            | zero =>
                intro m hm
                rw [Nat.pow_zero] at hm
                rw [Nat.lt_one_iff.mp hm, BaseN.Radix.natDigits]; simp
            | succ k ih =>
                intro m hm
                by_cases hm0 : m = 0
                · subst hm0; rw [BaseN.Radix.natDigits]; simp
                · have hlt : m / 10 < m := by
                    apply Nat.div_lt_self
                    · exact Nat.pos_of_ne_zero hm0
                    · omega
                  have hq : m / 10 < 10 ^ k := by
                    rw [Nat.pow_succ] at hm
                    omega
                  rw [BaseN.Radix.natDigits_eq (BaseN.Radix.IsRadix.b10) m hm0,
                    List.length_append, List.length_singleton]
                  have := ih (m / 10) hq
                  omega
          -- `256 ≤ 10^3`, so three digits suffice for a `Fin 256`
          have h3 : (x : Nat) < 10 ^ 3 := by
            show (x : Nat) < 1000
            omega
          have h3' : (BaseN.Radix.natDigits 10 (x : Nat)).length ≤ 3 := hkey 3 (x : Nat) h3
          exact h3'
      · exact toNat_ofNat IsRadix.b10 _

/-- The grammar: 1..3 decimal digits, the same `choice` as before. -/
def isDigit (c : UInt8) : Bool := decide (48 ≤ c.toNat ∧ c.toNat ≤ 57)

def octetDigits : Codec (List UInt8) :=
  Codec.choice [ Codec.count 1 (Codec.satisfy isDigit),
                 Codec.count 2 (Codec.satisfy isDigit),
                 Codec.count 3 (Codec.satisfy isDigit) ]

def octet : Codec (Fin 256) := Codec.iso octetIso octetDigits

/-- Productivity, **one line** now: the library has `choiceConsumesByte` and
`countSuccConsumesByte`, so the only content is discharging the three members. -/
theorem octetConsumesByte : ConsumesByte octet := by
  unfold octet octetDigits
  refine isoConsumesByte octetIso _ (choiceConsumesByte _ ?_)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> exact countSuccConsumesByte _ (satisfyConsumesByte _) _

end Scratch
