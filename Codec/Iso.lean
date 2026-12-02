/- Copyright 2026 Department of Code LLC.
   SPDX-License-Identifier: AGPL-3.0-or-later -/

/-!
# Partial isomorphisms

This file defines `Iso`, the category of partial isomorphisms, following
Rendel & Ostermann's *Invertible Syntax Descriptions* (§3.1, §5.1). A partial
isomorphism between types `α` and `β` is a pair of partial functions

    apply   : α → Option β
    unapply : β → Option α

together with a *proof* that they are inverses:

    law : ∀ a b, apply a = some b ↔ unapply b = some a

Unlike the paper, where the inverse invariant is prose, the law is a **field**,
so an `Iso` without its proof cannot be constructed. This is the requirement
"invertibility by construction".
-/

universe u v w

/-- A partial isomorphism between `α` and `β`, carrying its inverse law as a
field. `apply a = some b` holds exactly when `unapply b = some a`. -/
structure Iso (α : Type u) (β : Type v) where
  /-- The forward direction, partial. -/
  apply : α → Option β
  /-- The backward direction, partial. -/
  unapply : β → Option α
  /-- The inverse law: the two directions agree on their domains. -/
  law : ∀ a b, apply a = some b ↔ unapply b = some a

namespace Iso

/-- `Option.bind` evaluates to `some z` exactly when the outer option is `some x`
and the continuation maps `x` to `some z`. -/
theorem bind_eq_some {α : Type u} {β : Type v} (o : Option α) (f : α → Option β)
    (z : β) : o.bind f = some z ↔ ∃ x, o = some x ∧ f x = some z := by
  constructor
  · intro h
    cases o with
    | none => simp at h
    | some x =>
        refine ⟨x, rfl, ?_⟩
        simpa using h
  · intro h
    rcases h with ⟨x, rfl, hx⟩
    simpa using hx

/-- `(if p then some x else none) = some y` iff `p` holds and `x = y`. -/
theorem ite_some_eq_some {α : Type u} {p : Prop} [Decidable p] (x y : α) :
    (if p then some x else none) = some y ↔ p ∧ x = y := by
  by_cases h : p <;> simp [h]

/-- Apply the inverse law left-to-right. -/
theorem apply_eq_some_of_unapply (i : Iso α β) {a : α} {b : β}
    (h : i.unapply b = some a) : i.apply a = some b :=
  (i.law a b).2 h

/-- Apply the inverse law right-to-left. -/
theorem unapply_eq_some_of_apply (i : Iso α β) {a : α} {b : β}
    (h : i.apply a = some b) : i.unapply b = some a :=
  (i.law a b).1 h

/-- **A total bijection is an `Iso` — the constructor every fixed-width leaf needs.**

`Iso`'s fields are partial (`apply : α → Option β`), and its `law` is an `↔` over
both directions. That is the right shape for the *theory*, but writing a concrete
leaf codec (a 2-byte little-endian integer, a base-N element, a bit-field) does not
need partiality at all: it needs a pair of mutually inverse total functions. Before
this constructor the only way to say that was to fill three fields by hand and
close an `↔` — measured at ~40 lines of `UInt8`/`UInt16` coercion lemmas for a
single 2-byte integer codec. The leaves themselves live downstream (`lean-basen`,
`lean-text`): `[S3]` keeps this package free of concrete formats, so what belongs
here is the constructor, not an example of it.

`ofTotal f g : Iso α β` is total in both directions (`some ∘ f`, `some ∘ g`), and
its `law` is discharged from the two round-trip equations.

Note what it deliberately does **not** do: it gives no way to express a *partial*
leaf (one that rejects some inputs), because both of its round trips are total and a
rejecting leaf is not a bijection. **`Iso.ofPartial` below is that constructor** — two
partial functions and their two domain-restricted halves — so the two forms are
complementary rather than redundant, and this note is the boundary between them. -/
def ofTotal {α : Type u} {β : Type v} (f : α → β) (g : β → α)
    (hgf : ∀ a, g (f a) = a) (hfg : ∀ b, f (g b) = b) : Iso α β where
  apply a := some (f a)
  unapply b := some (g b)
  law := by
    intro a b
    constructor
    · rintro h
      have hb : f a = b := by simpa using h
      subst hb
      show some (g (f a)) = some a
      rw [hgf]
    · rintro h
      have ha : g b = a := by simpa using h
      subst ha
      show some (f (g b)) = some b
      rw [hfg]

/-- **The leaf form: a pair of partial functions that are inverse *on their domains*.**

`ofTotal` is the bijection form — it asks for two **total** round trips, and no rejecting
leaf is a bijection (`"256"` is rejected by an octet, `"g"` by a hex group). The leaf's
proof has a different shape: a partial `apply` and a partial `unapply`, each inverted
**where it is defined**. This constructor takes `Iso.law` split into its two usable
halves, so a leaf writes one direction per side instead of one case split per pair.

**What this does and does not save, stated precisely.** It does **not** remove a
hypothesis: `Iso.law` is `∀ a b, apply a = some b ↔ unapply b = some a`, and the two
arguments here are exactly that biconditional's halves. What it removes is the
**`constructor`/`intro`/`rstrip` boilerplate** every leaf was rewriting — the two halves
are the two round trips a leaf proves anyway, at the type it proves them at.

Deliberately **not** `ofTotal`-shaped with an extra case: a `∀ a b` hypothesis that only
applies on one side of an `Option` match is what consumers were writing by hand
(`UV-10`, `openspec/reviews/api-consumer-fit.md`). -/
def ofPartial {α : Type u} {β : Type v} (f : α → Option β) (g : β → Option α)
    (hl : ∀ a b, f a = some b → g b = some a)
    (hr : ∀ a b, g b = some a → f a = some b) : Iso α β where
  apply := f
  unapply := g
  law := fun a b => ⟨hl a b, hr a b⟩

/-- `ofPartial`'s forward direction is the function it was given. -/
@[simp] theorem ofPartial_apply {α : Type u} {β : Type v} (f : α → Option β)
    (g : β → Option α) (hl : ∀ a b, f a = some b → g b = some a)
    (hr : ∀ a b, g b = some a → f a = some b) (a : α) :
    (ofPartial f g hl hr).apply a = f a :=
  rfl

/-- `ofPartial`'s backward direction is the function it was given. -/
@[simp] theorem ofPartial_unapply {α : Type u} {β : Type v} (f : α → Option β)
    (g : β → Option α) (hl : ∀ a b, f a = some b → g b = some a)
    (hr : ∀ a b, g b = some a → f a = some b) (b : β) :
    (ofPartial f g hl hr).unapply b = g b :=
  rfl

/-- **`ofPartial` is inverse on its domain** — the leaf's own roundtrip, in the
direction a rejecting leaf can prove: whatever the forward direction accepts comes back
unchanged. **Axiom-free** — measured by `#print axioms`, and the gate's stated-footprint
arm is what corrected an earlier draft that guessed at this line. -/
theorem ofPartial_roundtrip {α : Type u} {β : Type v} (f : α → Option β)
    (g : β → Option α) (hl : ∀ a b, f a = some b → g b = some a)
    (hr : ∀ a b, g b = some a → f a = some b) {a : α} {b : β}
    (h : (ofPartial f g hl hr).apply a = some b) :
    (ofPartial f g hl hr).unapply b = some a :=
  (ofPartial f g hl hr).law a b |>.1 h

/-! ## Category structure -/

/-- `Iso` is a category: identity is the total isomorphism `some`. -/
def id (α : Type u) : Iso α α where
  apply a := some a
  unapply b := some b
  law := by
    intro a b
    constructor <;> intro h <;> simpa using h.symm

/-- Kleisli composition `f ≫ g` (apply `f` then `g`). -/
def trans {α : Type u} {β : Type v} {γ : Type w} (f : Iso α β) (g : Iso β γ) :
    Iso α γ where
  apply a := Option.bind (f.apply a) g.apply
  unapply c := Option.bind (g.unapply c) f.unapply
  law := by
    intro a c
    constructor
    · intro h
      rcases (bind_eq_some (f.apply a) g.apply c).1 h with ⟨b, hf, hg⟩
      have hgu : g.unapply c = some b := g.unapply_eq_some_of_apply hg
      have hfu : f.unapply b = some a := f.unapply_eq_some_of_apply hf
      exact (bind_eq_some (g.unapply c) f.unapply a).2 ⟨b, hgu, hfu⟩
    · intro h
      rcases (bind_eq_some (g.unapply c) f.unapply a).1 h with ⟨b, hg, hf⟩
      have hga : g.apply b = some c := g.apply_eq_some_of_unapply hg
      have hfa : f.apply a = some b := f.apply_eq_some_of_unapply hf
      exact (bind_eq_some (f.apply a) g.apply c).2 ⟨b, hfa, hga⟩

@[inherit_doc Iso.trans]
infixr:80 " ≫ " => Iso.trans

/-! ## Product bifunctor -/

/-- The product bifunctor `×`: maps two isos onto the components of a tuple. -/
def prod {α : Type u} {β : Type v} {γ : Type u} {δ : Type v}
    (i : Iso α β) (j : Iso γ δ) : Iso (α × γ) (β × δ) where
  apply p := Option.bind (i.apply p.1) fun b => Option.bind (j.apply p.2) fun d => some (b, d)
  unapply q := Option.bind (i.unapply q.1) fun a => Option.bind (j.unapply q.2) fun c => some (a, c)
  law := by
    intro p q
    constructor
    · intro h
      rcases (bind_eq_some (i.apply p.1) (fun b => Option.bind (j.apply p.2) (fun d => some (b, d))) q).1 h with
        ⟨b, hib, hb⟩
      rcases (bind_eq_some (j.apply p.2) (fun d => some (b, d)) q).1 hb with ⟨d, hjd, hbd⟩
      have hq : (b, d) = q := by simpa using hbd
      subst q
      have hi : i.unapply b = some p.1 := i.unapply_eq_some_of_apply hib
      have hj : j.unapply d = some p.2 := j.unapply_eq_some_of_apply hjd
      exact (bind_eq_some (i.unapply b) (fun a => Option.bind (j.unapply d) (fun c => some (a, c))) p).2
        ⟨p.1, hi, (bind_eq_some (j.unapply d) (fun c => some (p.1, c)) p).2 ⟨p.2, hj, rfl⟩⟩
    · intro h
      rcases (bind_eq_some (i.unapply q.1) (fun a => Option.bind (j.unapply q.2) (fun c => some (a, c))) p).1 h with
        ⟨a, hia, ha⟩
      rcases (bind_eq_some (j.unapply q.2) (fun c => some (a, c)) p).1 ha with ⟨c, hjc, hac⟩
      have hp : (a, c) = p := by simpa using hac
      subst p
      have hi : i.apply a = some q.1 := (i.law a q.1).2 hia
      have hj : j.apply c = some q.2 := (j.law c q.2).2 hjc
      exact (bind_eq_some (i.apply a) (fun b => Option.bind (j.apply c) (fun d => some (b, d))) q).2
        ⟨q.1, hi, (bind_eq_some (j.apply c) (fun d => some (q.1, d)) q).2 ⟨q.2, hj, rfl⟩⟩

/-- **The product bifunctor's characterisation**: `prod i j` applies componentwise.

This is `Iso.prod`'s **law**, and it exists because the paper's `×` was the one
`Iso`-valued definition the gate could not see. `Iso.prod` states its `law` field at
the definition site, as every `Iso` literal does, but a structure-field proof is
invisible to the definition-coverage gate's mention proxy — so before this theorem it
sat outside the universe entirely (`codec-audit-round-five` §1, R6-01).

`Iso.commute`/`Iso.associate` are allowlisted with the "correctness is the `law`
field" reason; this one is *not* allowlisted, because it is named in `README [S1]`'s
unconditional-iso list and a reader told that list is complete must be able to find a
theorem about each entry. Either both halves succeed or the whole apply is `none`. -/
theorem prod_apply_eq_some {α : Type u} {β : Type v} {γ : Type u} {δ : Type v}
    (i : Iso α β) (j : Iso γ δ) (p : α × γ) (q : β × δ) :
    (prod i j).apply p = some q ↔ i.apply p.1 = some q.1 ∧ j.apply p.2 = some q.2 := by
  show (Option.bind (i.apply p.1) fun b => Option.bind (j.apply p.2) fun d => some (b, d)) =
    some q ↔ _
  rw [bind_eq_some]
  constructor
  · rintro ⟨b, hib, hb⟩
    rw [bind_eq_some] at hb
    obtain ⟨d, hjd, hbd⟩ := hb
    have hq : (b, d) = q := by simpa using hbd
    subst hq
    exact ⟨hib, hjd⟩
  · rintro ⟨hib, hjd⟩
    exact ⟨q.1, hib, (bind_eq_some _ _ _).2 ⟨q.2, hjd, rfl⟩⟩

/-- The backward direction of `Iso.prod`, mirroring `prod_apply_eq_some`. -/
theorem prod_unapply_eq_some {α : Type u} {β : Type v} {γ : Type u} {δ : Type v}
    (i : Iso α β) (j : Iso γ δ) (q : β × δ) (p : α × γ) :
    (prod i j).unapply q = some p ↔ i.unapply q.1 = some p.1 ∧ j.unapply q.2 = some p.2 := by
  show (Option.bind (i.unapply q.1) fun a => Option.bind (j.unapply q.2) fun c => some (a, c)) =
    some p ↔ _
  rw [bind_eq_some]
  constructor
  · rintro ⟨a, hia, ha⟩
    rw [bind_eq_some] at ha
    obtain ⟨c, hjc, hac⟩ := ha
    have hp : (a, c) = p := by simpa using hac
    subst hp
    exact ⟨hia, hjc⟩
  · rintro ⟨hia, hjc⟩
    exact ⟨p.1, hia, (bind_eq_some _ _ _).2 ⟨p.2, hjc, rfl⟩⟩

/-! ## Structural isomorphisms: products -/

/-- Products associate: `α × (β × γ) ↔ (α × β) × γ`. -/
def associate {α : Type u} {β : Type u} {γ : Type u} :
    Iso (α × β × γ) ((α × β) × γ) where
  apply a := some ((a.1, a.2.1), a.2.2)
  unapply a := some (a.1.1, (a.1.2, a.2))
  law := by
    intro a b
    rcases a with ⟨a, b2, c⟩
    rcases b with ⟨⟨a', b'⟩, c'⟩
    constructor
    · intro h
      simp at h
      rcases h with ⟨⟨h1, h2⟩, h3⟩
      subst a
      subst b2
      subst c
      rfl
    · intro h
      simp at h
      rcases h with ⟨h1, ⟨h2, h3⟩⟩
      subst a
      subst b2
      subst c
      rfl

/-- Products commute: `α × β ↔ β × α`. -/
def commute {α : Type u} {β : Type u} : Iso (α × β) (β × α) where
  apply a := some (a.2, a.1)
  unapply b := some (b.2, b.1)
  law := by
    intro a b
    rcases a with ⟨a1, a2⟩
    rcases b with ⟨b2, b1⟩
    constructor
    · intro h
      simp at h
      rcases h with ⟨h1, h2⟩
      subst a1
      subst a2
      rfl
    · intro h
      simp at h
      rcases h with ⟨h1, h2⟩
      subst a1
      subst a2
      rfl

/-- `()` is the right unit: `α ↔ α × ()`. -/
def unit {α : Type u} : Iso α (α × Unit) where
  apply a := some (a, ())
  unapply b := some b.1
  law := by
    intro a b
    rcases b with ⟨b, u⟩
    cases u
    constructor
    · intro h
      simp at h
      subst a
      rfl
    · intro h
      simp at h
      subst b
      rfl

/-! ## Structural isomorphisms: predicates and singletons -/

/-- `element x` is the partial iso between `Unit` and the singleton `{x}`.

**Public API, no in-tree caller.** Nothing in this repository builds one — the
base leaves a downstream author writes are `Codec.byte`/`Codec.satisfy` — but it is
kept rather than deleted because two anchors cite it by name:

* `README [D8]` names `Iso.element` and `Iso.subset` together as the two places
  where the paper's `Eq`/`Bool` checks became `[DecidableEq α]`/`[DecidablePred p]`
  — the decidable-witness departure;
* `README [S1]` names it in the unconditional-iso list, and its parenthetical notes
  that `[DecidableEq α]` is an instance argument rather than an isomorphism premise.

(`codec-audit-round-five` R6-31 reported that `[D8]` names only the paper's
constructors and never `Iso.element`; that was **refuted on inspection** — `[D8]`'s
opening sentence names both `Iso.element` and `Iso.subset` verbatim. The retention
reason stands, and the two anchors are the ones to re-check if either is renumbered.) -/
def element {α : Type u} [DecidableEq α] (x : α) : Iso Unit α where
  apply _ := some x
  unapply b := if b = x then some () else none
  law := by
    intro a b
    constructor
    · intro h
      -- some x = some b, so b = x
      have hbx : b = x := by simpa using h.symm
      simp [hbx]
    · intro h
      -- (if b = x then some () else none) = some a
      by_cases hbx : b = x
      · subst b
        simp at h
        rfl
      · simp [hbx] at h

/-- `subset p` is the identity iso restricted to elements satisfying `p`.

**Public API, no in-tree caller** — see `Iso.element`, which carries the same note
and the same reason (`[D8]`'s decidable-witness argument is about these two). -/
def subset {α : Type u} {p : α → Prop} [DecidablePred p] : Iso α α where
  apply x := if p x then some x else none
  unapply x := if p x then some x else none
  law := by
    intro a b
    constructor
    · intro h
      by_cases hpa : p a
      · have hab : a = b := by simpa [hpa] using h
        subst b
        simp [hpa]
      · simp [hpa] at h
    · intro h
      by_cases hpa : p a
      · have h' : p b ∧ b = a := (ite_some_eq_some b a).1 h
        have hba : b = a := h'.2
        subst a
        simp [hpa]
      · rcases (ite_some_eq_some b a).1 h with ⟨hpb, hba⟩
        subst a
        contradiction

/-- **`subset p`'s domain law**: it accepts exactly the elements satisfying `p`.

`Iso.subset` is a **partial** iso, and for a partial iso the `law` field is vacuous as
an obligation — `apply x = if p x then some x else none` satisfies it by construction
whatever `p` is. What a caller needs is the **domain**, and it is stated here so the
definition-coverage check's mention proxy can see it
(`codec-audit-round-five` R6-07, design §D5). The file's allowlist reason "correctness
is the `law` field" was read as covering this one, and for the partial isos it does
not. -/
theorem subset_apply_eq_some_iff {α : Type u} {p : α → Prop} [DecidablePred p]
    (x : α) : (subset (p := p)).apply x = some x ↔ p x := by
  show (if p x then some x else none) = some x ↔ p x
  by_cases h : p x <;> simp [h]

/-- **`subset p` accepts exactly one value per input**, and it is the input itself:
`apply y = some x ↔ p y ∧ y = x`. The `y = x` half is what makes the domain law above
about `x` alone rather than a coincidence of the identity map. -/
theorem subset_apply_eq_some {α : Type u} {p : α → Prop} [DecidablePred p]
    (x y : α) : (subset (p := p)).apply y = some x ↔ p y ∧ y = x := by
  show (if p y then some y else none) = some x ↔ p y ∧ y = x
  rw [ite_some_eq_some]

/-- **`Iso.element x`'s domain law**: `unapply` accepts exactly `x`.

`Iso.element x` is the partial iso between `Unit` and the singleton `{x}`, so the
same argument as `subset_apply_eq_some_iff` applies: its `law` field holds by
construction, and the obligation a caller needs is the domain
(`codec-audit-round-five` R6-07, design §D5). -/
theorem element_unapply_eq_some_iff {α : Type u} [DecidableEq α] (x b : α) :
    (element x).unapply b = some () ↔ b = x := by
  show (if b = x then some () else none) = some () ↔ b = x
  by_cases h : b = x <;> simp [h]

/-! ## Combinators -/

/-- `inverse` swaps the two directions. -/
def inverse {α : Type u} {β : Type v} (i : Iso α β) : Iso β α where
  apply := i.unapply
  unapply := i.apply
  law := by
    intro a b
    exact (i.law b a).symm

/-- `optionSome` is the partial iso `α ↔ Option α` mapping `x ↦ some x`; the
inverse maps `some x ↦ x` and is undefined on `none`. Used to lift a `Codec α`
to `Codec (Option α)` before the `| pure none` branch of `optional`. -/
def optionSome {α : Type u} : Iso α (Option α) where
  apply x := some (some x)
  unapply o := match o with
    | none => none
    | some x => some x
  law := by
    intro a b
    cases b with
    | none =>
        constructor <;> intro h <;> simp at h
    | some x =>
        constructor
        · intro h
          simp at h
          subst a
          rfl
        · intro h
          simp at h
          subst x
          rfl

/-! ## Lists -/

/-- `nil` is the partial iso between `Unit` and the empty list. -/
def nil {α : Type u} : Iso Unit (List α) where
  apply _ := some []
  unapply l := match l with
    | [] => some ()
    | _ => none
  law := by
    intro a b
    cases b with
    | nil =>
        cases a
        simp
    | cons b bs =>
        cases a
        constructor <;> intro h <;> simp at h

/-- `cons` is the partial iso between `α × List α` and a non-empty `List α`. -/
def cons {α : Type u} : Iso (α × List α) (List α) where
  apply p := some (p.1 :: p.2)
  unapply l := match l with
    | [] => none
    | x :: xs => some (x, xs)
  law := by
    intro a b
    rcases a with ⟨a, as⟩
    cases b with
    | nil =>
        constructor <;> intro h <;> simp at h
    | cons b bs =>
        constructor
        · intro h
          simp at h ⊢
          rcases h with ⟨hab, has⟩
          rw [hab, has]
          exact ⟨rfl, rfl⟩
        · intro h
          simp at h ⊢
          rcases h with ⟨hab, has⟩
          rw [hab, has]
          exact ⟨rfl, rfl⟩

-- `iterate`/`foldl` (paper §5.2/§5.3) need a well-foundedness gating on the step
-- iso; `foldl` is provable via a `measure : α → Nat` (see below). The bare
-- `iterate` primitive would additionally need a user-supplied well-founded relation
-- and has no current consumer, so it is omitted; `foldl` is defined directly.

/-! ## A generic well-founded maximal unfold

Both `foldl` (§5.2) and `foldr` (its right-fold dual) are built from one
maximal-unfold recursion: repeatedly peel a step `step a = some (a', b)` until it
is total (`step a = none`), collecting the peeled elements, then reconstruct the
original state by *left*-folding a terminal seed back over the collected list via
`recons`. A right fold is the same reconstruction over the reversed list (the
single identity `foldr f x bs = foldl (fun a b => f b a) x bs.reverse`). This
section factors the recursion and its soundness / completeness proofs once; the
left- and right-associative folds below are instantiations of it.
-/

/-- A well-founded unfold step: `step a = some (a', b)` peels one element `b`,
leaving the strictly smaller `a'` (per `measure`). -/
structure Unfold (α : Type) (β : Type) (measure : α → Nat) where
  /-- One maximal-unfold peel. -/
  step : α → Option (α × β)
  /-- Each peel strictly decreases the measure (well-foundedness). -/
  dec : ∀ a a' b, step a = some (a', b) → measure a' < measure a

/-- The maximal unfold of `a`: peel `step` to a fixpoint, collecting the peeled
elements in reverse order (the most-recently peeled element first). -/
def unfoldBy {α β : Type} (measure : α → Nat) (u : Unfold α β measure) (a : α) :
    Option (α × List β) :=
  WellFounded.fix (InvImage.wf measure Nat.lt_wfRel.wf) (fun a ih =>
    match hs : u.step a with
    | none => some (a, [])
    | some (a', b) =>
        have hlt : measure a' < measure a := u.dec a a' b hs
        match ih a' hlt with
        | none => none
        | some (seed, bs) => some (seed, bs ++ [b])
  ) a

/- The recursion equation for `unfoldBy`. -/
theorem unfoldBy_eq {α β : Type} (measure : α → Nat) (u : Unfold α β measure) (a : α) :
    unfoldBy measure u a =
      match _ : u.step a with
      | none => some (a, [])
      | some (a', b) =>
          match unfoldBy measure u a' with
          | none => none
          | some (seed, bs) => some (seed, bs ++ [b]) := by
  unfold unfoldBy
  rw [WellFounded.fix_eq]

/-- Left fold of a reconstruction step `recons : α → β → Option α`. -/
def foldRec {α β : Type} (recons : α → β → Option α) (a : α) (bs : List β) : Option α :=
  match bs with
  | [] => some a
  | b :: bs' =>
      match recons a b with
      | none => none
      | some a' => foldRec recons a' bs'

/-- `foldRec` is associative over list append. -/
theorem foldRec_append {α β : Type} (recons : α → β → Option α) (a : α) (bs cs : List β) :
    foldRec recons a (bs ++ cs) =
      Option.bind (foldRec recons a bs) fun x => foldRec recons x cs := by
  induction bs generalizing a with
  | nil => simp [foldRec]
  | cons b bs' ih =>
      simp [foldRec]
      cases h : recons a b with
      | none => simp
      | some a1 => simp [ih a1]

/-- Soundness of the maximal unfold: `unfoldBy a = some (seed, ops)` gives a left
fold (`foldRec recons`) that reproduces `a` from the terminal `seed`. -/
theorem unfoldBy_sound {α β : Type} (measure : α → Nat) (u : Unfold α β measure)
    (recons : α → β → Option α)
    (hrecons : ∀ a a' b, u.step a = some (a', b) → recons a' b = some a) :
    ∀ a seed ops, unfoldBy measure u a = some (seed, ops) →
      u.step seed = none ∧ foldRec recons seed ops = some a := by
  intro a
  have hwf : WellFounded (InvImage (· < ·) measure) := InvImage.wf measure Nat.lt_wfRel.wf
  induction a using WellFounded.induction (hwf := hwf) with
  | h a ih =>
      intro seed ops hf
      rw [unfoldBy_eq] at hf
      cases hs : u.step a with
      | none =>
          rw [hs] at hf
          rcases hf with ⟨rfl, rfl⟩
          exact ⟨hs, rfl⟩
      | some va =>
          rcases va with ⟨a', b⟩
          rw [hs] at hf
          cases hrec : unfoldBy measure u a' with
          | none => simp [hrec] at hf
          | some v =>
              rcases v with ⟨seed', ops'⟩
              simp [hrec] at hf
              rcases hf with ⟨rfl, hops⟩
              have hlt : InvImage (· < ·) measure a' a := u.dec a a' b hs
              have hrec' := ih a' hlt seed' ops' hrec
              rcases hrec' with ⟨hterm, hfold⟩
              refine ⟨hterm, ?_⟩
              rw [← hops]
              have hia : recons a' b = some a := hrecons a a' b hs
              rw [foldRec_append]
              rw [hfold]
              simp [foldRec, hia]

/-- A nonempty list is its `dropLast` concatenated with a singleton of its last
element. -/
theorem dropLast_append_last {α : Type} (bs : List α) (h : bs ≠ []) :
    bs = bs.dropLast ++ [bs.getLast h] := by
  obtain ⟨b, hgl⟩ : ∃ b, bs.getLast? = some b :=
    ⟨bs.getLast h, List.getLast?_eq_some_getLast h⟩
  have hsplit := List.getLast?_eq_some_iff.mp hgl
  rcases hsplit with ⟨ys, rfl⟩
  simp

/-- Completeness of the maximal unfold: left-folding a terminal seed over a list
and unfolding the result returns the seed and the list. Proved by well-founded
induction on the measure of the final state, peeling one element from the tail. -/
theorem unfoldBy_of_fold {α β : Type} (measure : α → Nat) (u : Unfold α β measure)
    (recons : α → β → Option α)
    (hrecons : ∀ a a' b, recons a' b = some a → u.step a = some (a', b)) :
    ∀ a bs a', u.step a = none → foldRec recons a bs = some a' →
      unfoldBy measure u a' = some (a, bs) := by
  intro a bs a' ht hap
  revert a bs ht hap
  have hwf : WellFounded (InvImage (· < ·) measure) := InvImage.wf measure Nat.lt_wfRel.wf
  induction a' using WellFounded.induction (hwf := hwf) with
  | h a' ih =>
      intro a bs ht hap
      rw [unfoldBy_eq]
      by_cases hbs : bs = []
      · subst bs
        simp [foldRec] at hap
        subst a'
        rw [ht]
      · have hsplit := dropLast_append_last bs hbs
        rw [hsplit] at hap
        rw [foldRec_append] at hap
        cases hpre : foldRec recons a bs.dropLast with
        | none =>
            rw [hpre] at hap
            simp at hap
        | some a0 =>
            rw [hpre] at hap
            simp [foldRec] at hap
            cases hlast : recons a0 (bs.getLast hbs) with
            | none => simp [hlast] at hap
            | some a'' =>
                simp [hlast] at hap
                subst a''
                have hstep : u.step a' = some (a0, bs.getLast hbs) := hrecons a' a0 (bs.getLast hbs) hlast
                rw [hstep]
                simp
                have hlt : InvImage (· < ·) measure a0 a' := u.dec a' a0 (bs.getLast hbs) hstep
                have hrec := ih a0 hlt a bs.dropLast ht hpre
                rw [hrec]
                simp
                rw [← hsplit]

/-- `Option.map` of the pair-swap `(b, a') ↦ (a', b)`. -/
theorem map_swap_eq_some {α β : Type} (o : Option (β × α)) (a' : α) (b : β) :
    o.map (fun p => (p.2, p.1)) = some (a', b) ↔ o = some (b, a') := by
  cases o with
  | none => simp
  | some p =>
      rcases p with ⟨b', a''⟩
      constructor
      · intro h
        simp at h
        rcases h with ⟨ha, hb⟩
        subst a''
        subst b'
        rfl
      · intro h
        simp at h
        rcases h with ⟨hb, ha⟩
        subst b'
        subst a''
        rfl

/-- `Option.map` of the pair-swap is none exactly when the option is none. -/
theorem map_swap_eq_none {α β : Type} (o : Option (β × α)) :
    o.map (fun p => (p.2, p.1)) = none ↔ o = none := by
  cases o <;> simp

/-- `Option.map` of the operand-list reversal inverts by reversing again. -/
theorem map_fst_reverse_eq_some {α β : Type} (o : Option (α × List β)) (a : α) (bs : List β) :
    o.map (fun p => (p.1, p.2.reverse)) = some (a, bs) ↔ o = some (a, bs.reverse) := by
  cases o with
  | none => simp
  | some p =>
      rcases p with ⟨a', bs'⟩
      constructor
      · intro h
        simp at h
        rcases h with ⟨rfl, hrev⟩
        congr
        rw [← hrev, List.reverse_reverse]
      · intro h
        simp at h
        rcases h with ⟨rfl, hrev⟩
        subst bs'
        simp [List.reverse_reverse]

/-! ## Left-associative folding as an isomorphism (paper §5.2/§5.3) -/

/-- Unfolding via `i.unapply` strictly decreases the measure. This is the
well-foundedness precondition that makes the maximal unfold terminating and
unique, hence makes `foldl` a true partial isomorphism. -/
structure MeasureDecreases {α β : Type} (measure : α → Nat) (i : Iso (α × β) α) : Prop where
  /-- Each unfold step reduces the measure. -/
  dec : ∀ a a' b, i.unapply a = some (a', b) → measure a' < measure a

/-! ### A concrete `MeasureDecreases` supplier

`MeasureDecreases` was the only hypothesis family in this tree with **zero**
suppliers: 19 uses across `Codec/Combinators.lean`, all as hypotheses, and nothing
anywhere established it for any description. `Sound.lean` proves `Unambiguous` and
`Functional` satisfiable for `Codec.byte` *precisely because* nothing had
established them for any `d` (and a typo in either definition could then not
surface) — by the repository's own standard, `MeasureDecreases` fails that same
test. The pair below closes it: the smallest non-trivial counter, checked against
the structure's own field rather than merely asserted. -/

/-- A two-state counter: the state is `Bool` (`false` = zero, `true` = one), and
one step peels the unit `()` off a `true` state, moving to `false`. It is the
smallest non-trivial `Unfold` step, which is why it is the natural satisfiability
witness. `[propext]`-clean. -/
def counterIso : Iso (Bool × Unit) Bool where
  apply := fun p =>
    match p.1 with
    | false => some true
    | true => none
  unapply := fun b =>
    match b with
    | false => none
    | true => some (false, ())
  law := by
    intro a b
    obtain ⟨a1, a2⟩ := a
    cases a1 <;> cases a2 <;> cases b <;> simp [Option.some.injEq]

/-- The measure: the state itself as a `Nat` (`true ↦ 1`, `false ↦ 0`). -/
def counterMeasure (b : Bool) : Nat := if b then 1 else 0

/-- **`MeasureDecreases` is satisfiable.** The counter's single step `true ↦ false`
drops the measure from `1` to `0`, so the structure's `dec` field holds. This is the
witness the tree was missing; `[propext]`-clean, zero `sorry`, and choice-free. -/
theorem counterMeasureDecreases :
    Iso.MeasureDecreases counterMeasure counterIso := by
  refine ⟨?dec⟩
  intro a a' b h
  cases a with
  | false => simp [counterIso] at h
  | true =>
    simp [counterIso] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [counterMeasure]

/-- The `Unfold` step induced by a left-fold `MeasureDecreases` witness. Here the
step is `i.unapply` itself, and `reconsLeft i a' b = i.apply (a', b)` is its inverse. -/
def MeasureDecreases.toUnfold {α β : Type} {measure : α → Nat} {i : Iso (α × β) α}
    (h : MeasureDecreases measure i) : Unfold α β measure where
  step := i.unapply
  dec := h.dec

/-- The left reconstruction step: `reconsLeft i a' b = i.apply (a', b)`. -/
def reconsLeft {α β : Type} (i : Iso (α × β) α) : α → β → Option α :=
  fun a' b => i.apply (a', b)

/-- Left fold of the step iso over a list (the `apply` direction of `foldl`). -/
def foldApply {α β : Type} (i : Iso (α × β) α) (a0 : α) (bs : List β) : Option α :=
  foldRec (reconsLeft i) a0 bs

/-- Maximal unfold (the `unapply` direction of `foldl`). -/
def foldUnapply {α β : Type} (measure : α → Nat) (i : Iso (α × β) α)
    (h : MeasureDecreases measure i) (a : α) : Option (α × List β) :=
  unfoldBy measure h.toUnfold a

/-- Left-associative folding as a partial isomorphism (paper §5.3 `foldl`).

`foldl i` maps a seed `a : α` and a list `bs : List β` to the left fold of the step
iso `i : Iso (α × β) α` over `bs`; inversely, it maximally unfolds a result back
into `(seed, operands)`. The `measure : α → Nat` parameter is the well-foundedness
witness: unfolding via `i.unapply` must strictly decrease `measure` (see
`MeasureDecreases`), which makes the maximal unfold terminating and unique, so the
inverse law holds *unconditionally* (no "modulo equivalence classes").

`apply` is restricted to *terminal* seeds (those with `i.unapply a = none`): this is
the honest domain on which the fold/unfold is a genuine bijection. -/
def foldl {α β : Type} (i : Iso (α × β) α) (measure : α → Nat)
    (h : MeasureDecreases measure i) : Iso (α × List β) α where
  apply x := match x with
    | (a, bs) => match i.unapply a with
      | none => foldApply i a bs
      | some _ => none
  unapply a := foldUnapply measure i h a
  law := by
    intro x y
    rcases x with ⟨a, bs⟩
    constructor
    · intro hap
      cases hua : i.unapply a with
      | none =>
          simp [hua] at hap
          exact unfoldBy_of_fold measure h.toUnfold (reconsLeft i)
            (fun a a' b h' => (i.law (a', b) a).1 h') a bs y hua hap
      | some va =>
          simp [hua] at hap
    · intro hun
      have hsnd := unfoldBy_sound measure h.toUnfold (reconsLeft i)
        (fun a a' b h' => (i.law (a', b) a).2 h') y a bs hun
      rcases hsnd with ⟨ht, hfoo⟩
      change i.unapply a = none at ht
      simp [foldApply, ht, hfoo]

/-! ## Right-associative folding as an isomorphism (the dual of `foldl`) -/

/-- Unfolding via the *right* step `i.unapply` (element on the left) strictly
decreases the measure. This is the well-foundedness precondition for `foldr`,
the right-fold dual of `foldl`. The step type `Iso (β × α) α` is distinct from
`foldl`'s `Iso (α × β) α`: the element is on the left, the accumulator on the
right, so `unapply a = some (b, a')`. -/
structure MeasureDecreasesR {α β : Type} (measure : α → Nat) (i : Iso (β × α) α) : Prop where
  /-- Each unfold step reduces the measure. -/
  dec : ∀ a b a', i.unapply a = some (b, a') → measure a' < measure a

/-- The `Unfold` step induced by a right-fold `MeasureDecreasesR` witness: swap the
pair so the step has type `α → Option (α × β)` (accumulator first, element second),
matching `Unfold`. -/
def MeasureDecreasesR.toUnfold {α β : Type} {measure : α → Nat} {i : Iso (β × α) α}
    (h : MeasureDecreasesR measure i) : Unfold α β measure where
  step a := (i.unapply a).map fun p => (p.2, p.1)
  dec := by
    intro a a' b hs
    cases hua : i.unapply a with
    | none => simp [hua] at hs
    | some p =>
        rcases p with ⟨b', a''⟩
        simp [hua] at hs
        rcases hs with ⟨ha, hb⟩
        subst a''
        subst b'
        exact h.dec a b a' hua

/-- The right reconstruction step: `reconsRight i a' b = i.apply (b, a')`. -/
def reconsRight {α β : Type} (i : Iso (β × α) α) : α → β → Option α :=
  fun a' b => i.apply (b, a')

/-! ### The right-fold witness: `MeasureDecreasesR` is satisfiable too

`counterMeasureDecreases` supplies the **left** fold's obligation. The right fold's
mirror (`MeasureDecreasesR`, above) had **no supplier** — `grep` found no theorem
constructing one — so `Iso.foldr`'s law and every `chainr1` law
(`decodeChainr1_spec`, `encodeChainr1_rel`, `_ne_none`, `_of_decode`,
`_injective_of_unambiguous`) rested on a premise nothing in the tree provided. That
asymmetry was created by `codec-audit-remediation`, which closed the left side and
left the mirror; the pair below closes it.

**The type trap, recorded so no cycle is spent rediscovering it.**
`MeasureDecreasesR` wants `Iso (β × α) α`, i.e. here `Iso (Unit × Bool) Bool`. The
obvious routes do not give that shape:

* `Iso.inverse counterIso` is `Iso Bool (Bool × Unit)` — the *wrong* order;
* `Iso.commute (α := Bool) (β := Unit)` is `Iso (Bool × Unit) (Unit × Bool)`, so
  `(Iso.inverse Iso.commute).trans counterIso` *does* have the right type, but its
  `unapply` goes through a `trans` `Option.bind`, which makes the `dec` proof read
  through the bind rather than through the counter's own step.

So the construction used here is **an explicit `Iso (Unit × Bool) Bool`**
(`counterIsoR`), the literal mirror of `counterIso` with the unit moved to the left
of the state pair. It is the design's second pre-authorized option ("or state the
`Iso` explicitly"), chosen because it keeps the `dec` proof at the structure's own
field — the same shape as the left witness — instead of a `bind` chain. -/

/-- The two-state counter of `counterIso`, spelled for the right fold: the state is
`Bool × Unit` on the **left**, so `unit ↦ ()` and the step still moves `true ↦ false`.
`[propext]`-clean. -/
def counterIsoR : Iso (Unit × Bool) Bool where
  apply := fun p =>
    match p.2 with
    | false => some true
    | true => none
  unapply := fun x =>
    match x with
    | false => none
    | true => some ((), false)
  law := by
    intro a c
    obtain ⟨a1, a2⟩ := a
    cases a1
    cases a2 <;> cases c <;> simp [Option.some.injEq]

/-- **`MeasureDecreasesR` is satisfiable.** The mirror of `counterMeasureDecreases`:
the counter's single step `true ↦ false` drops the measure from `1` to `0`, and the
`dec` field reads straight off the structure's own step. Choice-free, zero
`sorry`. With this in place both `foldl`'s and `foldr`'s laws are exercised against a
real witness rather than an uninhabited premise. -/
theorem counterMeasureDecreasesR :
    Iso.MeasureDecreasesR counterMeasure counterIsoR := by
  refine ⟨?dec⟩
  intro a u a' hu
  cases a <;> simp [counterIsoR] at hu
  obtain ⟨rfl, rfl⟩ := hu
  simp [counterMeasure]

/-- Right fold of the step iso over a list (the `apply` direction of `foldr`).
`foldrApply i a0 [b1, …, bn]` = `i (b1, i (b2, … i (bn, a0)))` — the rightmost
element is folded first (innermost). This is the left fold `foldRec` of
`reconsRight i` over the reversed list. -/
def foldrApply {α β : Type} (i : Iso (β × α) α) (a0 : α) (bs : List β) : Option α :=
  foldRec (reconsRight i) a0 bs.reverse

/-- Maximal unfold (the `unapply` direction of `foldr`): the generic `unfoldBy`
(which collects in reverse-peel order) mapped back through `List.reverse` so the
result is in right-fold order. -/
def foldrUnapply {α β : Type} (measure : α → Nat) (i : Iso (β × α) α)
    (h : MeasureDecreasesR measure i) (a : α) : Option (α × List β) :=
  (unfoldBy measure h.toUnfold a).map fun p => (p.1, p.2.reverse)

/-- Right-associative folding as a partial isomorphism (the dual of §5.3 `foldl`).

`foldr i` maps a seed `a : α` and a list `bs : List β` to the right fold of the
step iso `i : Iso (β × α) α` over `bs`; inversely, it maximally unfolds a result
back into `(seed, operands)`. The `measure : α → Nat` parameter is the
well-foundedness witness: unfolding via `i.unapply` must strictly decrease
`measure` (see `MeasureDecreasesR`).

`apply` is restricted to *terminal* seeds, exactly as `foldl`. The right-fold step
has the element on the left (`Iso (β × α) α`), so `foldr` is a *fresh* derivation
— not `inverse ∘ foldl ∘ inverse`, which is type-incoherent. -/
def foldr {α β : Type} (i : Iso (β × α) α) (measure : α → Nat)
    (h : MeasureDecreasesR measure i) : Iso (α × List β) α where
  apply x := match x with
    | (a, bs) => match i.unapply a with
      | none => foldrApply i a bs
      | some _ => none
  unapply a := foldrUnapply measure i h a
  law := by
    intro x y
    rcases x with ⟨a, bs⟩
    constructor
    · intro hap
      cases hua : i.unapply a with
      | none =>
          simp [hua] at hap
          have hstep_none : h.toUnfold.step a = none := (map_swap_eq_none (i.unapply a)).2 hua
          have hrecons_back : ∀ a a' b, reconsRight i a' b = some a → h.toUnfold.step a = some (a', b) := by
            intro a a' b hr
            have hu : i.unapply a = some (b, a') := (i.law (b, a') a).1 hr
            exact (map_swap_eq_some (i.unapply a) a' b).2 hu
          have hcomp := unfoldBy_of_fold measure h.toUnfold (reconsRight i) hrecons_back
            a bs.reverse y hstep_none hap
          unfold foldrUnapply
          exact (map_fst_reverse_eq_some (unfoldBy measure h.toUnfold y) a bs).2 hcomp
      | some va =>
          simp [hua] at hap
    · intro hun
      have hun' : unfoldBy measure h.toUnfold y = some (a, bs.reverse) :=
        (map_fst_reverse_eq_some (unfoldBy measure h.toUnfold y) a bs).1 (by simpa [foldrUnapply] using hun)
      have hrecons_fwd : ∀ a a' b, h.toUnfold.step a = some (a', b) → reconsRight i a' b = some a := by
        intro a a' b hs
        have hu : i.unapply a = some (b, a') := (map_swap_eq_some (i.unapply a) a' b).1 hs
        exact (i.law (b, a') a).2 hu
      have hsnd := unfoldBy_sound measure h.toUnfold (reconsRight i) hrecons_fwd y a (bs.reverse) hun'
      rcases hsnd with ⟨hstep_none, hfold⟩
      have hua_term : i.unapply a = none := (map_swap_eq_none (i.unapply a)).1 hstep_none
      simp [hua_term]
      simpa [foldrApply, List.reverse_reverse] using hfold


/- `iterate` (paper §5.3) is *not* provided as an `Iso`: the paper's definition
(`apply` iterated via a `driver` until failure, and dually `unapply`) carries its
inverse law only "modulo equivalence classes" — the forward-iteration fixpoint
`b` (where `apply b = none`) and the backward-iteration fixpoint `a` (where
`unapply a = none`) need not coincide, because `apply a = some b ↔ unapply b =
some a` does not force `apply a = none ↔ unapply a = none`. Encoding the law as a
field would require a per-element precondition: the forward and backward iteration
measures must agree at each step, and the two fixpoints must be the *same* element,
so a witness can only be supplied by a term that carries both a measure and a
transport of the terminal seed — not by a gloss. (An earlier revision called this
"chain-isolated in both directions"; that phrase was invented in an earlier draft
and is **disowned** by `README [D7]` — the obligation above is what is actually
required, and the phrase described a condition nobody can discharge.) `foldl`
(proved directly, above) is the combinator `chainl1` actually needs; `iterate` is
omitted rather than shipped with a subtly-unsound law. -/

end Iso
