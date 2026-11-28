# PA — paper-adherence audit of `README.md` §Departures / §Strengthenings against `PAPER.md` and the Lean tree

Scope: one axis only — do `README.md`'s `[D1]`–`[D10]` / `[S1]`–`[S7]` claims, the
non-`[Dn]` prose claims about the paper or the tree, and every `#print axioms` footprint
claim describe `PAPER.md` and `Codec/` truthfully?

Method: `sed`/`awk`/`grep`/`python3` reads of both documents; `nix develop --command lake
env lean scratch/pa_probe*.lean` for `#check` / `#print` / `#print axioms` / `#eval`.
No file outside `scratch/` and this report was written. No `lake build` was needed; both
repos were already green.

Paper citation convention used below: `PAPER.md` is the Haskell paper's text with its
**own** section numbers preserved as _body text_ (e.g. `3.4 The class of syntax
descriptions` sits at `PAPER.md:409`), not as markdown headings — so `grep '^#'` on
`PAPER.md` returns only lines 1 and 3 and is useless for locating a section. All section
locations below were found by searching for the section's own prose.

---

## Summary counts

| verdict                                              | count |
| ---------------------------------------------------- | ----- |
| MUST                                                 | 2     |
| SHOULD                                               | 5     |
| NITPICK                                              | 6     |
| checked and found **faithful + proved** (no finding) | 14    |
| Refuted / could not confirm                          | 7 / 6 |

Nothing in the departure/strengthening list is a _false theorem_. Every claim I could put
to `#print axioms` returned the footprint the README states. The defects are all one layer
out, and they are this repository's own recorded defect class:

1. **A claim cites the paper for a proposition the paper does not contain** (PA-M1), and
   **two anchors filed in `codec`'s list are another package's** (PA-M2).
2. **`[S6]`'s "primary reason" is falsified by a ten-line elaboration** (PA-S2), and
   **`[D7]`'s stated reason omits the decisive obstruction** (PA-S3).
3. **`[D6]`'s README text and `Codec/Codec.lean`'s module header give different reasons**
   for the same choice, and I measured that the header is the right one (PA-S1).

---

## MUST

### PA-M1 — `[W3]` attributes a conjecture to the paper that `PAPER.md` never makes

**Location** `README.md:1093-1103` (the `[W3]` entry; `grep -n '\*\*\[W3\]' README.md` → `1093`).

**The claim as written** (`README.md:1096-1102`)

> "Accepted because the alternative is a false law; this is a theorem about the paper's own
> definition, not a gap in this implementation. **The refutation is the result:** the paper
> conjectured `huniq` derivable and Lean refutes it — `huniq_not_derivable_full`
> existentially quantifies a step relation that is unambiguous and productive yet admits
> `[true]` and `[false, false]` as two distinct fully-consuming lists of the same two-byte
> string (`huniq_not_derivable` is the small witness form) — so no amount of work here would
> turn this into a guarantee"

**Evidence — the paper does not contain the word.**

```
$ grep -n -i 'huniq\|unambiguous' PAPER.md
(no output)
$ grep -c 'huniq' PAPER.md
0
```

`huniq` does not occur in `PAPER.md` at all, and `unambiguous` does not either. The word
"functional" occurs 16 times and every hit is a section title, a reference title, or the
phrase "functional dependencies" (`PAPER.md:1255`, about Hinze's printf) —
`grep -n -i 'Functional\b' PAPER.md` was run and inspected. `PAPER.md` says of its parser
only that it "supports nondeterminism through the list monad, and therefore can return
several possible results" (`PAPER.md:474-476`), and of its meaning only that it is a
relation (`PAPER.md:589-590`). There is **no conjecture**, no remark and no definition in
`PAPER.md` to which "the paper conjectured `huniq` derivable" attaches.

**Evidence — "productive" is not the paper's vocabulary either.** `grep -n -i productive
PAPER.md` returns only hits inside reference titles and the related-work heading. The notion
is this tree's own: `#print Codec.Productive` → `fun {α} p => ∀ (x : α) {n : Nat} (s :
Bytes n), p.Rel x s → n ≠ 0`. Presenting it as part of "the paper's own definition" is
attribution of a host-specific proof obligation to the paper.

**Evidence — the theorem the entry names is the one the tree says does _not_ carry the
claim.** `Codec/Sound.lean:1567-1573` (read with `sed -n '1567,1573p'`):

> "The small witness: this is the `n = 2` instance, kept because it is the shortest
> statement of the failure. It is **not** the form the prose above cites — it never
> mentions `relUnambiguous` or productivity, so `#print axioms` on it only says 'these two
> lists here differ'. The claim 'huniq is not derivable from unambiguity plus productivity'
> is carried by `huniq_not_derivable_full`, immediately below."

So `README.md:1093-1094`'s "**`Codec.huniq_not_derivable` machine-checks that it does not
follow from unambiguity plus productivity**" cites the wrong theorem, and `README.md:1101`'s
"(`huniq_not_derivable` is the small witness form)" inverts the two.

Footprints, both measured, both fine:

```
$ nix develop --command lake env lean scratch/pa_probe1.lean
'Codec.huniq_not_derivable' depends on axioms: [propext, Quot.sound]
'Codec.huniq_not_derivable_full' depends on axioms: [propext, Quot.sound]
'Codec.huniq_byte' depends on axioms: [propext, Quot.sound]
```

The witness content is also correct, which is why this is a _citation_ defect and not a
false theorem — `Codec/Sound.lean:1542-1568` has `uniqCounterexample_single` at `[true]` and
`uniqCounterexample_pair` at `[false, false]`, both `relRepeat uniqCounterexampleRel … 2
(fun _ => 0)`.

**Verdict** MISCHARACTERISES-PAPER (serious: it puts a conjecture in the paper's mouth) +
wrong-theorem citation.

**Exact fix**

1. `README.md:1097-1099`: replace "The refutation is the result: the paper conjectured
   `huniq` derivable and Lean refutes it —" with "The refutation is the result:
   uniqueness being _derivable_ is not a claim the paper makes, and it is false in general —".
2. `README.md:1093`: `Codec.huniq_not_derivable` → `Codec.huniq_not_derivable_full`; and
   delete the parenthetical at `README.md:1101` that calls `huniq_not_derivable_full` the
   "small witness form".
3. Delete "productive" from the README sentence or mark it `Codec.Productive`, since the
   paper has no such notion.

---

### PA-M2 — `[D9]` and `[D10]` are `lean-basen` departures filed as `codec` departures

**Location** `README.md:480-522` (`grep -n '\*\*\[D9\]\|\*\*\[D10\]' README.md` → `480`, `507`).

**The claim as written**

`[D9]` opens: "`basen`'s (`../lean-basen`, `BaseN.Radix`) radix-generic
`digitVal`/`toNat`/`ofNat` started with one predicate, `IsRadix`, standing for two
different facts at once …" (`README.md:480-483`); `[D10]` opens: "`basen` ties each of the
seven positional radices to `Nat` by a _canonical-representative_ `Iso` … (`numeralIso` …)"
(`README.md:507-509`).

Both sit under a heading whose preamble (`README.md:56-60`) says the section is "the
canonical, **complete** record of every place **`codec`** departs from the paper … so a
porter can read this one list and know exactly what to reproduce".

**Evidence — none of these symbols is in this repository.**

```
$ grep -rn 'ServesDigits\|IsRadix\|numeralIso\|digitVal\|varintValue' Codec/ | wc -l
       0
$ cd ../lean-basen && grep -n 'inductive IsRadix' BaseN/Radix.lean
549:inductive IsRadix : Nat → Prop
$ cd ../lean-basen && grep -n 'def numeralIso' BaseN/RadixCodec.lean
2013:def numeralIso (b : Nat) (hr : IsRadix b) : Iso Nat (Normal (List UInt8) (normF b)) where
```

`IsRadix`, `ServesDigits`, `digitVal`, `toNat`, `ofNat`, `numeralIso` and `varintValue`
exist **only** in `../lean-basen`. The only "varint"/"radix" mentions in `Codec/` are
docstrings asserting the absence:

```
$ grep -n 'varint' Codec/Codec.lean Codec/Combinators.lean
Codec/Codec.lean:57:    leaf beyond `byte`; no BE/LE/fixed-width/`varint`/text/tagged-sum constructor
Codec/Combinators.lean:1279:a varint (`takeWhile highBitSet` + a fold `iso`), a UTF-8 code-unit run.
```

**Why this is a MUST, not a nitpick.** The README already makes three statements that core
ships no format — `[S3]` (`README.md:675-676`), `[W5]` (`README.md:1153-1159`) and `[S3]`'s
throw list — and `README.md:562` says `basen`'s `numeralIso` is "in a different package and
**therefore outside this list**". `[D9]`/`[D10]` get exactly the opposite treatment, in the
same document, 60 lines earlier. A porter following the preamble's instruction
("read this one list and know exactly what to reproduce") implements `IsRadix`,
`ServesDigits`, `not_isRadix_128`, `numeralIso` and a varint as part of `codec`.

**Verdict** OVERCLAIMS (scope).

**Exact fix** Move `[D9]` and `[D10]` to `../lean-basen/README.md`'s own departures list —
where the README's preamble already says the cross-repo `[Dn]` id collision must be resolved
by naming the README — and leave a one-line pointer in `codec`'s list:

> "`basen`'s `[D9]`/`[D10]` (radix 128 is digit-served but not a radix; no `numeralIso 128`)
> are **that package's** departures, not this one's — see `../lean-basen/README.md`."

If the anchors must stay for continuity, put "**this is a departure of `../lean-basen`, not
of `codec`**" as each entry's first sentence and remove them from the "complete record of
every place `codec` departs" framing.

---

## SHOULD

### PA-S1 — `[D6]` and `Codec/Codec.lean` give different reasons for the same choice, and the header's is the measured one

**Location** `README.md:379-390` (`[D6]`) vs `Codec/Codec.lean:9-31` (module docstring).

**The claim as written** (`README.md:379-390`)

> "`Codec` is a description _value_, not the §3.4 typeclass. … `codec` instead makes
> `Codec` an inductive AST …, so a description is an ordinary value you can hold and
> **structurally recurse over** — which is what makes 'proved for every description' a real,
> finite induction rather than a promise. **The cost, stated because the anchor is otherwise
> all benefit:** a description is no longer implicit, so every combinator must be applied
> explicitly and there is no instance-driven resolution …"

The README frames this purely as a **design choice with a cost** (which is the right
category for a departure list). The module header frames a _different_ reason and explicitly
refutes a typing objection, naming an earlier README revision:

**Evidence** — `Codec/Codec.lean:23-31`, read with `sed -n '23,31p'`:

> "The reason is **not** a typing obstruction — an earlier revision claimed 'the typeclass
> reading would prevent the two interpreters from having types `decode : Codec α → {n : Nat}
→ Bytes n → …` and `encode : Codec α → α → …`', and that is **false**: a typeclass
> parameter _is_ a `Type → Type` argument, so `decode [Codec α]` typechecks. **The real
> reason is inductive**: a typeclass gives **no finite case list** to induct over, and every
> law in `Codec/Sound.lean` (`encode_rel`, `decode_spec`, `bidir`, `roundtrip`) is a
> structural induction on the description."

I verified the header's claim, and it is true (with one universe caveat):

```
$ cat scratch/pa_probe7.lean
import Codec
open Codec
class Syn (δ : Type → Type 1) where
  decode : {α : Type} → δ α → {n : Nat} → Bytes n → List (α × Suffix n)
  encode : {α : Type} → δ α → α → Option ((n : Nat) × Bytes n)
instance : Syn Codec where
  decode := Codec.decode
  encode := Codec.encode
example (d : Codec UInt8) :
    Syn.decode (δ := Codec) d (n := 0) (fun _ => 0) = Codec.decode d (fun _ => 0) := rfl
$ nix develop --command lake env lean scratch/pa_probe7.lean
codec dev shell — lean (version
openspec 1.14.3
        (no errors — the `rfl` closes)
```

**The caveat the header does not record:** the class must be at `Type → Type 1`, matching
`Codec`'s own sort; at `Type → Type` the instance is rejected (`of sort Type 2 but is
expected to have type Type → Type of sort Type 1` — I hit this on the first attempt). Worth
one clause in the header, because it is the only friction in an otherwise clean claim.

**Verdict** UNDERCLAIMS (the anchor is correct but states a different reason from the code it
cites, and `[S6]` then treats `[D6]` as a _necessity_).

**Exact fix** Append to `[D6]`: "The typeclass form _is_ expressible — a class with
`decode`/`encode` at `δ : Type → Type 1` instantiates at `Codec` and `rfl`-agrees with the
functions (`Codec/Codec.lean:23-31` records this, and records the earlier revision that
claimed otherwise). What the typeclass does **not** give is a finite case list to induct
over — every law in `Codec/Sound.lean` is such an induction — and that, not typing, is the
reason."

---

### PA-S2 — `[S6]`'s "the mutual-inductive escape fails the universe check" is falsified by ten lines

**Location** `README.md:912-937` (`[S6]`), specifically `README.md:919-922`.

**The claim as written**

> "1. **A definitional cycle, for the _witness-carrying_ node.** `many` as a `Codec`
> constructor needs a `Productive` predicate over `Codec`, which needs `Rel`, which needs
> `Codec`: the order `Codec → Productive → Rel → Codec` cannot be broken, and **the
> mutual-inductive escape fails the universe check.**"

**Evidence — the witness does not have to be `Rel`-shaped, and when it is not, nothing fails.**

```
$ cat scratch/pa_probe24.lean
import Codec
open Codec

def ProductiveS : {α : Type} → Codec α → Prop
  | _, .iso _ d => ProductiveS d
  | _, .seq d₁ _ => ProductiveS d₁
  | _, .alt d₁ d₂ => ProductiveS d₁ ∧ ProductiveS d₂
  | _, .empty => True
  | _, @Codec.pure _ inst _ => False
  | _, .byte => True
  | _, .satisfy _ => True

/-- A `many` node whose witness is `ProductiveS`. **This typechecks.** -/
inductive ManyNode where
  | mk {α : Type} (d : Codec α) (h : ProductiveS d)

$ nix develop --command lake env lean scratch/pa_probe24.lean
codec dev shell — lean (version
openspec 1.14.3
scratch/pa_probe24.lean:12:9: warning: Variable name `inst` is not explicitly referenced.
        (one linter warning; NO ERRORS — `ManyNode` elaborates)
```

`ProductiveS` is a structural recursion on the AST and mentions neither `Rel` nor `Codec`'s
own recursor, so the `Codec → Productive → Rel → Codec` cycle never forms, and no universe
failure occurs. The claim is true only of a node whose field is _literally_
`Codec.Productive` — which is `∀ x s, p.Rel x s → n ≠ 0` (`#print Codec.Productive`), i.e.
`Rel`-defined.

**The half of the argument that survives** is `[S6]`'s own next sentence, and it is the
correct one: a `many` node carrying `ProductiveS` cannot be given `decode`/`TotalFirst`
without bridging `ProductiveS` to `Codec.Productive`, which is real work — a _reason_, not
an impossibility. The README's flat "fails the universe check" turns a cost into a theorem
about the language.

**Verdict** OVERCLAIMS.

**Exact fix** Replace `README.md:921-922` ("the order `Codec → Productive → Rel → Codec`
cannot be broken, and the mutual-inductive escape fails the universe check.") with:

> "the order `Codec → _this_ `Productive`→`Rel`→`Codec`cannot be broken, because`Codec.Productive`is *defined* through`Rel` (`#print Codec.Productive`). A witness
stated structurally instead — `ProductiveS d`, a `match`on the AST with no`Rel`in it —
needs no cycle, and a`many`node carrying *that* as a field elaborates. What it cannot
then have is`Codec.Productive`, so every `decode`/`TotalFirst` law would have to bridge
> the two. **The obstruction is the bridging, not the universe check.**"

---

### PA-S3 — `[D7]`'s reason for omitting `iterate` omits the decisive one: the paper's `driver` does not terminate

**Location** `README.md:391-431` (`[D7]`), and its long form at `README.md:1387-1406`.

**The claim as written** (`README.md:391-397`)

> "Its forward- and backward-iteration fixpoints need not coincide: 'unapply until it stops'
> and 'apply until it stops' can land on different states, because
> `apply`-succeeds-iff-`unapply`-succeeds does not give `apply`-fails-iff-`unapply`-fails.
> So `iterate` cannot satisfy `Iso.law` **unconditionally** — it does not follow from the
> step iso's law, and no proof of it exists here"

**Evidence — the first obstruction is totality, and it is cheaper to state.**

`PAPER.md:836-841`:

> "driver :: (α → Maybe α) → (α → α)
> driver step state
> = case step state of
> Just state′ → driver step state′
> Nothing → state"

```
$ cat scratch/pa_probe18.lean
import Codec
def driver (f : Nat → Option Nat) (s : Nat) : Option Nat :=
  match f s with
  | some s' => driver f s'
  | none => some s
$ nix develop --command lake env lean scratch/pa_probe18.lean
... error: failed to prove termination, possible solutions: ...
Cannot use parameter s: failed to eliminate recursive application  driver f✝ s'
```

At `step := apply (id)` — i.e. `some` — the driver recurses forever. So
`iterate :: Iso α α → Iso α α` (`PAPER.md:864`) is **not a total function** and has no total
Lean term for that argument, _before any law is involved_. `[D7]` never mentions totality;
it argues entirely about the law.

**A second, unmentioned paper defect I measured.** `PAPER.md:912` declares the step as
`Iso (α, [β]) α → Iso (α, [β]) (α, [β])` — the **second** arrow's codomain is wrong for the
composite `(i × id) ∘ associate ∘ (id × inverse cons)`, which produces `(α, [β])`, not
`(α, [β])`-of-a-different-thing. I built the step at the codomain the machinery needs
(`Iso (α × List β) (α × List β)`) in `scratch/pa_probe17.lean` and **proved its law**:

```lean
theorem step_law {α β : Type} (i : Iso (α × β) α) (a : α) (bs : List β) (a₂ : α) (cs : List β) :
    stepA i (a, bs) = some (a₂, cs) ↔ stepU i (a₂, cs) = some (a, bs)
```

— elaborates with no errors. So the paper's _step_ is an `Iso` here; what is missing is
`iterate`'s totality and its laws, not the step's.

**Verdict** UNDERCLAIMS (the stated reason is right but secondary; a porter loses a session
on the primary one).

**Exact fix** Prepend to `[D7]`:

> "**The first obstruction is totality, not the law.** The paper's `driver`
> (`PAPER.md:836-841`) recurses while `step` returns `Just`; at `step = apply id` it does
> not terminate, so `iterate :: Iso α α → Iso α α` has no total Lean term for that
> argument — measured: the unfuelled recursion is rejected by the termination checker. The
> fixpoint-disagreement argument below is the _second_ obstruction, reached only after a
> fuel/measure is supplied. Separately, `PAPER.md:912` states the step's type with a
> codomain the composite does not have; the library's `Iso (α × List β) (α × List β)` step
> is the one whose law is provable (`scratch` probe, ~35 lines)."

---

### PA-S4 — `[D4]` says the length-changing job is "not built here"; `[S3]`'s `takeWhile` triple _is_ that job, and neither anchor says so of the other

**Location** `README.md:231-243` (`[D4]`) vs `README.md:675-760` (`[S3]`).

**The claim as written** (`README.md:231-237`)

> "The paper's `ignore` exists for a _length-changing_ job — collapse an
> **arbitrary-length** blank run to a fixed representation, i.e. a `Bytes m → Bytes n` map
> with `m ≠ n` — and **core does not reproduce it**. … it is **not built here**"

**Evidence.** The capture _is_ built, as the triple; what is not built is the _choosing_ of a
length on the way back:

```
$ sed -n '1316,1330p' Codec/Combinators.lean
def relTakeWhile (p : UInt8 → Bool) : List UInt8 → (n : Nat) → Bytes n → Prop :=
  relRepeat (Rel (Codec.satisfy p))
def decodeTakeWhile (p : UInt8 → Bool) {n : Nat} (s : Bytes n) : List (List UInt8 × Suffix n) :=
  decodeRepeat (Codec.satisfy p) (satisfyConsumesByte p) n s
```

`#check @Codec.decodeTakeWhile_spec`:

```
∀ (p : UInt8 → Bool) (bs : List UInt8) (n : Nat) (s : Codec.Bytes n) (r : Codec.Suffix n),
  (bs, r) ∈ Codec.decodeTakeWhile p s ↔ ∃ s₀, s = r.prepend s₀ ∧ Codec.relTakeWhile p bs (n - r.remaining) s₀
```

`bs` is a free `List UInt8` at a _fixed_ `n` — an arbitrary-length run captured exactly, i.e.
the paper's `many (text " ")` (`PAPER.md:1040`) without the `ignore`. `[D4]` _does_ say
"realized by repetition over a **`Codec.satisfy p`** step" at `README.md:291-293`, so the
substance is present — but `[S3]` never points back, and `[D4]`'s "not built here" is the
sentence a porter greps for.

**Verdict** UNDERCLAIMS (cross-reference gap).

**Exact fix** At `[D4]`'s "not built here", add: "**What is built instead is `[S3]`'s
`takeWhile` triple**: `relTakeWhile p bs n s` quantifies over `bs` of _any_ length at a
_fixed_ `n`, so the arbitrary-length capture exists; what does not is a canonical length on
the way back — which is the `ignore` half, and which `[S7]`'s `Normal` quotient supplies
instead of relaxing the law."

---

### PA-S5 — `[S3]` prints two totals that never reconcile

**Location** `README.md:757-763` (the fifteen-row table) and `README.md:785-793`.

**The claim as written** (`README.md:769-772` and `README.md:787-792`)

> "… a walk of the compiled environment … adds **four** public `Codec` values that exist
> only as **counterexample witnesses** … — `uniqSeqBt`, `uniqSeqBo`, `uniqSeqD2`,
> `uniqSeqWhole`"
>
> "… walks the environment for `Codec`-valued definitions — **12** of them, which is the
> eight bounded values plus `uniqSeqBt`, `uniqSeqBo`, `uniqSeqD2`, `uniqSeqWhole` — … The
> seven constructors are `ctorInfo`, not `defnInfo`, so the walk does not see them"

**Evidence.** Both halves are individually right, and I measured the eight:

```
$ nix develop --command lake env lean scratch/pa_probe20.lean
@count : {α : Type} → Nat → Codec α → Codec (List α)
@manyUpTo : {α : Type} → Nat → Codec α → Codec (List α)
@Codec.optional : {α : Type} → [DecidableEq α] → Codec α → Codec (Option α)
@maybe : {α : Type} → [DecidableEq α] → Codec α → Codec (Option α)
@choice : {α : Type} → List (Codec α) → Codec α
@seqRight : {α : Type} → Codec Unit → Codec α → Codec α
@seqLeft : {α : Type} → Codec α → Codec Unit → Codec α
@between : {α : Type} → Codec Unit → Codec Unit → Codec α → Codec α
```

and the constructors:

```
$ ... #print Codec
inductive Codec : Type → Type 1
constructors: Codec.iso, Codec.seq, Codec.alt, Codec.empty, Codec.pure, Codec.byte, Codec.satisfy
```

`8 + 4 = 12` and `7 + 12 = 19`. **The defect is that the paragraph prints `12` and `15` in
two places without ever printing `19`**, so a reader who sums the table gets
`7 + 8 = 15` and a reader who sums the walk gets `7 + 12 = 19`, and nothing in the anchor
says which total the completeness claim is about.

**Verdict** UNDERCLAIMS.

**Exact fix** At `README.md:789-791`, replace "which is the eight bounded values plus
`uniqSeqBt`, `uniqSeqBo`, `uniqSeqD2`, `uniqSeqWhole`" with: "which is the eight bounded
values plus `uniqSeqBt`, `uniqSeqBo`, `uniqSeqD2`, `uniqSeqWhole`; adding the seven
`ctorInfo` constructors gives **19** `Codec`-valued declarations in total — **15** the
reproduction surface, **4** the counterexample witnesses."

---

## NITPICK

### PA-N1 — `[D4]`'s obstruction argument is vacuous at `α := Unit`, and `[D4]` does not say why that does not matter

**Location** `README.md:273-283`.

**The claim as written**

> "Concretely, `ignore x = Iso (fun _ => Just ()) (fun () => Just x)` would demand `apply a
= some () ↔ unapply () = some a`, i.e. `True ↔ a = x`, for every `a` at once — false for
> any `a ≠ x`."

Measured — the reduction is the right proposition:

```
$ cat scratch/pa_probe6.lean
example (x h : α) : ((True ↔ h = x) ↔ h = x) :=
  ⟨fun t => t.mp trivial, fun hh => ⟨fun _ => hh, fun _ => trivial⟩⟩
$ nix develop --command lake env lean scratch/pa_probe6.lean
        (no errors)
```

But at `α := Unit` — which is the _actual_ instantiation for `skipSpace`, `ignore [()] :
Iso [()] ()` — there is exactly one `a`, so `True ↔ a = x` is satisfiable and
`ignore ()` **does** satisfy the field. I built this as a counter-hypothesis and it did not
land, because the README's `ignore` is `ignore :: α → Iso α ()` at _arbitrary_ `α`
(`PAPER.md:1043`), and `α = Bool` refutes it. So the argument is sound and the edge case is
irrelevant — but a porter who tries `α = Unit` will conclude the argument is vacuous.

**Verdict** FAITHFUL+PROVED, with a wording gap.

**Exact fix** Append to `README.md:280`: "(the argument needs `α` with at least two
inhabitants — `Bool` suffices. At `α := Unit`, `ignore ()` _does_ satisfy the field, which
is why what is omitted is the general `ignore :: α → Iso α ()` and not `skipSpace`'s
instantiation at `[()]`.)"

---

### PA-N2 — `[D5]`'s elision bookkeeping is longer than the claim it annotates

**Location** `README.md:353-377`; the note is `README.md:359-366`.

The paper quotation is **exact**, which I verified: `PAPER.md:687-691` says "For example,
Parsec provides a `|` combinator, but its semantics implements predictive parsing with a
look ahead of 1, whereas our implementation supports unlimited backtracking", and
`grep -n 'This means that' PAPER.md` → `687`, immediately after, exactly as the note claims.
The structural claim (`Codec.alt`'s `Rel` arm carries no premise, so no prefix condition
could be added) is right: `Codec/Codec.lean:262` is `Rel d₁ x s ∨ Rel d₂ x s`.

The defect is proportion: seven of the anchor's twenty-five lines are correction history of
an ellipsis marker, in the third such note in this anchor alone.

**Exact fix** Collapse to one trailing parenthetical: "_(`codec-audit-round-five` R6-16: the
elision span is three words, 'This means that'; an earlier revision spliced the marker.)_"

---

### PA-N3 — `[S3]`'s "all three are `[propext, Quot.sound]`-only" is false of `Iso.ofTotal`

**Location** `README.md:1565-1566`.

**The claim as written**

> "All three are proved (`[propext, Quot.sound]`-only, `#print axioms` run per lemma)"

The three are `Iso.ofTotal`, `seqConsumesByte`/`isoConsumesByte`, and
`decodeWholeOne_eq`/`decodeWholeOneBytes_eq` (`README.md:1557-1559`). Measured:

```
'Iso.ofTotal' depends on axioms: [propext]                          <-- not the pair
'Codec.seqConsumesByte' depends on axioms: [propext, Quot.sound]
'Codec.isoConsumesByte' depends on axioms: [propext, Quot.sound]
'Codec.decodeWholeOne_eq' depends on axioms: [propext, Quot.sound]
'Codec.decodeWholeOneBytes_eq' depends on axioms: [propext, Quot.sound]
```

`[propext]` is a _subset_ of `[propext, Quot.sound]`, so the sentence is true in the "no more
than" sense; but "-only" is used throughout this README in the exclusive sense — indeed
`README.md:549-552` goes out of its way to distinguish `axiom-free` from `[propext]-only`
for `Iso.inverse` — so the same word here names a set that is not the measured one.

**Verdict** OVERCLAIMS (a one-word footprint overstatement; same defect `[S1]` fixes).

**Exact fix** `README.md:1565` → "All three are proved (`#print axioms` run per lemma:
`Iso.ofTotal` is `[propext]`-only, the other two families `[propext, Quot.sound]`-only)".

---

### PA-N4 — `[D8]` changes the _kind_ of predicate, not only its decidability, and does not say so

**Location** `README.md:433-478` (`[D8]`), specifically the description at `README.md:448`.

Measured:

```
$ ... #check @Iso.subset
@Iso.subset : {α : Type u_1} → {p : α → Prop} → [DecidablePred p] → Iso α α
$ awk 'NR>=793 && NR<=796' PAPER.md
subset :: (α → Bool) → Iso α α
subset p = Iso f f where
f x | p x = Just x | otherwise = Nothing
```

The paper's `subset` takes **`α → Bool`**; `codec`'s takes **`{p : α → Prop}` plus a
`[DecidablePred p]`**. `[D8]` frames the departure as "decidable and proof-backed rather
than a free-form `Eq`" — a _representation of decidability_ change — when it is also a
**`Bool` → `Prop` kind** change. `[D8]` then argues at length (`README.md:456-462`) that
`satisfy` keeps a bare `UInt8 → Bool` "because it filters rather than decides" — which is
precisely `subset`'s paper type. The reasoning is coherent; the type change is not
mentioned.

**Verdict** UNDERCLAIMS.

**Exact fix** At `README.md:448`, add: "(the paper's `subset :: (α → Bool) → Iso α α`,
`PAPER.md:794`, takes a **`Bool`-valued** predicate; `codec`'s takes `{p : α → Prop}` with a
`[DecidablePred p]`, so this departure is predicate-_kind_ as well as decidability.)"

---

### PA-N5 — `[S2]`'s correction is a correction of a correction, stacked

**Location** `README.md:646-674`.

The substance is faithful — `PAPER.md:432` (`token :: δ Char`), `:484` (`parse :: Parser α →
String → [α]`), `:555` (`print :: Printer α → α → Maybe String`) — so only `Syntax → Codec`
is a pure rename, as claimed. The defect is that `README.md:658-673` corrects the same earlier
sentence twice in two consecutive paragraphs ("An earlier revision called it 'a method
selected by the value's `Printer α` instance'… that is `[S2]`'s one real over-claim",
immediately followed by "**Not '`[D6]`'s typeclass-to-value move', which an earlier revision
cited here**").

**Exact fix** Merge into one parenthetical naming both corrections.

---

### PA-N6 — five `PAPER.md:NNN` line citations all resolve, and nothing asserts them

**Location** `README.md:894-895` (`PAPER.md:433-439`, `:647`), `README.md:960` (`:266`),
`README.md:974-975` (`:783-791`, `:789`).

I checked every one:

```
$ awk 'NR>=433 && NR<=439' PAPER.md   -> many :: Syntax δ ⇒ δ α → δ [α] / many p / = nil $ pure () / | cons $ p / ∗ many p
$ awk 'NR==647' PAPER.md              -> pure x = Rel [(x, "")]
$ awk 'NR==266' PAPER.md              -> We will generally not be very strict with the invariant stated above
$ awk 'NR>=783 && NR<=792' PAPER.md   -> NR==789 is  element :: Eq α ⇒ α → Iso () α
```

All five correct. But `PAPER.md` is a vendored artefact and no check reads it:

```
$ grep -c 'PAPER.md' scripts/*.lean flake.nix
(0 in every file)
```

which is exactly the shape the README's own gate section forbids ("a number a reader cannot
re-derive from a command will be wrong within one change", `README.md:1655-1658`).

**Exact fix** Convert to section references (`§3.4 the `many` declaration`, `§4.3 `pure x =
Rel [(x, "")]`, `§3.1 the invariant`, `§5.1 `element`/`Eq``), which are stable; or add these
five to whatever check reads `PAPER.md` (none currently does).

---

## Part 1 in full — every `[Dn]`/`[Sn]`, including the clean ones

| id      | README line | paper anchor verified                                                                                                                                                                                                       | verdict                                                                                                                                                                                                                                                                                 |
| ------- | ----------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `[D1]`  | 77          | `PAPER.md:466-468` (`newtype Parser`), `:432` (`token :: δ Char`), `:589-590` (`data Rel`)                                                                                                                                  | FAITHFUL+PROVED (`#check @Codec.byte : Codec UInt8`)                                                                                                                                                                                                                                    |
| `[D2]`  | 99          | `:479` (`parse … = [x \| (x,"") ← p s]`), `:589-590`                                                                                                                                                                        | FAITHFUL+PROVED (`Codec.bidir` `[propext, Quot.sound]`)                                                                                                                                                                                                                                 |
| `[D3]`  | 159         | `:404-408` (§3.3: `Parser                                                                                                                                                                                                   | `backtracks,`Printer                                                                                                                                                                                                                                                                    | ` left-biased) | FAITHFUL+PROVED (`Rel`'s `alt` arm `Codec/Codec.lean:262`; `decode`'s at `Codec/Decode.lean:38`; `encode`'s `< | >`at`Codec/Encode.lean:33`) |
| `[D4]`  | 201         | `:1043-1047` (`ignore :: α → Iso α ()`, "all values of α are mapped to ()")                                                                                                                                                 | FAITHFUL+PROVED — see PA-S4, PA-N1                                                                                                                                                                                                                                                      |
| `[D5]`  | 353         | `:687-691`                                                                                                                                                                                                                  | FAITHFUL+PROVED — see PA-N2                                                                                                                                                                                                                                                             |
| `[D6]`  | 379         | `:425-432` (`class … ⇒ Syntax δ`)                                                                                                                                                                                           | FAITHFUL (a choice, correctly) — but the reason differs from the code: PA-S1                                                                                                                                                                                                            |
| `[D7]`  | 391         | `:836-841`, `:864`, `:912`                                                                                                                                                                                                  | FAITHFUL+UNPROVED-by-design (`grep -rn iterate Codec/` → three prose comments only) — PA-S3                                                                                                                                                                                             |
| `[D8]`  | 433         | `:794` (`subset :: (α → Bool) → …`), `:789` (`element :: Eq α ⇒ …`)                                                                                                                                                         | FAITHFUL+PROVED — PA-N4                                                                                                                                                                                                                                                                 |
| `[D9]`  | 480         | **no paper anchor**                                                                                                                                                                                                         | MIS-FILED — PA-M2                                                                                                                                                                                                                                                                       |
| `[D10]` | 507         | **no paper anchor**                                                                                                                                                                                                         | MIS-FILED — PA-M2                                                                                                                                                                                                                                                                       |
| `[S1]`  | 526         | `:266-273` (the softened invariant), `:1331-1333` (the "how the invariants of `Iso` values could be encoded in a dependently typed language" line — quoted from `PAPER.md:1331-1333`, read with `awk 'NR>=1331&&NR<=1333'`) | FAITHFUL+PROVED; all 13 footprints measured, exactly as stated (table in Part 4); `#print Iso.law` → `fun α β self => self.3` (a projection, as `README.md:812-820` says)                                                                                                               |
| `[S2]`  | 646         | `:432`, `:484`, `:555`, `:425-432`                                                                                                                                                                                          | FAITHFUL+PROVED — PA-N5                                                                                                                                                                                                                                                                 |
| `[S3]`  | 675         | `:413-414` ("two elementary syntax descriptions: token and pure")                                                                                                                                                           | FAITHFUL+PROVED for the leaf claim (`#print Codec` → seven, `satisfy` extra and stated); `takeWhile`'s four laws `[propext, Quot.sound]`/`[propext]` — PA-S5, PA-N3                                                                                                                     |
| `[S4]`  | 855         | `:889-906` (the `foldl` machine)                                                                                                                                                                                            | FAITHFUL+PROVED; both `#check`s the README gives are exact: `@Iso.foldl : (i : Iso (α × β) α) → (measure : α → Nat) → Iso.MeasureDecreases measure i → Iso (α × List β) α`, `@Iso.foldr : (i : Iso (β × α) α) → (measure : α → Nat) → MeasureDecreasesR measure i → Iso (α × List β) α` |
| `[S5]`  | 888         | `:433-439`, `:647`                                                                                                                                                                                                          | FAITHFUL+PROVED (`relRepeat_nil` `[propext]`)                                                                                                                                                                                                                                           |
| `[S6]`  | 912         | `:433-439` (`many` on the class)                                                                                                                                                                                            | FAITHFUL; the _reason_ overclaims — PA-S2                                                                                                                                                                                                                                               |
| `[S7]`  | 956         | `:266-273`, `:785-792`                                                                                                                                                                                                      | FAITHFUL+PROVED in `basen`: `#eval trimFor 10 "7"/"007"/"  7"` → `some [55]`, `some [55]`, `some [55]`; `#print axioms BaseN.RadixCodec.numeralIso` → `[propext, Quot.sound]`; `structure Normal` is at `Codec/Normal.lean:133` as cited                                                |

---

## Part 2 — non-`[Dn]`/`[Sn]` claims

| location                                                       | claim                                                                                                                                                              | verdict                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             |
| -------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------ | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `README.md:1474-1481` ("Bottom line for a porter", five items) | (1) law as a type, (2) bytes, (3) full backtracking → soundness laws unconditional, (4) strict iso rules out a lossy `Iso`, (5) description is an ordinary value   | **VERIFIED, all five.** (3): `Codec.roundtrip`, `bidir`, `decode_spec`, `encode_rel` all `[propext, Quot.sound]`. (5): `#print Codec` → a 7-constructor inductive. The qualification at `README.md:1483-1490` is also correct.                                                                                                                                                                                                                                                                                                                                                                      |
| `README.md:1480-1481`                                          | "Reproduce those first; **the rest is bookkeeping you can re-derive**."                                                                                            | **OVERCLAIM.** False for the `decodeOne` gate: `Codec.decodeOne_not_complete_of_functional_aligned` proves the obvious predicate (`Functional ∧ RelAligned`) does not close completeness, and `AGENTS.md`'s `codec-decodeone-completeness` records that it took a whole change to find `TotalFirst`. That is a research step with a recorded wrong turn, not bookkeeping. **Fix:** append "— **except the `decodeOne` gate**, where the obvious predicate is insufficient and `Codec.TotalFirst` is the one that distributes."                                                                      |
| `README.md:1499` (the `structure Iso` block)                   | `law : ∀ a b, apply a = some b ↔ unapply b = some a`                                                                                                               | **VERIFIED exactly** (`Codec/Iso.lean:27-33`).                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      |
| `README.md:1511` (the `decode`/`encode` block)                 | `decode (d : Codec α) {n : Nat} (s : Bytes n) : List (α × Suffix n)`; `encode d x : Option (Sigma fun n => Bytes n)`                                               | **VERIFIED** — `@Codec.decode` and `@Codec.encode` print `Option ((n : Nat) × Bytes n)` (Lean's `Sigma` notation), same shape.                                                                                                                                                                                                                                                                                                                                                                                                                                                                      |
| `README.md:1517`                                               | "`encode d x = some ⟨n, s⟩ → (x, Suffix.empty n) ∈ decode d s` (roundtrip, **unconditional**)"                                                                     | **VERIFIED.** `@Codec.roundtrip : (d : Codec α) (x : α) (n : Nat) (s : Bytes n) → encode d x = some ⟨n, s⟩ → (x, Suffix.empty n) ∈ decode d s` — no hypotheses.                                                                                                                                                                                                                                                                                                                                                                                                                                     |
| `README.md:1522-1524`                                          | "the two theorems above hold **unconditionally** for every description — no solver, no per-combinator gate, no prefix-disjointness condition"                      | **VERIFIED.** Both are structural inductions on `d`; neither takes a `Functional`/`Unambiguous` premise.                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            |
| `README.md:1527-1542`                                          | the uniqueness laws are conditional on `Unambiguous`/`Functional`/`RelAligned`/`LengthDet`/`LengthConst`/`huniq`, and "each family has a supplier at `Codec.byte`" | **VERIFIED, all named suppliers exist.** `#check` (`scratch/pa_probe26.lean`): `Codec.relAligned_byte : Codec.RelAligned Codec.byte.Rel`, `Codec.lengthConst_byte : Codec.LengthConst Codec.byte.Rel 1`, `Codec.lengthDet_byte : Codec.LengthDet Codec.byte.Rel`, `Codec.huniq_byte : …`, `Codec.unambiguous_byte : Codec.byte.Unambiguous`. Footprints: `huniq_byte`, `lengthDet_byte`, `uniqSeq_not_congruent`, `uniqSeq_not_relAligned` all `[propext, Quot.sound]`.                                                                                                                             |
| `README.md:1544-1546`                                          | "The pair that _does_ close a composition is `Functional d ∧ RelAligned (Rel d)` — that is what `decodeArray_unique` uses"                                         | **VERIFIED** by `#check`/docstring of `Codec.decodeArray_unique`.                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   |
| `README.md:1565-1566`                                          | the three generic primitives are "`[propext, Quot.sound]`-only, `#print axioms` run per lemma"                                                                     | **OVERCLAIMS for one of three** — `Iso.ofTotal` is `[propext]`. See PA-N3.                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                          |
| `README.md:1569-1584`                                          | `isoConsumesByte` is called in-tree **once**, in `countSuccConsumesByte`; "the claim is true of the source and **unverifiable by proxy**"                          | **VERIFIED for the call count; the "unverifiable" half is overstated.** `grep -n 'isoConsumesByte' Codec/*.lean` → `Codec/Combinators.lean:410` (the call), `Codec/Decode.lean:173` (prose), `Codec/Sound.lean:171` (the declaration) — exactly the three kinds of place the README names; plus `Axioms.lean:1391, 3876, 3878` for the gate. `grep -c` per file: `Combinators.lean:1, Decode.lean:1, Sound.lean:1, Codec.lean:0`. So a one-line grep _does_ verify it; what no gate arm asserts is the _referrer count_. **Fix:** "the claim is verifiable by one grep but no gate arm asserts it". |
| `README.md:1590-1600`                                          | the `decodeWholeOne` theorem count "is two, and it comes from an environment walk"                                                                                 | **PARTIALLY VERIFIED.** Both named theorems exist and are `[propext, Quot.sound]`. The _exclusivity_ ("exactly") needs the walk — see U1.                                                                                                                                                                                                                                                                                                                                                                                                                                                           |
| `README.md:1712-1716`                                          | "`byteSlice_spec`, `blitBytes_spec` and `commitRemainder_spec` report no axioms at all, while `findByte_spec` reports `[propext]`"                                 | **VERIFIED, exactly as written.**                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   |
| `README.md:1718-1726`                                          | `findByte`'s body is a constructive `Nat`-recursion (`Codec.findFrom`), not `Array.findIdx?`, and the five content laws are `[propext, Quot.sound]`-only           | **VERIFIED.** `Codec/ByteSlice.lean:150-153` is `def findFrom (a) (b) (k) : Option Nat := match h : a[k]? with …`; `findFrom_sound/_least/_min/_complete/_finds` all `[propext, Quot.sound]`.                                                                                                                                                                                                                                                                                                                                                                                                       |
| `README.md:430`                                                | "`Iso.foldl`'s `apply` returns `none` on a seed that still unapplies"                                                                                              | **VERIFIED** — `Iso.foldl`'s docstring at `Codec/Iso.lean:735` says so.                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             |
| `README.md:418-424`                                            | composing `chainl1` needs **five** things                                                                                                                          | **VERIFIED for four of five by signature**: `@Codec.relChainl1 : (f : Iso (α × β × α) α) → (measure : α → Nat) → MeasureDecreases measure f → Codec α → Codec β → α → {n} → Bytes n → Prop` and `@Codec.decodeChainl1 … (op : Codec β) → (op.seq arg).ConsumesByte → {n} → Bytes n → …`. The fifth (a terminal seed) is a property, not a parameter — the README says so.                                                                                                                                                                                                                           |
| `README.md:943-944`                                            | "`relSepBy`/`decodeSepBy`/`encodeSepBy` and `relChainr1`/`decodeChainr1`/`encodeChainr1` … the paper defines none of these"                                        | **VERIFIED.** `grep -c sepBy PAPER.md` → `0`; `PAPER.md:994-997` defines `chainl1` only. `#check` on all six resolves.                                                                                                                                                                                                                                                                                                                                                                                                                                                                              |
| `README.md:945-951`                                            | `sepBy` here is one-or-more, and "there is **no** zero-or-more triple"                                                                                             | **VERIFIED by statement**: `@Codec.relSepBy : (p : Codec α) → (sep : Codec Unit) → …` and `grep -n 'sepBy0\|decodeSepBy0' Codec/` → none (the module header at `Codec/Combinators.lean:623` says so explicitly).                                                                                                                                                                                                                                                                                                                                                                                    |
| `README.md:1051-1069` (the `[Wn]` census)                      | seven entries: 3 findings + 2 trust boundaries + 1 judgement + 1 scoping, `checks.weaknesses` asserts it                                                           | **VERIFIED.** `grep -n '\*\*\[W[0-9]\*\*' README.md` → `W1, W3, W7, W2, W4, W5, W6` — seven ids, each once; `3+2+1+1 = 7`.                                                                                                                                                                                                                                                                                                                                                                                                                                                                          |
| `README.md:1107-1110` (`[W7]`)                                 | `varintValue_lt` bounds a run of `k` members below `128^(k+1)`                                                                                                     | **VERIFIED** — `grep -n 'varintValue_lt' ../lean-basen/BaseN/Varint.lean` locates it; `BaseN.Varint.varintValue_ne_toNat_128` measured `[propext]`.                                                                                                                                                                                                                                                                                                                                                                                                                                                 |
| `README.md:561-563`                                            | `basen`'s `numeralIso` is "a fourteenth unconditional `Iso` … in a different package and **therefore outside this list**"                                          | **VERIFIED**, and it is exactly the treatment `[D9]`/`[D10]` fail to get (PA-M2).                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   |
| `README.md:1318-1326`                                          | `ignore`'s own `g ()` is `Just x`, so "one fixed run" is an instantiation, not `ignore` itself                                                                     | **VERIFIED** — `PAPER.md:1044-1046`: `ignore x = Iso f g where f = Just (); g () = Just x`.                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                         |
| `README.md:1300-1306`                                          | the paper's §4.4 cost is exponential worst case **and** a space leak, and `codec`'s `Suffix n` avoids the copying half                                             | **VERIFIED for the paper** (`PAPER.md:695-698`: "suffers from an exponential worst-case complexity and a space leak due to unlimited backtracking which limits its applicability to large inputs"). The `codec` half is a design claim, correctly hedged at `README.md:1308-1318` as an _unmeasured inference_.                                                                                                                                                                                                                                                                                     |

---

## Part 3 — does the tree do something the README never mentions?

I looked for behaviour differences from the paper with no `[Dn]` anchor, in the places a port
actually diverges: the two interpreters, the relation, the encoder's partiality, and the `Iso`
layer.

1. **`decode`'s result carries a `Suffix n`, not a string.** Covered (`README.md:1303-1305`,
   `:1211`). Not a departure.
2. **`decode (pure x)` returns `(x, id)` at _any_ `n`, while `Rel (pure x) x s` holds only at
   `n = 0`.** Measured: `Codec/Decode.lean:40` is `| Codec.pure x => [(x, Suffix.id n s)]`;
   `Codec/Codec.lean:264` is `| Codec.pure x₀ => x = x₀ ∧ n = 0`. The decoder is _more
   permissive_ than the relation, which is exactly `[D2]`'s design and is what `decode_spec`'s
   `∃ s₀` expresses. **Covered.**
3. **`Codec.satisfy` is an eighth leaf with no paper analogue.** Stated at `README.md:443-446`
   and `Codec/Codec.lean:57` ("no BE/LE/fixed-width/`varint`/text/tagged-sum constructor exists
   or will be added"). **Covered.**
4. **`encode` is left-biased where `decode` is not.** `Codec/Encode.lean:33`: `| Codec.alt d₁
d₂ => encode d₁ x <|> encode d₂ x`. The paper's `Printer` `|` is `mplus` — also left-biased
   (`PAPER.md:568-569`). Covered at `README.md:160` and by the multiplicity note at
   `README.md:190-198`. **Covered.**
5. **The `Codec.pure` constructor carries a `[DecidableEq α]` that `Rel` never uses.**
   `#print Codec` shows `Codec.pure : {α : Type} → [DecidableEq α] → α → Codec α`, while
   `Rel`'s arm is the proposition `x = x₀ ∧ n = 0`. The paper has the same shape
   (`pure :: Eq α ⇒ α → δ α`, `PAPER.md:431`), so this is **faithful** — but it means no
   `Codec` value can be written at an `α` without `DecidableEq`, a real downstream constraint
   for `lean-ip`/`lean-text` that `[S3]`'s porter list never mentions. **Faithful, unstated.
   NITPICK:** one line under `[S3]`.
6. **Nothing else.** I compared `Rel`'s seven arms against `PAPER.md:589-650`
   (`instance IsoFunctor Rel` / `ProductFunctor Rel` / `Alternative Rel` / `Syntax Rel`) one at
   a time — `iso` filters through `apply`, `seq` is the cross product with `++`, `alt` is `++`,
   `pure` is `(x, "")`, `byte` is `token` — and each `codec` arm is the length-indexed
   transport of the paper's. **No unadvertised departure found.**

---

## Part 4 — every footprint claim measured

All by `nix develop --command lake env lean scratch/pa_probe*.lean`. Docstrings and README
were **not** trusted; each line is a `#print axioms` output.

```
'Codec.roundtrip'                  [propext, Quot.sound]     README:32, 1517 (unconditional, ✓)
'Codec.bidir'                      [propext, Quot.sound]     README:123
'Codec.decode_spec'                [propext, Quot.sound]     README:1208
'Codec.encode_rel'                 [propext, Quot.sound]     README:801
'Codec.huniq_not_derivable'        [propext, Quot.sound]     README:1093 (right footprint, wrong theorem — PA-M1)
'Codec.huniq_not_derivable_full'   [propext, Quot.sound]     README:1099
'Codec.huniq_byte'                 [propext, Quot.sound]     README:1531
'Codec.lengthDet_byte'             [propext, Quot.sound]
'Iso.id'..'Iso.optionSome'         12 x [propext] + Iso.inverse axiom-free     README:551 (✓ exactly)
'Codec.byteSlice_spec'             no axioms                 README:1713 (✓)
'Codec.blitBytes_spec'             no axioms                 README:1713 (✓)
'Codec.commitRemainder_spec'       no axioms                 README:1713 (✓)
'Codec.findByte_spec'              [propext]                 README:1714 (✓)
'Codec.findFrom_sound/_least/_min/_complete/_finds'
                                   5 x [propext, Quot.sound] README:1723-1724 (✓)
'Codec.seqConsumesByte'            [propext, Quot.sound]
'Codec.isoConsumesByte'            [propext, Quot.sound]
'Iso.ofTotal'                      [propext]                 README:1565 says the PAIR — PA-N3
'Codec.decodeWholeOne_eq'          [propext, Quot.sound]
'Codec.decodeWholeOneBytes_eq'     [propext, Quot.sound]     Axioms.lean:215-217 (✓)
'Codec.decodeNormal_encode'        [propext]
'Codec.decodeNormal_of_fixed'      [propext]
'Iso.unfoldBy_sound'               [propext]
'Iso.counterMeasureDecreases'      [propext]
'Codec.decodeTakeWhile_spec'       [propext, Quot.sound]
'Codec.encodeTakeWhile_rel'        [propext, Quot.sound]
'Codec.encodeTakeWhile_ne_none'    [propext]
'Codec.encodeTakeWhile_of_decode'  [propext, Quot.sound]
'Codec.relTakeWhile_functional'    [propext, Quot.sound]
'Codec.relTakeWhile_cast'          [propext]
'Codec.decodeSepBy_spec'           [propext, Quot.sound]
'Codec.encodeSepBy_of_decode'      [propext, Quot.sound]
'Codec.relSepBy_functional'        [propext, Quot.sound]
'Codec.encodeChainl1_of_decode'    [propext, Quot.sound]
'Codec.encodeChainl1_injective_of_unambiguous' [propext, Quot.sound]
'Codec.decodeOne_mem'              [propext, Quot.sound]
'Codec.decodeArray_unique'         [propext, Quot.sound]
'Codec.decodeOne_not_complete_of_functional_aligned' [Quot.sound]
'Codec.totalFirst_seq'             [propext]
'Codec.exists_decodeOne_of_totalFirst' [propext]
'Codec.not_firstResult_counterexample' [propext, Quot.sound]
'Codec.decodeFull_spec'            [propext, Quot.sound]
'Codec.encode_of_decode'           [propext, Quot.sound]
'Codec.encode_injective_of_unambiguous' [propext, Quot.sound]
'Codec.uniqSeqIso'                 [propext]
'Codec.uniqSeqUnitIso'             [propext]
'Iso.counterIsoR'                  [propext]
'Codec.decodeArray_eq'             [propext, Quot.sound]     README:808, 1688
'Codec.decodeFullArrayRoot_eq'     [propext, Quot.sound]
'Codec.encodeArray_eq'             [propext, Quot.sound]
'Codec.encodeByteArrayBytes_eq'    [propext, Quot.sound]
'Codec.decodeFullArray_spec'       [propext, Quot.sound]
'Codec.decodeWholeBytes_eq'        [propext, Quot.sound]
'Codec.encodeWhole_eq'             [propext, Quot.sound]
'Codec.encodeWholeRepeat_eq'       [propext, Quot.sound]
'Codec.encodeWholeBytes_toList'    [propext, Quot.sound]
'Codec.uniqSeq_not_congruent'      [propext, Quot.sound]
'Codec.uniqSeq_not_relAligned'     [propext, Quot.sound]
'Codec.relRepeat_nil'              [propext]
'Codec.decodeRepeat_spec'          [propext, Quot.sound]
'Codec.encodeRepeat_rel'           [propext, Quot.sound]
'Codec.encodeRepeat_ne_none'       [propext]
BaseN.Radix.not_isRadix_128        [propext, Quot.sound]     (measured in ../lean-basen's shell)
BaseN.Radix.digitVal_128           no axioms
BaseN.Radix.servesDigits_b128      no axioms
BaseN.RadixCodec.numeralIso        [propext, Quot.sound]
BaseN.Varint.varintValue_ne_toNat_128  [propext]
```

**Zero `Classical.choice` and zero `sorryAx` on every line above.** The only footprint claim I
could falsify is `Iso.ofTotal` at `README.md:1565` (PA-N3) — described as
`[propext, Quot.sound]`-only when it is `[propext]` alone, which is a subset but not the set,
the exact distinction `README.md:549-552` gets right for `Iso.inverse`.

My probes are left in `scratch/` (`pa_probe1`–`pa_probe25`, `pa_probe_bs*`, `pa_probe_s7.lean`;
`scratch/` is gitignored), so every number above is re-derivable by one command.

---

## Part 5 — necessity of each departure

"Necessary" = forced by the host language or by the theorem to be proved. "A design choice
dressed as a necessity" = the paper's abstraction would have worked at an affordable cost.

| id                            | necessary?                                                                                                                                                                                                                                                                                                                                                                                                                    | what the alternative would cost                                                                                                                                                                              |
| ----------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| `[D1]` bytes                  | **Weakly necessary** for the stated goal. Lean's `String` is not a byte sequence, so `token : Codec Char` would force every binary format to pay a text layer.                                                                                                                                                                                                                                                                | A `Char` leaf plus one `Bytes n → String` `Iso`: one extra layer, no theorem lost. So this is a **choice**, and the README files it as one ("codec targets binary"), not as a necessity. **Correct filing.** |
| `[D2]` list decoder           | **Necessary given `[S1]`**, and this is the one anchor where the necessity is real. `bidir` is an `↔` precisely because every remainder is retained; the paper's `parse` filters at `""` (`PAPER.md:479`), which loses the reverse direction.                                                                                                                                                                                 | The paper's `[α]` result: `roundtrip` survives, `bidir` degrades to one direction. **Correctly filed.**                                                                                                      |
| `[D3]` backtracking union     | **Necessary consequence of `[D2]`** — a committed `\|` would make `Rel` and `decode` two relations and the agreement a proof obligation.                                                                                                                                                                                                                                                                                      | `../fstar-codec`'s trade. **Correctly filed.**                                                                                                                                                               |
| `[D4]` no `ignore`            | **Necessary given `[S1]`'s field.** The quantifier argument is sound (PA-N1's `α := Unit` edge case does not bite because `ignore` is at arbitrary `α`).                                                                                                                                                                                                                                                                      | Relaxing the _field_ costs every theorem in the tree; the `Normal` quotient costs one layer. **Correctly filed** — and `[S7]` discharges the alternative downstream, which is the right architecture.        |
| `[D5]` no prefix-disjointness | **Necessary consequence of `[D3]`** (no premise exists for a condition to strengthen). Correctly filed as a _corollary_, not an independent departure.                                                                                                                                                                                                                                                                        | Requiring disjointness makes `many` underivable (`[]` is a prefix of everything). Nothing to fix.                                                                                                            |
| `[D6]` description as a value | **A design choice, and the README says so.** The typeclass compiles (PA-S1, measured); what it does not give is a finite case list.                                                                                                                                                                                                                                                                                           | The typeclass turns `[S1]`'s "proved for every description" into a per-instance obligation. **Choice, correctly filed as a cost** — the defect is only that `[S6]` leans on it as a necessity (PA-S2).       |
| `[D7]` no `iterate`           | **Necessary**, for two reasons, only the weaker stated (PA-S3).                                                                                                                                                                                                                                                                                                                                                               | `iterate` needs fuel/measure _and_ the two fixpoints, which are false in general. No alternative.                                                                                                            |
| `[D8]` `Decidable`            | **A choice.** At `UInt8` both `Eq` and `DecidableEq` exist. The README's own argument ("`subset` decides, `satisfy` filters") justifies it as _obligation placement_, not necessity, and does.                                                                                                                                                                                                                                | `[DecidableEq α]` is `Prop`-backed and so cannot be wrong; `Eq α` can. A real win, correctly filed as a departure (it _adds_ a hypothesis) rather than a strengthening.                                      |
| `[D9]` two predicates         | **Not a departure from the paper at all** (PA-M2): a `lean-basen` refactor of its own layer.                                                                                                                                                                                                                                                                                                                                  | —                                                                                                                                                                                                            |
| `[D10]` no `numeralIso 128`   | **Not a departure from the paper** (PA-M2). And its own argument ("would have to pick one spelling as canonical — and which one is not a property of the value") is _weakened_ by `[S7]`, whose entire content is that canonicity **is** produced by a normaliser. `[D10]`'s defensible content is different and unstated: a varint's length encodes a continuation structure, so no `normF`-shaped normaliser exists for it. | —                                                                                                                                                                                                            |
| `[S1]`–`[S7]`                 | all strengthenings; none claims necessity, so nothing to check.                                                                                                                                                                                                                                                                                                                                                               | —                                                                                                                                                                                                            |

**Net.** Genuinely forced: `[D1]` (weakly), `[D2]`, `[D3]`, `[D4]`, `[D5]`, `[D7]`.
Correctly-filed choices: `[D6]`, `[D8]`. **Not departures from the paper at all: `[D9]`,
`[D10]`.** No departure in the list is a design choice dressed as a necessity _in its own
anchor_ — the one place a choice is dressed as necessity is `[S6]`, and that is a
strengthening, not a departure.

---

## Part 6 — the porter's test

**Would a faithful from-scratch implementation of `PAPER.md` give an equivalent library?**
Not from `PAPER.md` alone — and that is correct, because `PAPER.md` is a
parser/pretty-printer combinators paper, not a binary codec. **The README's "bottom line for
a porter" is the bridge, and I verified all five of its items** (Part 2, first row). So the
bottom line is **substantially correct**, with one overclaim.

**Where a from-scratch porter would diverge without knowing, in order of damage:**

1. **They would write the inverse law as prose, because the paper relaxes it**
   (`PAPER.md:266-273`). The answer is the `[S1]` + `[D4]` + `[S7]` triangle, and the three
   anchors are 450 lines apart, each carrying two or three correction histories, and the
   actual _mechanism_ (`Normal`, the fixed-point subtype) lives in `basen`. **This is the
   repository's biggest porter risk and it is a packaging risk, not a correctness one.**
   **Fix:** `[D4]` is where the porter looks for "what about `ignore`" — add one sentence
   there pointing at `[S7]` as the mechanism, since `[S7]` is 700 lines later.
2. **They would implement `iterate`** (`PAPER.md:864`) and hit the non-totality first, which
   the README does not name (PA-S3). **This is the one place a porter loses a session the
   README could have saved them.**
3. **They would write `chainl1` as a description** (`PAPER.md:994-997`) and find it needs five
   things no signature in the paper mentions. The README states this completely and correctly
   (`README.md:418-424`), and `#check` confirms four of the five are parameters.
4. **They would miss that `sepBy`/`chainl1` are one-or-more.** `PAPER.md:994` gives `chainl1`
   with no emptiness statement and `relSepBy` is `False` on `[]`. The README says so
   (`README.md:945-951`). **Correct.**
5. **They would not implement `decodeOne`, `TotalFirst`, `decodeWholeOne`,
   `decodeWholeOneBytes`, `Iso.ofTotal`, `ConsumesByte`, `sepBy`, `chainr1` or the `satisfy`
   leaf**, none of which is in `PAPER.md`. Correctly advertised as "`codec`'s own faithful
   additions" (`README.md:942-944`) and in Scope (`README.md:1605-1617`). **The word
   "faithful" is doing work though:** `decodeOne` is provably _incomplete_
   (`Codec.decodeOne_not_complete_of_functional_aligned`), so "faithful" means "faithful to
   §4.4's _strategy_ of splitting a grammar", not "equivalent to the paper's parser". `[D3]`'s
   scope paragraph (`README.md:186-198`) says this correctly; `[S6]`'s one-line version does
   not.

**Refutation of the strongest reading of the porter claim.** "the rest is **bookkeeping you
can re-derive**" (`README.md:1480-1481`) is false for the `decodeOne` gate — see the Part 2
row and PA-S3's neighbour in the fix list.

---

## Refuted / could not confirm

### Refuted (I hypothesised a defect and measurement killed it)

- **R1 — "`[D2]` is mis-filed as a departure; it is a strengthening."** Refuted.
  `[α]` and `[(α, String)]` are different observations for the same input, so "observable
  semantics change" is the right side of the README's own definition (`README.md:57-60`).
- **R2 — "`Iso.nil :: Iso Unit (List α)` departs from the paper's `nil :: Iso () (List α)`
  and this is unlisted."** Refuted. `Unit` and `()` are the same type; `#check @Iso.nil` →
  `{α} → Iso Unit (List α)`.
- **R3 — "`[S5]`'s `PAPER.md:433-439` citation is off by one."** Refuted —
  `awk 'NR>=433&&NR<=439' PAPER.md` prints the `many` declaration and its `nil $ pure ()`
  branch exactly.
- **R4 — "`[W3]`'s `[true]` / `[false, false]` witness claim is wrong."** Refuted.
  `Codec/Sound.lean:1542-1568` has `uniqCounterexample_single` at `[true]` and
  `uniqCounterexample_pair` at `[false, false]`, both at `n = 2`, both
  `relRepeat uniqCounterexampleRel … 2 (fun _ => 0)` — the same two-byte string.
- **R5 — "`[D4]`'s `True ↔ a = x` reduction is wrong because both sides are `Prop`s."**
  Refuted — `example (x h : α) : ((True ↔ h = x) ↔ h = x)` closes. Only the `α := Unit` edge
  case is worth noting (PA-N1), and it does not bite.
- **R6 — "`[S1]`'s 13-name list is short by the fold pair / counter isos."** Refuted —
  `README.md:565-608` handles exactly that (`13 + 4 + 2 = 19`) and the decomposition is
  arithmetic-correct as printed.
- **R7 — "`Codec.alt`'s premise-free justification in `[D5]` is vacuous."** Refuted.
  `#print Codec` → `alt : {α} → Codec α → Codec α → Codec α`, and `Rel`'s arm is
  `Rel d₁ x s ∨ Rel d₂ x s` (`Codec/Codec.lean:262`) — a genuine disjunction.

### Could not confirm (and the measurement that would settle each)

- **U1 — `README.md:1590-1600`'s "**exactly** `decodeWholeOne_eq` and
  `decodeWholeOneBytes_eq`"** (the environment walk). Both exist and both are
  `[propext, Quot.sound]`, but I did not re-implement the `thmInfo` name-component walk, so
  _exclusivity_ is unverified. **Settling measurement:** run the walk (`thmInfo` in the
  `Codec` namespace with `decodeWholeOne` in a name component) and count.
- **U2 — `[S3]`'s "`fill` and `decodeNormal` are **not** `Codec` values".** I read
  `#check`-shaped types in `Codec/Normal.lean` and they are not `Codec`-valued, but I did not
  run the walk. **Settling measurement:** `scripts/count-values.lean`.
- **U3 — `README.md:1714`'s _causal explanation_ of `findByte_spec`'s `[propext]`** ("it
  reduces through `Array.getElem?`"). The footprint is verified and the body does use
  `a[k]?` (`Codec/ByteSlice.lean:151`), but the claim that `getElem?`'s bound decision is
  what _contributes_ `propext` is a proof-dependency claim no `#print axioms` settles — it
  measures the lemma's axioms, not their causes. **Settling measurement:** none cheap; I
  record it UNVERIFIED rather than asserting either way.
- **U4 — `[D10]`'s claim that a `numeralIso 128` "would have to pick one of several spellings
  … and which one is not a property of the value".** I did not attempt a `normF`-shaped
  normaliser at radix 128, so I cannot falsify it. My _suspicion_ — stated as a suspicion and
  not a finding — is that it sits awkwardly beside `[S7]`, whose whole mechanism is that
  canonicity **is** produced by the normaliser and is therefore a strengthening, not an
  impossibility. If the two anchors disagree, the defect is in `[D10]`'s reasoning. **Settling
  measurement:** state `normF 128`/`trimFor 128` for varint spellings and check whether
  `toNat 128` is a function on `Normal (List UInt8) (normF 128)` — a `basen` proof
  obligation, not a reading.
- **U5 — `[D9]`'s "the four exhaustive matches".** The "seven constructors" is **confirmed**
  (`BaseN/Radix.lean:549-556` lists `b2 b4 b8 b10 b16 b32 b64` — exactly seven). The "four"
  I could not pin: `grep -cE 'cases (hr|h|hrad) (<;>|with)' BaseN/Radix.lean
BaseN/RadixCodec.lean` returns `6` and `6`, and several of those `cases` are on non-`IsRadix`
  hypotheses. **Settling measurement:** an environment walk for declarations whose _statement_
  mentions `IsRadix` and whose proof eliminates it — a `grep` cannot answer either way.
- **U6 — every performance figure (`[W6]` and the whole Performance section).** Out of scope
  per the mandate (host load ~51; another reviewer owns performance). Nothing in this report
  depends on one.

---

## Ranking and the three fixes that matter most

1. **PA-M1 (MUST)** — `[W3]` puts "the paper conjectured `huniq` derivable" in the paper's
   mouth; `grep -c huniq PAPER.md` → `0`. Six-line fix, and it also corrects the
   wrong-theorem citation in the same entry.
2. **PA-M2 (MUST)** — `[D9]`/`[D10]` are `lean-basen`'s departures filed in `codec`'s
   "complete record of every place `codec` departs", in a document that elsewhere (`[S3]`,
   `[W5]`, `README.md:562`) says core ships no format. Move or relabel them.
3. **PA-S2 + PA-S3 (SHOULD)** — the two "necessity" arguments understate what is actually
   forced: `[S6]`'s "the mutual-inductive escape fails the universe check" is falsified by a
   ten-line `ProductiveS` + `ManyNode` that elaborates clean
   (`scratch/pa_probe24.lean`); `[D7]` omits the totality obstruction entirely
   (`scratch/pa_probe18.lean` — the termination checker rejects the unfuelled `driver`).

**Everything else is wording, cross-reference, or an unprinted reconciliation.** No theorem
in the tree disagrees with a sentence in the README about what it proves, and no stated
footprint is wrong except `Iso.ofTotal`'s one-word set (PA-N3). The defects are all in the
sentence _around_ the theorem — this repository's recorded defect class — and this round adds
two instances of it that no existing gate arm can see: **a citation to a paper that does not
say the thing** (PA-M1) and **a necessity argument that a ten-line elaboration refutes**
(PA-S2).
