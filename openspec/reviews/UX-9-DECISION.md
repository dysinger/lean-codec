# UX-9 — the most correct solution, decided by measurement

**Verdict: the reviewer's proposed `mapInput` operator is the right _shape_ and is
provable, but it is not the right _fix_ for UX-9, and the correct solution is in
`codec`'s own `Normal`/`Iso` machinery.** The hedge in `codec-diagnostics-and-split`
("needs a `Normalizer`-shaped decision… may need its own change") was avoidance; the
answer is settled below and lands in `codec-consumer-surface`.

## What was measured (probes in `scratch/ux9-*.lean`, all `decide`-closed)

The reviewer proposed:

```lean
def mapInput (f : UInt8 → UInt8) (hf : ∀ c, f (f c) = f c) : Codec α → Codec α
  -- satisfy p ↦ satisfy (p ∘ f); everything else carried through
```

and said it comes "with the roundtrip law". Three facts, each a proof:

**FACT 1 — the roundtrip does hold for `satisfy`.** With `fold` mapping `'a'↦'A'` and
`isA` accepting `'A'` only:

```
encode (mapInput fold … (.satisfy isA)) 0x61 = some ⟨1, ·⟩      -- succeeded
decode (mapInput fold … (.satisfy isA)) 0x61 = [97]             -- the raw byte, and it roundtrips
encode (.satisfy isA) 0x61               = none                 -- the STRICT codec refuses it
```

I expected this to break (I had assumed `encode` tests the raw byte while `decode`
tests `p ∘ f` — they do, but the decoded _value_ is the raw byte, so the laws align).
**I was wrong, and the measurement is why this file exists.** A reviewer's claim that
survives a probe is a result, not an assumption.

**FACT 2 — the decisive one: `mapInput` widens the _value_ set, which is not what
case-insensitivity is.** The lifted codec accepts `0x61` _as a value_. The strict
codec cannot encode it (`isA 0x61 = false`), and no `codec` law relates the two. So
`mapInput p` is **a different codec over a different value type**, not the same codec
over a larger input alphabet. A consumer that then encodes what it decoded is
encoding values the format does not have.

**FACT 3 — it does not compose with what UX-9 is about.** UX-9 is about a hex _group_
inside a larger address. `mapInput` lifted over a `seq` normalises **every branch**,
including the hostname leg where case is data — which is exactly the defect UX-9
names ("a mixed grammar where case matters in the hostname and not in the numerals").

## Why the reviewer's operator is nevertheless the right _shape_

Lifting a byte-map inside a description is a real, provable operation, and it is
worth having. It is the right tool for a codec whose **whole** language is
case-insensitive (a DNS label, a hex string at top level). It is the wrong tool for a
sub-field of a mixed grammar. The library already has the right tool for that case,
and it is `Normal`.

## The correct solution: `Normal` on the _sub-`Iso`_, not on the buffer

UX-9's stated obstacle is real and is the thing to fix:

```
Codec.decodeNormal : Normalizer S norm → Iso α (Normal S norm) → S → Option α
```

`S` is **the whole input**. For a hex group — a suffix of a larger address — the
normal form of the address is not the normal form of each of its groups, so
`decodeNormal` cannot be applied to a field.

**But the `Iso` layer already composes.** An `Iso α β` is a bijection with its law as
a field, and `Iso` has `trans`, `prod`, `inverse`. So a **case-insensitive field is an
`Iso` between the value and its `Normal` quotient, used at that field's own type** —
no `Codec`-level lifting is needed, and mixed grammars are handled because each field
carries its own normal form:

```
   field : Iso UInt8 (Normal (Bytes 1) upper)      -- case-insensitive hex digit
   whole : Codec (UInt8 × …)                       -- composed with `seq`, the hostname legs
                                                   -- using `.satisfy` directly
```

That is `[D4]`'s own answer applied at the field rather than the buffer. The thing
that is **missing** is that nothing in the library states you can do it: `Normal.lean`'s
"What this layer does NOT do" says the layer is length- and carrier-agnostic, but
never says the quotient may be taken **per field**. And the concrete
`upperBytes : Bytes n → Bytes n` is a `basen`-internal function with no `codec`
equivalent, so a `codec` consumer cannot write the field-level `Iso` at all.

**So the correct fix has three parts, all small and all in `codec`:**

1. **A `codec`-level byte-wise normaliser**, `upperByte : UInt8 → UInt8` with its
   `idem`, and the `Normalizer (Bytes n) (map upperByte)`. It is `basen`'s function,
   moved up (`UX-17`'s move, done _now_ rather than deferred — it is the prerequisite).
2. **`Normal`'s docstring states the per-field use**, with the mixed-grammar case as
   its worked example. Five lines of prose that would have saved the reviewer's probe.
3. **`Iso.fieldNormal`** — a constructor for "this field is read modulo `norm`",
   defined for a **fixed-width** field (`Bytes k`), where `norm` preserves length by
   construction. That is the case a grammar actually has, and it is the case
   `Normal.lean` already says is sound.

**And nothing is lifted over `Codec`.** A `Codec`-level `mapInput` is offered as
`Codec.mapInput` **for the whole-language case only**, documented as "this changes the
accepted value set — use the field-level `Iso` for a sub-field", because FACT 2 makes
the distinction a fact rather than a preference.

## What this settles

| question                               | answer                                                                                                                                                                              |
| -------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Is the reviewer's `mapInput` provable? | **Yes** — FACT 1, `decide`-closed.                                                                                                                                                  |
| Is it the fix for UX-9?                | **No** — FACT 2 widens the value set; FACT 3 normalises every branch.                                                                                                               |
| Is UX-9's obstacle real?               | **Yes** — `decodeNormal` is whole-input only, documented correctly.                                                                                                                 |
| The correct fix                        | field-level `Iso` over `Normal`, which needs (a) `upperByte` in `codec`, (b) the docstring, (c) `Iso.fieldNormal` — and `Codec.mapInput` _beside_ it, scoped to whole-language use. |
| Does it need its own change?           | **No.** It is three small pieces in `codec`, and it belongs beside `codec-consumer-surface`'s `Iso.ofPartial` — the same layer, the same session.                                   |

Probes: `scratch/ux9-ANSWER.lean` (Facts 1–3), `scratch/ux9-EXACT.lean` (the four
`decide`-closed facts), `scratch/ux9-l.lean` (the value-set difference).
