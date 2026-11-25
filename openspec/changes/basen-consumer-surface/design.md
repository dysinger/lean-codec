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

### D2 — The padded pair gets a `Run` by _naming the composition_, not by generalising `Run`

Base32/64 are block-run **+** terminal tail, and the tail is what makes a padded
input decode at all. `Run α` describes only the repeated part. Two shapes are
possible:

- **(a)** a new type `RunThenTail α` bundling a `Run (List α)`, a tail `Codec`,
  and the arity commitment;
- **(b)** a `Run (List UInt8)` whose `decodeFull` is defined as the existing
  composition, with the equality to `decodeFullB32`/`decodeFullB64` proved.

**Chosen: (b).** The specification asks for _one call shape_ and _proved
equality to the committed decoder_, and (b) delivers both while adding a value
rather than a type. Under (a) a consumer still writes two different calls — one
for the five, one for the pair — which is the problem stated in the proposal.

**The cost, named.** Under (b) the value is not literally `{ elem, step }` —
`decodeFull` must be the composition, so the value either overrides the inherited
decoder or the composition is a separate named function with an equality law.
Both are acceptable; the implementer takes whichever the type system permits
without weakening `Run.decodeFull` for the five bases, and **records which in the
commit message**. If overriding forces a change to `Common.Run`, the change is
withdrawn to a follow-up: `Run` is shared by five bases and a `codec`-adjacent
type, and editing it to serve the padded pair would be the tail wagging the dog.

**Concretely measured, so this is not speculative:** the pair's elements and both
witnesses exist (`b32BlockElem`/`b32BlockConsumesByte`, `b64BlockElem`/
`b64BlockConsumesByte`), `b64BlockElem_unambiguous` exists (`Base64.lean:565`),
and the `≤ 1` tail commitment is already inside `decodeFullB64`. **No new
mathematics beyond the equality law**, and if the equality turns out to need a
non-trivial lemma the implementer **stops and reports** — that would mean the
committed decoder is not the composition it is documented as, which is a finding,
not a task.

### D3 — The strict reader is a top-level function, not an `Iso` and not a `Codec`

`numeralText b ds : Option Nat`.

**Why not an `Iso`.** The strict reader is _not_ injective on the raw syntax —
`"007"` has no image — and its "inverse law" would have to say "the lax fold
agrees on the image", which is the lax law plus a guard. Reifying it as an `Iso`
would either rebuild `numeralIso` or state a law weaker than the one already
proved. The object a text parser needs is a _rejection_, and a function states a
rejection honestly.

**Why not a `Codec`-shaped value.** A numeral is not a `Codec` over a fixed
alphabet position: its length is not bounded by the description, and the natural
`Codec` encoding of "one or more digits" is the `relRepeat` triple, which returns
a run rather than a value. Forcing the `Codec` shape would make `lean-ip`'s
grammar carry a run where it wants a `Nat`.

**The contract is a biconditional, stated over `trimFor`, not over a new
predicate.** `numeralText b ds = toNat b ds ↔ trimFor b ds = some ds` — i.e. the
strict reader agrees with the lax fold **exactly** on the canonical forms. This
is the strongest statement available without a second notion of canonicity, and
it is what the spec's scenario asserts.

**The empty-input question is resolved, not deferred.** `toNat b [] = some 0`
(`toNat_nil`), and `trimFor b [] = none` (the empty input names no number, D4 of
`basen-radix`). So under the biconditional the strict reader **rejects** `[]`.
That is the desired behaviour (an IPv4 octet is not empty), it falls out of the
statement rather than being added as a case, and it is the one place the two
readings visibly differ — recorded as a scenario.

### D4 — The seven are enumerated from one source, in the `radixInstances` form

`runInstances : List (String × Sigma (fun α => Run α))` — or whatever shape the
existential permits — with `runInstances_length` and `runInstances_names`
asserted, mirroring `radixInstances`/`radixInstances_length`/
`radixInstances_radices` (`RadixTie.lean:1136-1145`).

**Why this shape and not a `Finset` of names.** The precedent exists and is
proved, and reusing it means the reviewer compares one list against another
rather than learning a second idiom.

**Why it is worth the existential cost.** Without it, "all seven have a `Run`" is
a claim in a docstring — the exact defect this repository has closed repeatedly
(a completeness claim that fails silently). With it, deleting `octRun` fails the
build.

**If the existential proves unworkable**, the fallback is a `List Nat` of radices
plus a `∀ b ∈ runInstances, ∃ r : Run _, …` — weaker (it does not name the
values) but still length- and membership-asserted. **The implementer reports
which was used**; the fallback is acceptable, an unasserted list is not.

### D5 — Every new public declaration lands pinned in the same commit

The repository's rule: a `BaseN` theorem with no `#guard_msgs` block and no
`gatedNames` entry makes the gate red. Every `Run` value and every new theorem
gets both in the commit that adds it, plus its `Axioms.lean` header-constant
update. There is no partial state.

**This is why the task breakdown has a hard stop after the five unpadded `Run`
values**: that is the last point where the gate is green and the work is
self-contained.

## Risks / Trade-offs

- **[D2's equality law turns out to need real work]** → Mitigation: the
  implementer measures it before writing the proof. If it needs a lemma beyond a
  `rfl`/`simp`-chain, **stop and report**: a committed decoder that is not the
  composition it is documented as is a defect in `basen`, not a task in this
  change.

- **[Overriding `Run.decodeFull` for the padded pair forces a `Common.Run`
  edit]** → Mitigation: refused. Changing a shared type to serve one pair risks
  the five bases and the `codec`-facing surface. Fall back to option (a) of D2 as
  a **follow-up change**, and this change ships the five plus D3.

- **[The existential in D4 is awkward over polymorphic elements]** → Mitigation:
  the `List Nat` + `∃ r : Run _` fallback, which still asserts length and
  membership. An unasserted list is the only unacceptable outcome.

- **[The strict reader's biconditional is false as stated]** → Mitigation: this
  is the highest-risk statement in the change. It is proved **first**, before any
  other Part-3 work, on `"7"`/`"007"`/`" 7"`/`""` at radix 10. If the
  biconditional fails, the true statement is found and the spec corrected in the
  same commit — the standard rule here — and the implementer **reports the
  counterexample** rather than narrowing the reader's behaviour silently.

- **[Scope creep into a `codec` change]** → Mitigation: the proposal names the
  probe as out of scope. If `takeWhile` or `alt` surfaces a `codec` problem while
  implementing this, it is **recorded in the change's tasks.md as a finding** and
  not acted on. That keeps it visible without opening a second changeset.

- **[Two-repo commit hazard]** → Mitigation: code commits go to `../lean-basen`,
  planning and spec to this repo. Both are committed per part; neither session
  ends with a half-committed pair.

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
