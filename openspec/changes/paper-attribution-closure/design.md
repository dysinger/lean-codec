# Design — `paper-attribution-closure`

## Context

The `paper-adherence` reviewer checked every `[Dn]`/`[Sn]` anchor against `PAPER.md` and
the Lean tree, in both directions, and classified each
`FAITHFUL+PROVED` / `FAITHFUL+UNPROVED` / `MISCHARACTERISES-PAPER` / `OVERCLAIMS` /
`UNDERCLAIMS`. Its result, which is the premise of this change:

> **Nothing in the tree disagrees with a sentence about what it proves.** Every one of
> ~65 `#print axioms` claims is `Classical.choice`-free and matches, except `Iso.ofTotal`
> (`[propext]`, not `[propext, Quot.sound]` — filed in `docs-truth-closure`).
> **The defects are all in the prose around a correct theorem**, and specifically in what
> that prose attributes to `PAPER.md`.

That separation is the whole design constraint: **this change corrects attribution, not
mathematics.** Not one departure is removed. Each is a true fact about the code that is
filed against the wrong authority.

## Goals / Non-Goals

**Goals.** Make every claim about `PAPER.md` checkable or unattributed; correct the four
measured misattributions; install the arm that keeps the class closed.

**Non-Goals.** No change to any `[Dn]`'s _content_ as a statement about `codec` — only to
whom it is attributed and which reason is given. No new departure. No proof.

## Decisions

### D1 — `[W3]`: the refutation is `codec`'s, and the paper is not credited with a conjecture

**Measured:** `grep -c huniq PAPER.md` → **0**. The paper has no `huniq`, and no notion of
"productive" from which a derivability question could arise.

The refutation is real, machine-checked, and worth keeping: `huniq_not_derivable_full`
existentially quantifies a step relation that is unambiguous and productive yet admits two
distinct fully-consuming parses of the same bytes. **That is `codec`'s finding about its
own `huniq` hypothesis**, and it becomes stronger when stated that way — a refutation of
something the paper does say would be a refutation of the paper; a refutation of a
property `codec` itself needs is a finding about `codec`'s own interface.

The two-sentence fix:

- "the paper conjectured `huniq` derivable and Lean refutes it" → deleted;
- "`PAPER.md` has no notion of `huniq`; this implementation needs one, and proves it does
  not follow from the properties the paper does impose" → inserted.

**A second defect in the same entry:** it cites `huniq_not_derivable` for a claim that
`Codec/Sound.lean:1567-1573`'s docstring says that theorem does not carry (the cited
theorem is the small witness form; the general statement is
`huniq_not_derivable_full`). The citation is corrected to the theorem whose docstring
carries the claim, and the arm below asserts the correspondence.

### D2 — `[D9]`/`[D10]` move to the package that owns them, and `codec` points

**Measured:** `grep -rn 'ServesDigits\|IsRadix\|numeralIso' Codec/` → **0 hits**. All three
are `lean-basen`'s. `[S3]` and `[W5]` both state that core ships no format.

Three options, and the choice is not a preference:

1. **Move the entries to `lean-basen`'s departures record.** Chosen. It is where they are
   true, and `basen` already keeps a `CHANGELOG.md` with its own decisions; the departures
   list is the natural home and needs one section added.
2. Leave them in `codec` marked "this entry is `basen`'s". Refused: the list's stated
   premise — "every place `codec` departs" — would become false in a way a reader cannot
   see without following every entry.
3. Delete them. Refused: they are real departures of the ecosystem, and a deletion loses
   information a porter needs.

`codec`'s README keeps a one-line pointer, because a porter of `codec` should know the
sibling package departs and where the record is.

### D3 — `[S6]` and `[D7]` are one fix: the obstruction is termination, not the universe

**`[S6]` is falsified by measurement.** It says the mutual-inductive escape "fails the
universe check". The reviewer wrote the escape — a structural `ProductiveS` with no `Rel`,
and a `ManyNode` carrying it — and it **elaborates clean** (`scratch/pa_probe24.lean`).

**`[D7]` gives a lesser reason.** It omits that the paper's `driver` is non-terminating at
`step = some`, so `iterate` has no total Lean term **before any law is involved** (the
termination checker rejects it, `scratch/pa_probe18.lean`).

These are one defect stated twice: **the impossibility is termination, and both anchors
reach for a different explanation.** Fixing one without the other leaves the reader with
the false one, because a reader who consults `[S6]` for "why not `many`" will not read
`[D7]`.

The corrected text states: the escape elaborates; it does not help, because the _paper's_
construction it would house is non-terminating; and the derived-relation triple exists
because it is the total spelling of a construction whose literal form is not.

**This is the finding that most deserves the fix**, because an impossibility claim that is
false discourages an attempt that would have worked — and its converse, a correct
impossibility, saves a session. Both must be true or neither is worth reading.

### D4 — The arm: quote the passage, or do not attribute

The mechanism reuses the shape `codec` already has for footprint claims: split the anchor's
prose, extract the claim, compare with the source.

For each `[Dn]`/`[Sn]` anchor that claims a paper citation:

- the quoted passage SHALL occur in `PAPER.md` (normalised whitespace), and
- the cited declaration's docstring SHALL state the claim it is cited for.

**And the arm fails when it cannot find a quote it expects** — never skips. A citation
checker that silently matches nothing is the `blind` vocabulary hole of round nine; the
report's own two instances (`[W3]`'s conjecture, `[S6]`'s universe check) are exactly the
kind of claim a permissive matcher would pass.

**Scope, deliberately narrow.** The arm checks anchors that _claim a citation_
(`"the paper …"`, a `PAPER.md:NNN` reference, a quoted passage). It does **not** attempt to
judge whether a paraphrase is faithful — that is a reading, not a check, and a checker that
guesses is worse than none. The narrow arm closes the measured class; the faithful-paraphrase
question stays a reviewer's job, which is how it was found.

### D5 — `PAPER.md:NNN` line citations are asserted to resolve

`PA-N6`: five `PAPER.md:NNN` citations all resolve today and **nothing asserts them**. A
line citation is the cheapest kind of claim to rot (any edit above the line moves it), and
this project's recorded history is that such numbers drift silently. The arm asserts each
cited line number is within `PAPER.md`'s length and that the cited line's text contains the
quoted fragment, where one is given.

## Risks / Trade-offs

- **The arm being too clever.** Mitigated by the narrow scope (D4) and by requiring a
  **failing** mutation for every rule added.
- **The `[D9]`/`[D10]` move touching `basen`.** It is a `basen` README/CHANGELOG addition,
  not a code change; `basen`'s gate does not read its README, which is
  `docs-truth-closure`'s axis and not this one.
- **Cost:** low. No proofs; one new arm.

## Migration Plan

One commit: the four prose corrections plus the arm, in `lean-codec`, with the `basen`
record addition in the same session. Sync the delta, archive.

## Open Questions

None. Every claim here has a probe in `openspec/reviews/paper-adherence.md`.
