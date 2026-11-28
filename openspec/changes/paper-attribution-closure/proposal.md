# Proposal — `paper-attribution-closure`

## Why

`README.md` is the document a porter reproduces `codec` from. Its `[Dn]`/`[Sn]` sections
are the _complete record_ of where this implementation departs from, or strengthens,
the paper — and `PAPER.md` is the paper. The `paper-adherence` reviewer checked all
~17 anchors against both, in both directions. **The tree is never wrong about what it
proves; the prose is wrong about the paper.** Four defects, each verified:

1. **`[W3]` attributes a conjecture the paper never makes.** The README says "the paper
   conjectured `huniq` derivable and Lean refutes it". `grep -c huniq PAPER.md` → **0**.
   The paper has no `huniq` and no notion of "productive". The refutation is real and
   machine-checked — **the attribution is invented**, and it is invented in the one place
   a porter would cite it as _the paper's_ error rather than this implementation's
   finding. Same entry also cites `huniq_not_derivable` for a claim
   `Codec/Sound.lean:1567-1573`'s own docstring says that theorem does not carry.

2. **`[D9]` and `[D10]` are `lean-basen` departures filed as `codec` departures.**
   `README.md` states that the `[Dn]` list is "every place **`codec`** departs".
   `grep -rn 'ServesDigits\|IsRadix\|numeralIso' Codec/` → **0 hits**; all three are
   `basen`'s. Meanwhile `[S3]` and `[W5]` both say core ships no format. The record
   therefore claims a departure for a package it says it does not contain.

3. **`[S6]`'s impossibility argument is false.** It says the mutual-inductive escape
   "fails the universe check". The reviewer wrote the escape in ten lines and it
   **elaborates clean** (`scratch/pa_probe24.lean`). This matters more than a citation
   error: an impossibility claim that is false tells a porter "do not attempt this",
   and the real reason a `many` _value_ is not derivable is different and worth stating.

4. **`[D7]` gives a reason for omitting `iterate` that is not the decisive one.** The
   decisive obstruction is that the paper's `driver` **does not terminate** at
   `step = some`, so `iterate` has no total Lean term before any law is involved (the
   termination checker rejects it — `scratch/pa_probe18.lean`). The stated reason is a
   lesser one, and a porter reading only `[D7]` will not know the wall is termination.

**Why this is a `MUST` and not pedantry.** Every other changeset in this batch changes
code or documentation of code. This one changes **claims about an external document**,
which no build can contradict. A false attribution in the departures table is worse than
a missing theorem, because a theorem's absence is discoverable and a wrong attribution
is cited as settled.

## What Changes

- **`[W3]` is restated as this implementation's finding, not the paper's.** The
  refutation stands and stays machine-checked; the sentence that attributes a conjecture
  to the paper is replaced by one that says what `PAPER.md` actually says (nothing about
  `huniq`), and the `huniq_not_derivable` citation is corrected to the theorem whose
  docstring carries the claim.
- **`[D9]`/`[D10]` move to `lean-basen`'s own departures record**, and `codec`'s README
  points at it rather than restating it. The `[Dn]` list then means what it says.
- **`[S6]` is corrected in the direction the measurement supports**: the mutual-inductive
  escape _elaborates_, and the real obstruction is stated (the same one `[D7]` gets
  wrong — termination — which is why the two are fixed together).
- **`[D7]` gains the decisive reason**: the paper's `driver` is non-terminating, proved by
  the termination checker rejecting it, and the `many`-value question is downstream of
  that.
- **A new requirement binds the class**: a claim about an external document SHALL cite
  it in a form a build can check — the quoted text SHALL be present in `PAPER.md`, or the
  claim SHALL not attribute anything to the paper.

**Not changed:** no proof, no definition. No departure is _removed_ — every one of the
four survives as a real fact about the code; what changes is what it is attributed to.

## Capabilities

### New Capabilities

None.

### Modified Capabilities

- `codec/docs-conformance`: one requirement MODIFIED ("A statement of a check's method
  matches the check" extends from _method_ to _attribution_) and one ADDED (`A claim
about the paper quotes it, or does not attribute`).

## Impact

- **Code:** `lean-codec/README.md` only. **No file under `Codec/` is touched, and no
  `basen` file is touched** — the `[D9]`/`[D10]` move is a README pointer to `basen`'s
  existing record.
- **The checker:** a new arm in `Axioms.lean` (or a sibling script under `checks.`) that
  reads each `[Dn]`/`[Sn]` anchor claiming a paper citation and asserts the quoted string
  occurs in `PAPER.md`. This is the same shape as the existing footprint arm: split the
  prose, extract the claim, compare with the source.
- **Risk:** medium-low. The risk is an arm that **cannot find** its citation and passes
  silently — which is why the arm fails on a missing quote rather than skipping, the
  same rule `docs-truth-closure` D2 imposes.
- **Ordering:** independent of the other changesets, but cheapest after
  `docs-truth-closure` (which installs the reader-arm machinery it reuses).
