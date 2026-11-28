# Design — `gate-universe-closure`

## Context

The `gate-and-coverage` reviewer asked whether the gate would catch a regression tomorrow.
Its answer was that the partition, the staleness checks and the both-direction arms are in
good shape — and that **two things escape, plus three spec-versus-code defects.**

The two escapes are the interesting ones because they are **structural**, not clerical:

1. `isInternalDetail` removes **1025** theorems and **165** defs from `basen`'s universe.
   That is the largest single removal step in either gate, it is **name-based** (so it fails
   silently by construction), and **no arm reports it**. `gatedNames` holds 704; the filter
   removes more than the gate contains.
2. `derivedPatternAudit` — the arm that audits name-based removal — reads
   `(BaseN).isPrefixOf nm && !isPrivateName nm && !nm.isInternalDetail`, i.e. **the audit's
   own input is filtered by the filter it audits.** A check applied to its own output is
   the definition of a check that answers to itself.

The three spec-versus-code defects share one cause: **nothing walks the specification.**
A scenario is a promise to a consumer, and no build reads it, so a scenario describing a
law that was never proved is green forever.

## Goals / Non-Goals

**Goals:** make the largest removal step a counted, asserted, per-pattern census; make the
audit read the unfiltered walk; make `basen`'s spec true of the tree, or make the tree true
of the spec.

**Non-Goals:** no change to a surviving theorem's statement. No new gate arm beyond the
filter census (the other arms are healthy; adding arms for their own sake is how a gate
becomes untouchable).

## Decisions

### D1 — `isInternalDetail` becomes a per-pattern census, asserted

The measurement is the argument: 1025 removed against 704 gated. A filter of that size with
no census means the gate's stated universe is off by a factor. The arm mirrors what
`isDerivedDefName` already has — a pattern list, a count per pattern, a count of patterns
that match nothing, all asserted.

**Why asserted and not printed:** this project has already paid for the printed version.
`docs-truth-closure` records a census whose printed figures were transcribed into a header
and rotted by 22 while every arm stayed green. The rule is uniform now.

### D2 — The audit reads the unfiltered walk

`GC-N7`'s defect is one line of predicate composition and it is the whole point: an arm
whose input is `!isInternalDetail nm` cannot see what `isInternalDetail` removed. The audit
walks the full namespace and reports what the filter took.

**The honest cost:** the audit's universe grows from ~700 to ~1900 in `basen`, so its
runtime grows. Accepted — a build that takes seconds longer and can see its own filter is
better than a fast one that cannot.

### D3 — `decodeHexFold ∘ encodeHex` is proved, because the statement is well-posed

The reviewer wrote the statement with a `sorry` and it **elaborates**; I reproduced that
independently. So the spec is not describing something impossible — it is describing
something absent.

The proof is two lemmas: `encodeHex_canonical` gives that the output's digits are in the
alphabet, and the missing half is that `upperBytes` fixes an all-uppercase string. Then
`decodeHexFold = Run.decodeFull hexRun` by definition and the roundtrip closes.

**Why prove rather than delete the scenario:** `decodeHexFold` is the tolerant decoder a
case-insensitive consumer uses, and "it inverts the encoder" is the property that makes it a
decoder of the format rather than a case-folding function. Deleting the claim would be
cheaper and would leave the consumer-facing fact unstated.

### D4 — The padded block: the spec states the language, and the decision is made in this change

This is the only **behaviour** decision in the batch, so it is stated as one.

The measurement: `b32BlockApply "MZTA===="` is `some [102,102]`; `decodeFullB32` accepts one
such block and rejects two, because the whole input falls to the **tail** when
`decodeRepeat b32BlockElem` returns an empty block list. So the acceptance is a property of
_where the bytes land_, not of a rule the base states.

Two options:

| option                                       | what it does                                                                                | cost                                                                                                                                             |
| -------------------------------------------- | ------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------ |
| **(a) Reject it at the whole-input decoder** | the language is exactly the encoder's image                                                 | one guard in `decodeFullB32` + a rejection law; **but** it changes the accepted language, so a consumer relying on the current acceptance breaks |
| **(b) State it and prove the law**           | the language is the encoder's image **plus** this shape; add a scenario and a law saying so | no behaviour change; a slightly larger language                                                                                                  |

**Chosen: (a)**, on the library's own stated principle that the decoder's accepted set
SHOULD be the encoder's image (`decodeFullB{64,32}_char_via_type` says exactly that:
"a byte string decodes iff it is the encoding of some canonical `B32`/`B64`") — and this
shape is **not** in the encoder's image, because the encoder never emits a lone padded
block. Option (b) would make that characterization law false, which is a strictly worse
outcome than a small guard.

**But the decision is deferred to measurement in task 1.3**, because it is a behaviour
change and the guard must be shown not to reject anything in the encoder's image. If the
guard cannot be stated without weakening the characterization law, the task switches to (b)
and records why. **What is refused either way is the current state: an accepted shape that
nothing states.**

### D5 — The `arity` field gains the law it lacks

`RunThenTail.arity` bounds the terminal tail's length. Both equality laws are green under any
value, which means the field is unconstrained by any theorem — flipping it `1`→`2` breaks a
_proof_, showing the proof uses it and no law states it.

The law: a decoded tail's length is within `arity`. It is the statement that makes the field
mean something, and it is what turns the `1`→`2` break from "some proof broke" into "the law
that says what `arity` is broke".

### D6 — The `_members`/cross-list attribution is corrected in the spec, and the correction is stated

The spec credited `_members` with catching a base listed in both lists. No `_members` law
reads both lists; the measured value of the cross-list equality (`allInstances_cover`) is
exactly that mutation, and §3's own record says the deletion mutation leaves `_members`'
remaining conjunct **true**.

This is a _sentence_ defect whose fix is a sentence — and it is recorded here rather than
silently edited because the repo has a habit of a fix introducing the next drift.

## Risks / Trade-offs

- **The filter census could be widened until it passes.** Mitigated by asserting **per
  pattern** and by asserting the count of patterns that match nothing (D1).
- **D4 changes behaviour.** That is why it is isolated: it must not share a commit with a
  count change, and its guard is mutation-tested both ways (rejects the lone block, accepts
  everything the encoder emits).
- **The audit's runtime.** Accepted in D2.
- **A spec that no arm walks is still walked by nothing.** This change fixes five measured
  defects; it does **not** install a spec-vs-environment checker, because a spec is prose and
  a naive checker would produce the vocabulary-hole defect at a new layer. Recorded as a
  follow-on, with the reason.

## Migration Plan

§1–§2 `codec` (gate), §3 `basen` (gate + the composition), §4 the padded decision, §5 the
`arity` law, §6 integration. Both repos in one session. **§4 alone if it lands with a
behaviour change** — it does not share a commit with a count.

## Open Questions

- Whether a spec-vs-environment checker is feasible without a vocabulary hole. Deferred;
  the five defects here are fixed by hand, and a checker that guesses is worse than the
  reviewers who found them.
