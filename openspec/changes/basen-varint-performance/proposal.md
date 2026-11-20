# Proposal — `basen-varint-performance`

## Why

`basen-varint-radix` (archived 2026-11-19) landed varint as a **correctness** layer and
left its **performance** half open on purpose — `tasks.md` §11.4–11.6, three items with
their causes named and measured. Archiving moved them out of a live change and into a
history document whose own status is "do not reopen", so they currently have **no owner
and no tracking**. This change is that successor: it gives the deferred work a live home.

The three items, restated as this change's input:

| archived | what it says                                                                                                                                                                |
| -------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| **11.4** | `Varint.lean` is the only decoder in `BaseN/` that cannot take the library's substrate: `Run.decodeFull` is `Bytes n → Option (List α)`, but `varintValue : List UInt8 → …` |
| **11.5** | four traversals and ≈22 heap objects for a 5-byte decode, with four named causes (the run decomposition, `ms ++ [t]`, `.map group`, the `foldr` re-walk)                    |
| **11.6** | there is no C yardstick for varint, and adding one is a **repo-wide rule amendment first**                                                                                  |

**Why now, and why this order.** `AGENTS.md`'s standing rule is that a figure must come
from the lane that printed it, and this repo has recorded **four** separate cases of a
performance number attributed to a named cause and later withdrawn — the sharpest being
`packedCands`' "3 ns/call", whose sink was a `.length` constant and so **folded the call
away**. Adding a faster varint path _before_ a lane can tell the two apart would be the
fifth. So the ordering is **yardstick → path**, not both at once: §11.5 says it, and the
owner has already accepted a deferral for exactly this reason once.

**And there is a contradiction to resolve, not inherit.** The archived §11.6 says in one
sentence that a future C path _"should adopt `fstar`'s `EC_Overflow`-at-`2^32` rule"_, and
in the next that _"that choice belongs to the change that builds the C path"_ — i.e. it
both states and defers its own decision. `../fstar-codec` is also internally inconsistent
(two layers, two answers), and `lean-codec`'s `README.md` `[W7]` records the **opposite**
trade — an unbounded result with the bound merely proved — as _accepted_. This change
resolves that in `design.md` D2 against the repo's own three tests, rather than citing a
sibling.

## What Changes

- **A varint C reference parser**, the second hand-written reference in the tree — a
  **deliberate amendment** to `AGENTS.md`'s "Do not add a second such file", argued in
  `design.md` D1 and recorded in `README.md` where the rule lives (its `[W2]`/`[S3]`).
- **A bench lane that measures varint against it**, with the same non-invariance discipline
  the `Bench.lean` burst rows already carry, so a hoisted or elided call is a build failure
  rather than a good number.
- **A single-pass decoder returning value and consumed length**, added **beside** the
  existing run-decomposition function rather than replacing it — the archived §11.5 states
  why: the laws are stated over the decomposition, so replacing it would mean re-deriving
  every dependent proof.
- **A proved agreement** between the two paths, so the faster one is not a second
  definition of the format but a refinement of the one that is proved.

**Not in this change** (stated so it is not read as an omission): any width rejection.
D2 may conclude that varint stays unbounded; if so, the conclusion is recorded as a
decision with its reason, not left as silence.

## Capabilities

### New Capabilities

None. The performance of an existing layer is not a new behaviour; the one behaviour that
could change is whether the package gains a measured, proved-equal faster path — and that
belongs on the requirement that already owns varint's shape.

### Modified Capabilities

- `basen`: the requirement **A terminator-delimited numeral is served as a run** gains the
  faster path as a stated surface — a single-pass decode proved to agree with the run
  decomposition, and the shape of the substrate it takes. Its existing scenarios are
  carried through unchanged; the delta adds to that block rather than rewriting it.

## Impact

- **`../lean-basen/BaseN/Varint.lean`** — the single-pass decoder and its agreement theorem.
- **`../lean-basen/Axioms.lean`** — new laws pinned; the gate fails until they are.
- **`../lean-basen/Bench.lean`** — the varint lane, with its value checks and non-invariance
  assertions.
- **`lean-codec`** — `AGENTS.md`'s "do not add a second such file" rule amended to name the
  varint reference and why; `README.md`'s weakness section (`[W7]`) and `[S3]`'s C
  exception updated to cover it; both READMEs' cross-reference sentence if the departure
  record moves.
- **`lean-codec/Codec/CRef.c` is untouched** — the new reference is a separate file in the
  `basen` package, because `basen`'s formats are where varint lives (`[S3]`: core ships no
  concrete format). `basen` has **no** C object linked today (`grep -n moreLinkObjs
lakefile.lean` → no match), so this is new wiring, not a copy: a `cRef`-shaped object
  target, `moreLinkObjs` on `lean_exe bench`, and a `default.nix` path — the four pieces
  `codec`'s own reference needed (`lakefile.lean:58-83`, `Bench.lean:1237`,
  `default.nix:119-121`).
