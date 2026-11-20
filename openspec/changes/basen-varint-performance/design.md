# Design — `basen-varint-performance`

## Context

`basen`'s varint is a **proved** layer with an **unmeasured** cost. Measured state, from
`../lean-basen` at the archive commit:

```
varintRun    : List UInt8 → Option (List UInt8 × UInt8)   -- the decomposition
varintValue  : List UInt8 → Option Nat                    -- consumes the decomposition
              = match varintRun bs with
                | none => none
                | some (ms, t) => some (shiftFold ((ms ++ [t]).map group))
```

Four traversals and ≈22 heap objects for a 5-byte input, per the archived §11.5, with four
named causes: `varintRun`'s per-byte `cons`/`Prod`/`some`, `ms ++ [t]` (a second list plus
a discarded singleton), `.map group` (a third), and `shiftFold`'s re-walk. **No lane
measures any of it**: `grep -i varint BaseN/Bench.lean` → no match, and `basen` links no C
object at all (`grep -n moreLinkObjs lakefile.lean` → no match).

> **Provenance of the two figures, because only one of them is measured here.**
> `tasks.md` 1.2 read the **four traversals** off the code and confirmed the count, one
> per line (`Varint.lean:127`, `:295` ×2, `:135`). The **`≈22 heap objects` is the
> prior session's estimate and could not be measured on this toolchain** — 4.35.0
> exports no allocation counter (`lean_get_allocated_memory` is C++-mangled only,
> `lean/alloc.h` does not exist in the build, and `Gc.getStats` is not a constant).
> `tasks.md` 1.1 records all three routes and their errors. **No lane in this change
> prints an allocation figure**, so this number is quoted history, never a measurement,
> and nothing downstream should restate it.

Two constraints shape every decision below.

**The laws are stated over the decomposition.** `varintRun_member_high`,
`varintRun_term_clear`, `varintRun_reassemble`, `varintRun_consumed_pos` all quantify over
`varintRun`'s output. Replacing that function re-derives every dependent proof — the
`basen-radix`-scale work §11.5 names as the reason the single pass was deferred.

**This repo's performance record is a record of withdrawn numbers.** `packedCands` went
91 → 32 → ~430 → 3 → 75 → 86, and the **3 is withdrawn outright** because its sink was a
`.length` constant and the call was folded away. A faster varint path measured by a lane
that can fold the call would be the fifth instance of the same defect.

## Goals / Non-Goals

**Goals:**

- A C reference parser for varint, so a speed claim has a yardstick in the same run.
- A bench lane that value-checks and non-invariance-checks it, so the yardstick cannot be
  folded away.
- A single-pass decoder returning value and consumed length, **beside** `varintRun` and
  proved equal to `varintValue`, taking the library's substrate.
- The width question decided and recorded, not inherited.

**Non-Goals:**

- Replacing `varintRun`. The laws stay over it (see Goals: "beside").
- A width **rejection** at the pure layer. D2 decides what is claimed; whatever it decides,
  no new rejection surface is built here.
- Optimising the seven positional bases. Only varint is in scope.
- A throughput target. The owner has set no ratio to hit; the requirement is to say
  honestly where it stands, with named causes.

## Decisions

### D1 — A second C reference is a rule amendment, and `basen` is where it belongs

`AGENTS.md` says: _"`Codec/`'s directory holds exactly one file that is not part of the
library: `Codec/CRef.c` … Do not add a second such file."_ That sentence is scoped to
**`Codec/`** — `lean-codec`'s source directory. This change adds
`BaseN/CRefVarint.c` in **`basen`**, a different repository, where no such file exists
today. So the reading that requires an amendment is the _generalised_ one ("only one
bench-reference parser in the ecosystem"), and the conservative choice is to treat it as
amended anyway: an agent reading only the sentence would otherwise be blocked or, worse,
add a file believing the rule did not apply.

**The amendment, to be landed in `AGENTS.md` in the same commit as the file:**
restate the rule as _one bench-only reference parser per package, each named in that
package's `AGENTS.md` and `README.md`_, and name both instances. The invariants the
original sentence protects are unchanged and SHALL be preserved verbatim for the new file:
bench-only, **no `@[extern]` in the library**, not in the axiom gate, not reachable from any
`BaseN` module.

**Why `basen` and not `lean-codec`:** `[S3]` — core ships no concrete format, and
`AGENTS.md` records that a `Codec/Examples.lean` written in core was **removed** as an
`[S3]` breach. Varint lives in `basen`; its yardstick belongs beside it.

**Alternative rejected:** extend `Codec/CRef.c` to cover varint. It would put a concrete
format's parser in core, which is the `[S3]` breach already ruled out, and it would make one
`.c` file serve two packages' claims with no ownership boundary.

### D2 — The width: state the bound, claim no rejection, and record the contradiction

The archived §11.6 says a future C path _"should adopt `fstar`'s `EC_Overflow`-at-`2^32`
rule"_ and, in the next sentence, that _"that choice belongs to the change that builds the C
path."_ That is this change. Resolving it against the repo's three tests rather than a
sibling:

| test                     | verdict for a `2^32` rejection                                                                                                                                           |
| ------------------------ | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| performant C             | neutral — both the bounded and unbounded forms lower fine                                                                                                                |
| clean proofs             | **against** — a `UInt32` reject adds a case to every law over the fold, including `varintValue_lt`, and `[W7]` records that a limit imposed here cannot be enforced here |
| host-language perfection | **against** — `Nat` is unbounded and the layer has one honest object                                                                                                     |

**Decision: the pure layer keeps stating its bound and claims no rejection.** The existing
`varintValue_lt` (a run of `k` members decodes below `128^(k+1)`) is the statement; `[W7]`
already records the absence of a width as an accepted weakness with its cost. The C
reference parser **also** does not reject, so the two are the same function on every input
the lane feeds them — a yardstick that disagreed with the spec on the domain it measures
would be measuring a different function.

**Recorded as a refutation, so it is not re-derived:** the archived "should adopt
`EC_Overflow`" is **withdrawn here**, and `../fstar-codec`'s inconsistency (unbounded pure
spec beside a `2^32` C reject, its `[W10]` calling that a gap) is the evidence that adopting
it would import a documented inconsistency rather than fix one.

### D3 — Single pass returns `Nat × Nat`, and the agreement is one theorem

New surface, names provisional until implementation:

```
varintValueAt : List UInt8 → Option (Nat × Nat)   -- (value, consumed)
```

One traversal, no intermediate list. It is **`varintRun`'s client-side replacement only** —
`varintValue` stays, and the agreement is the law:

```
theorem varintValueAt_eq (bs : List UInt8) :
  varintValueAt bs = (varintValue bs).map (fun v => (v, consumedOf bs))
```

i.e. same value, and the consumed length is the one `varintRun_consumed` already pins. The
whole cost argument then rests on **one** proof obligation, which is the point: the faster
path is not a second definition, it is a fold of the same function.

**Note on the return type, because it is a decision and not an accident:** the pair is
`Nat × Nat` rather than a `Sigma`, so a caller cannot depend on the two components'
relationship in the type — that relationship is `varintValueAt_eq`'s content, stated once,
rather than a structure that would need its own laws.

### D4 — The substrate: `Bytes n` at the entry point, `List` inside until proven

Archived §11.4 wants the entry point to take the library's substrate. The honest ordering
is to add it as **another entry point** (`varintValueBytes : (n : Nat) → Bytes n → …`),
proved to agree with the `List` form through the existing conversion, rather than converting
the whole module. Wholesale conversion is the `basen-radix`-scale re-derivation D1/D3 avoid.

There is a real cost to this and it is stated rather than hidden: a `Bytes n` caller still
materialises a list at the boundary unless the single pass consumes the array directly.
Whether it can — an `Array`-indexed single pass over the packed carrier — is a
**measurement question for the lane**, not a design assertion, and it is the first thing
the lane should tell us.

### D5 — The lane must assert non-invariance, not non-zero-ness

The discipline is `benchBurst`'s: assert that a row's `measure` **varies with the call
index**, not merely that it is non-zero, because the two catch different folds (a hoisted
loop returns one value forever; an elided one returns varying zeros). The varint lane SHALL
use it, and SHALL value-check each path against the other **before** printing any timing.

**It is re-implemented in `basen`, and the reason is a design fact rather than a
constraint to weigh.** `benchBurst` lives in `lean-codec`'s `Bench.lean`, which is an **exe
root** exported as `packages.bench`; `basen` takes `codec` as a source directory and thus
builds only its library, so it never sees that file. **Bench is local project benchmarking
and is not redistributed** — there is no `Bench` library, and none should be created to make
one importable. So the alternative of moving the harness into a shared library module is
**withdrawn**: it would turn a local benchmark into a redistributable dependency surface,
which is outside any change's scope. Task 2.4 re-implements the four properties that matter
(warm-up outside the span, a call-index-varying measure, min/median/max, and the
non-invariance assertion) and requires the duplication to be named on both sides.

## Risks / Trade-offs

- **The measurement may show no win.** If the single pass is within the lane's noise of
  `varintValue`, say so and keep the simpler function. A path that exists only to be slower
  than the one it replaced is a liability; this decision is the lane's, not ours in advance.
- **`basen` gains its first linked C object**, so `default.nix`'s sandboxed bench build
  grows a path that can break independently of Lean. Mitigation: the file is bench-only and
  its absence must fail the lane loudly rather than silently time a Lean fallback.
- **D1's amendment touches a rule other sessions cite.** Landing it in the same commit as
  the file keeps "the rule says one thing" and "the tree has one thing" from diverging.
- **D2 will look like backsliding** to a reader who remembers "should adopt `EC_Overflow`".
  Mitigated by recording the withdrawal with its three-test derivation rather than a
  sentence.
