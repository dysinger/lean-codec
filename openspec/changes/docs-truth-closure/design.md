# Design — `docs-truth-closure`

## Context

Five reviewers audited both repositories on 2026-11-27. The soundness result was clean;
the documentation result was not. Twelve stated figures or claims were wrong, and
**two independent gate arms were green through all of them** because each repo has the
half of the check the other has:

| repo    | reads its own prose?        | asserts its own printed figures? |
| ------- | --------------------------- | -------------------------------- |
| `codec` | **no** — 0 `IO.FS.readFile` | yes — `expectedPub`, `expected*` |
| `basen` | yes — `headerNumbers` reads | **no** — block count, census     |

Each arm is therefore a check whose _input_ is not the document it claims to guard.
That is the project's recorded defect class (`codec-gate-denominators`,
`codec-drift-closure`) arriving one layer out: the gate checked its own constants
correctly and never checked the prose that restates them.

## Goals / Non-Goals

**Goals.** Make a stale number in either header a build failure in the repo that owns
it; make every printed census figure asserted; correct the twelve measured figures;
make `basen`'s README describe the surface that exists.

**Non-Goals.** No proof, definition or behaviour change. No arm that moves
`expectedPub`/`expectedDefs` — if one does, the task is wrong, because this change
adds no theorem. Not the API gaps, the performance figures, or the paper-attribution
defects: those change code and get their own changesets.

## Decisions

### D1 — The fix is symmetric: each repo grows the half it lacks

**Decided, not preferred.** The alternative — one arm in `codec` that reads `basen`'s
documents — is refused on a fact: `basen` is a separate git repository with a separate
flake, and `codec`'s build cannot read a path outside its own snapshot. A
cross-repository reader would also put `basen`'s staleness in `codec`'s build, failing
the wrong repo.

So: `codec`'s `headerNumbers` grows `IO.FS.readFile` over `Axioms.lean` itself plus
`README.md`'s quoted gate block (which `checks.gate-lines` already generates — this
change extends the covered set, it does not duplicate it). `basen`'s grows the
`expected*` constants for its block count and its census.

**The measured justification for symmetry:** every one of the twelve wrong numbers is
in the repo that lacked that half.

### D2 — Parse the numbers out of the prose, do not restate them in the arm

The reader arm SHALL **extract** figures from the document text and compare each with
the environment, rather than holding a second copy of the number.

A second copy is a mirror list, and this project has three recorded instances of a
mirror list drifting from the thing it mirrors (`scripts/gen-axioms.lean`'s
`propProjections`; round seven's list; round eight's three-to-four list). The arm
below is what `codec` already does for its footprint claims — split the source at a
delimiter and pull the figure out of the prose — applied to counts.

Concretely, for a header line reading

```
**447** public theorems are covered, by a partition with no third route:
| gated (`gatedNames`) | **365** | footprint pinned by `#print axioms` |
```

the arm finds the `**N**` after "public theorems" and the `**N**` in the `gated` row,
and compares each with `pub.size` / `gated.size`. **Mutation test:** change
`447` to `448` in the prose alone and the build must fail naming `448`.

**The trap this avoids, named because it is the one that has already fired:** a
`String.splitOn "**"` that finds nothing returns `[]` and the comparison silently
passes. The arm SHALL therefore **fail when it cannot find a figure it expects to
find**, not skip. An arm whose vocabulary silently does not match is the `blind`
docstring hole of round nine, and it reads as green.

### D3 — The allowlist decomposition is asserted part-by-part, not by total

`basen`'s allowlist prose says `46 + 14 = 60`. Measured: `49 + 11 = 60`. **The total is
right and the parts are wrong** — the precise shape `AGENTS.md` records ("a correct
total with wrong parts; only the sum was wrong"). A total-only assertion cannot see it.

So the arm asserts **three** numbers: the two parts and the sum, each against its own
`expected*`. The three `RunThenTail.mk.{inj,injEq,sizeOf_spec}` theorems were filed as
"not matched by the classifier" and **are** matched; the reason text moves with them,
because an allowlist entry whose reason is false is the defect the `both` arm exists to
catch.

### D4 — A figure with no command behind it is deleted, not estimated

`AGENTS.md`'s "26 more `codec` changes" and the `19.02–20.93×` interval's endpoints
reproduce under no reading. The option "work out what the author probably meant" is
refused: a number reconstructed by inference reads as measured and is not, which is
worse than its absence. Both are replaced by a pointer to the command.

This is `README.md`'s own rule (`[W6]`: quote the table, name the run) applied to the
engineering ledger.

### D5 — The five dead reviewer ids are recovered, and the recovery is the requirement

`codec-audit-round-seven` is cited at `Codec/Combinators.lean:1416` and
`Axioms.lean:297,306,948,1545`, and **no such change exists in the archive**. Two
readings are possible — the change was never written, or it was written and lost.

**The task measures which** (`git log --all --diff-filter=D -- '*round-seven*'`,
`git log --all -S 'round-seven'`) and then:

- if the commits exist, author the archived change from them;
- if not, **rewrite the five citations** to the change that actually made the change
  (`codec-audit-round-eight` for the `isBareProj` extraction, per `Axioms.lean:948`'s
  own parenthetical).

What is refused is leaving the citation. `codec/docs-conformance` already requires a
reviewer finding to resolve from the repository, and `checks.reviews` enforces it in
`codec` — the five ids escape because they are cited from **source and docstrings**,
not from an archived ledger, and `checks.reviews` reads the ledger only. That gap is
the finding; the id recovery is the fix.

## Risks / Trade-offs

- **Widening an arm until it passes.** The single realistic failure mode. Mitigated by
  mandatory mutation of every new assertion (D2's mutation is one digit).
- **A reader arm that is too strict** and fires on a legitimate reflow. Mitigated by
  binding a small, enumerated set of figures and by preferring the generated block
  (`checks.gate-lines`) wherever one already exists.
- **Cost:** low. No proof obligations. The risk is entirely in the arms being wrong in
  the permissive direction, which is why D2 forbids a silent no-match.

## Migration Plan

One commit per section, both repos committed in the same session (§2 and §3 touch the
two gates; the last commit in each repo lands together). The spec delta is synced and
archived after the gates are green.

## Open Questions

None. Every figure in this change has a measurement in `openspec/reviews/`.
