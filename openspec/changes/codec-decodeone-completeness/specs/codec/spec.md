# Spec delta — `codec`

## ADDED Requirements

### Requirement: The committed decoder is gated by a distributing predicate

Core MAY ship a second, explicitly gated surface that commits: a single-result decoder
whose choice returns the first non-`none` branch and whose sequencing commits to the
**first** left-hand result. It SHALL be **sound unconditionally**, and SHALL NOT be
presented as equal to the backtracking decoder without a hypothesis.

That hypothesis SHALL be a property of the **description** that **distributes over the
constructors**, not a property of the composite's result set. It SHALL be stated totally,
with no non-emptiness side condition, and SHALL be shown non-vacuous by a recorded
witness.

#### Scenario: The committed decoder returns the head of the backtracking result

- **WHEN** the committed decoder is evaluated at a cursor over a description that
  satisfies the distributing predicate
- **THEN** it returns exactly the first result the backtracking decoder returns at that
  cursor (`head?`), so it succeeds whenever the backtracking decoder is non-empty and it
  agrees with the unique result under the uniqueness hypotheses.

#### Scenario: A gap is refuted, not left open

- **WHEN** the committed decoder's completeness is found not to hold
- **THEN** the gap is closed as a **refutation** with a machine-checked counterexample —
  not recorded as open work — because a false statement cannot be closed by further proof
  of the same form, and an "open" label misleads the next session into attempting it.

#### Scenario: The whole-description hypothesis does not gate completeness

- **WHEN** a description has at most one backtracking result and therefore satisfies the
  uniqueness hypotheses (`Functional`, `RelAligned`)
- **THEN** that alone SHALL NOT be taken to imply the committed decoder is complete: it
  recurses into sub-descriptions and decides inside the `seq`, so the ambiguity may live
  in a sub-description the commitment resolves only after the fact. A genuine description
  SHALL exist with exactly one result and a failing committed decoder.

#### Scenario: The gate is not vacuous

- **WHEN** the distributing predicate is introduced
- **THEN** a description is recorded that satisfies the weaker whole-description
  hypotheses and violates the predicate, so the predicate is demonstrably extra structure
  rather than a restatement of a property already implied.
