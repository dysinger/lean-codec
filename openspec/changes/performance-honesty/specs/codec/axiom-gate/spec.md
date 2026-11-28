# Spec Delta — codec/axiom-gate

## MODIFIED Requirements

### Requirement: A stated measurement is a measurement, or it is a classification

Every allowlist entry SHALL carry either a measurement supporting its reason or an
explicit statement that it was classified without one. A reason written as an assertion
("this restates its own definition") SHALL NOT be presented in the register of a
measured fact unless a check or a `#print` of the body supports it.

Where a group of entries shares one prose reason that is a claim about content, the
documentation SHALL say whether that claim was verified for the group, sampled, or
assumed, so a reader can tell a measured exemption from a name-based one.

A **derived interval** SHALL be a measurement in the same sense. Where documentation
states a range whose endpoints are obtained from committed figures — an interval of
per-step costs, a quotient's span, a spread — each endpoint SHALL be recomputable from
those figures, and an interval that excludes a value it was derived from SHALL NOT stand.
Padding a single measurement until it covers a second one produces an interval whose
stated width is not evidence, and it SHALL be corrected to the values themselves rather
than widened.

**A ratio SHALL compare quantities of one kind, and SHALL say which kinds.** Where
documentation states that one implementation is a factor slower than another, the two
operands SHALL be the same unit over the same input, and any per-input normalisation
(`ns/step` against `ns/byte`, one decode against eight passes) SHALL be stated in the
sentence, not left to the table. A ratio whose operands are `ns/step` of one lane and
`ns/byte` of another is arithmetically correct and is not the quantity that a reader will
infer from "N× slower", so stating it as such is a defect even when no cell is wrong.

**A comparison against an external implementation SHALL price that implementation's own
overhead in the same window as its work.** Where the reference allocates inside the timed
region and the measured implementation defers the equivalent allocation outside it, the
difference measures the deferral, not the decoding, and the two SHALL be rearranged to be
like for like — or the comparison SHALL be withdrawn and recorded as withdrawn.

**A comparison SHALL NOT be drawn from a difference smaller than the measurement floor.**
Where a lane has a measurable per-call floor (harness cost, timer granularity), that floor
SHALL be measured and printed beside the rows it affects, and a conclusion drawn from a
gap below it is not a measurement of the two implementations.

#### Scenario: Content claims are marked as unverified or backed

- **WHEN** an allowlist group's reason asserts something about the entry's content
  rather than its shape
- **THEN** the reason records whether that was verified, and by what, or states plainly
  that the entry is classified by name and checked only for existence.

#### Scenario: A range excludes the value it was derived from

- **WHEN** documentation states an interval whose endpoints come from two committed
  measurements, and one endpoint excludes its own derivation's value
- **THEN** the interval is a defect: it is corrected to the values, and it is not
  "qualified" by prose, because a padded range is indistinguishable from a measured one
  to every reader who does not re-derive it.

#### Scenario: A range is reproduced by a command

- **WHEN** a document states a derived interval
- **THEN** a command in the repository reproduces both endpoints from the committed
  figures, so the interval is checkable by the reader it warns.

#### Scenario: A ratio's operands are one kind

- **WHEN** documentation states that a decoder is `N×` slower than a loop
- **THEN** both operands are the same unit over the same input, or the normalisation is in
  the sentence. A headline of `10.22–11.31×` divided one whole decode of an `n/8`-byte
  window by a loop over all `n` bytes; per byte of buffer the two are `1.3–1.4×` apart, and
  a reader taking the headline as per-byte work was reading a quantity the tables never
  computed.

#### Scenario: A reference's allocation is inside or outside the window for both sides

- **WHEN** a measurement compares this library against a hand-written reference in another
  language
- **THEN** each side's output materialisation is timed on the same side of the window. The
  varint lane compared a Lean decode against a C decode **plus** three `lean_object`
  allocations made inside the timed region, and drew "Lean is faster" from a 39 ns
  difference inside a ~190 ns floor.

#### Scenario: A conclusion below the floor is not a conclusion

- **WHEN** a lane has a measurable per-call floor
- **THEN** the floor is printed beside the rows, and a difference smaller than it is
  reported as unseparated rather than as a result.

### Requirement: A figure is committed only with the run that produced it

A numeric cell in a performance table SHALL be either printed by a named lane in a
committed run or marked as absent. A cell that no lane emits SHALL be removed rather
than carried, because a number a reader cannot reproduce is indistinguishable from a
number that was never measured.

Where a cell's value cannot be derived from any other committed cell in the same table,
that is evidence it came from a different session or was transcribed; the cell SHALL be
dropped rather than qualified.

**A committed figure SHALL carry a vintage the build can check.** Where a document stamps
a table with a date or a revision, a check SHALL fail when that vintage is older than the
last change to the code the table measures. A table whose program has changed since its
numbers were taken is indistinguishable, to a reader, from a current one — the same shape
as an unimported module being indistinguishable from a module with no laws.

**A commented description of what a lane measures SHALL be the lane's description.** Where
a bench row's comment states the buffer, the unit and the quantity printed, each SHALL
match the code beside it; a comment describing a buffer that was replaced, or a print that
does not exist, is a transcription and is removed.

The same discipline SHALL apply to a count that a **build-time check** reports. Every
diagnostic arm SHALL report two quantities: the **denominator** — the universe of
declarations its claim is about — and the **removals** it made from that universe,
decomposed by the reason for each removal. A bare total SHALL NOT be accepted as a
report: an arm that prints how many items it examined, without printing how many items
the claim is about, cannot be distinguished from an arm that examined nothing, and a
single removal count covering several unrelated causes cannot show that any one of those
causes is rare or absent.

Both quantities SHALL be asserted, so that a narrowing of the walk or a widening of a
filter is a build failure rather than a smaller number in a log. Where the gate's
documentation enumerates an arm's reported numbers it SHALL say which are asserted and
which are printed-only, because a number that cannot fail the build is weaker evidence
than one that can. Where an arm cannot state a denominator it SHALL record that fact and
its reason in place, so that "no denominator" is a decision on the record rather than an
omission.

This SHALL apply to an arm whose input is a **call-site list in prose** as much as to one
whose input is an environment walk: a completeness claim about how many call sites,
declarations or claim sites exist SHALL be obtained by enumeration, and an enumeration
SHALL NOT be written from memory.

A **quotation of an assertable output** SHALL be treated as a figure. Where documentation
reproduces the lines a check prints, the reproduction SHALL be generated by the run it
quotes, because a hand-transcribed output is an unasserted number that rots while the
check it quotes stays green.

#### Scenario: An underivable cell is dropped

- **WHEN** a per-step cell in a table cannot be reproduced from any committed row of
  that table, and the table's caption says all its cells come from one session
- **THEN** the cell is removed and the caption says which cells are absent and why.

#### Scenario: The count a check reports has a denominator

- **WHEN** a build-time check reports how many items it examined
- **THEN** it also reports how many items were candidates, or otherwise distinguishes
  "checked and correct" from "not checked at all", so a narrowed scope is visible.

#### Scenario: Removals are decomposed by cause

- **WHEN** an arm removes items from its input for more than one reason
- **THEN** each reason's count is reported separately, so a removal that should be
  rare or absent can be seen to be so.

#### Scenario: A printed-but-unasserted number is described as such

- **WHEN** the gate's documentation enumerates an arm's reported numbers
- **THEN** it says which are asserted and which are printed-only.

#### Scenario: A prose enumeration is obtained by enumeration

- **WHEN** a task, comment or docstring claims how many call sites, declarations or
  claim sites exist
- **THEN** the count came from a command whose output is quoted, not from recall.

#### Scenario: A quoted gate output drifts from the gate

- **WHEN** a document reproduces the lines a check prints, and a later change moves an
  asserted count without regenerating the reproduction
- **THEN** the build fails, because the reproduction is a figure and is subject to the
  same rule as a table cell.

#### Scenario: A stamped table's program has moved

- **WHEN** a table carries a vintage and the modules it measures have changed since
- **THEN** the build fails naming the vintage and the commit, so the next reader is told
  to re-run rather than left to inherit a number from a program that no longer exists.
  `Bench.lean` was 19 days behind the tree while the table quoted it as current.

#### Scenario: A row's comment describes a different buffer

- **WHEN** a bench row's comment states the buffer or the unit it prints
- **THEN** the comment matches the code. One varint row timed a five-byte numeral under a
  comment describing a nine-byte one and claiming a per-step print that the lane does not
  emit; three documents then transcribed the quantity the comment described.

#### Scenario: A unit claim is the lane's own output

- **WHEN** a document quotes a per-op or per-step figure
- **THEN** the figure is one the lane prints. A host document quoted a per-step triple
  (`137/117/91`) that no lane computes and no committed table contains.
