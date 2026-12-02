/- Copyright 2026 Department of Code LLC.
   SPDX-License-Identifier: AGPL-3.0-or-later -/

/-
# codec

A verified, byte-exact, bidirectional codec library for Lean 4.

## Start here

The pair to run is `encodeWhole` then `decodeWholeOne` (or `decodeWhole` when a
buffer holds several values), and the law they satisfy is `Rel_of_encodeWhole` — the
paper's membership law, with no hypothesis — plus `decodeWholeOne_encodeWhole_of_huniq`
for the committing view, at the cost named there.

```lean
#eval encodeWhole Codec.byte 65                          -- some #[65]
#eval decodeWholeOne Codec.byte byteConsumesByte #[65]   -- some 65
```

Two things that will bite a first reader, both measured in `README.md`:
`decodeWholeOne`/`decodeWhole` need a `ConsumesByte` witness, which every combinator
donates **except** `optional` and `manyUpTo` (which have `¬` theorems instead); and they
are the *committing* views — `decodeFullArray` takes the head of a candidate list, and
`decodeOne` is committed-choice with a refuted completeness claim.

## Modules

See the repository `README.md` for the full design; these are the components:

  * `Codec.Iso` — partial isomorphisms with the inverse law as a field
  * `Codec.Codec` — the description interface over bytes, plus `Rel`
  * `Codec.Decode` — the nondeterministic (backtracking) decoder
  * `Codec.Encode` — the partial encoder
  * `Codec.Sound` — the bidirectional and roundtrip laws
  * `Codec.Combinators` — derived combinators (`many`, `*>`, `<*`, …)
  * `Codec.Normal` — normal forms: the information-free-variation layer
  * `Codec.Packed` — the wired `Array`/`Bytes` entry points and their laws
-/

import Codec.Iso
import Codec.Codec
import Codec.Decode
import Codec.Encode
import Codec.Sound
import Codec.Combinators
import Codec.Normal
import Codec.Packed
import Codec.ByteSlice
import Codec.DecodeOne
