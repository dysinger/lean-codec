# Copyright 2026 Department of Code LLC.
# SPDX-License-Identifier: AGPL-3.0-or-later

{
  description = "codec — a dependent, provable, byte-exact binary codec library in Lean 4";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    flake-utils.url = "github:numtide/flake-utils";
    treefmt-nix.url = "github:numtide/treefmt-nix";

    # **The Lean 4 toolchain's version is pinned here, as a flake input, and
    # nixpkgs supplies only the *derivation*.** Two measured reasons:
    #
    # 1. `pkgs.lean4` pins us to nixpkgs' *packaging* schedule, not the compiler's.
    #    Measured 2026-12-02: `v4.36.0` was released 2026-11-16, and no nixpkgs branch
    #    (`nixos-unstable`, `nixpkgs-unstable`, `master`) packaged it — while
    #    `nixos-unstable`'s own snapshot had already moved 2026-11-03 → 2026-12-01 and
    #    still shipped `4.35.0`.
    # 2. The lean4 repo's own flake is **not** usable as a dependency: it exposes
    #    `devShells` only (measured: `attrNames outputs` → `[ "devShells" ]`), and it
    #    carries `nixpkgs-old`/`nixpkgs-older` (nixos-19.03, nixos-18.03) inputs so it
    #    can build release tarballs against glibc 2.26/2.27. Those are none of our
    #    business and we would inherit them for nothing.
    #
    # So the input supplies `src` and `flake.nix` below hands it to nixpkgs' own
    # `lean4` derivation via `overrideAttrs` — the same shape `../xeno` uses for
    # `codec2`. **No `rev`, `sha256` or `fetchFromGitHub` appears in this file**: the
    # pin is the ref below, and the immutable rev+hash live in `flake.lock` where
    # `nix flake update lean4` maintains them.
    #
    # To move: change the ref, run `nix flake update lean4`, then the gates.
    lean4.url = "github:leanprover/lean4/v4.36.0";
    # The Lean flake's `nixpkgs` input is only used by its devShells, which we do not
    # consume; following ours keeps a single nixpkgs in the store either way.
    lean4.inputs.nixpkgs.follows = "nixpkgs";
    # **`nixpkgs-old` / `nixpkgs-older` are Lean's, not ours.** They are nixos-19.03 and
    # nixos-18.03, there so *their* release job can build tarballs against glibc
    # 2.26/2.27 for old Linux. We never touch a Lean dist tarball, so both are pointed
    # at our own `nixpkgs`: that keeps them out of the store and out of the lock's
    # fetch graph, while still satisfying the input Lean's flake declares (which we
    # cannot remove from *their* flake, only redirect from ours).
    lean4.inputs.nixpkgs-old.follows = "nixpkgs";
    lean4.inputs.nixpkgs-older.follows = "nixpkgs";
  };

  outputs =
    {
      self,
      nixpkgs,
      flake-utils,
      treefmt-nix,
      lean4,
      ...
    }:
    flake-utils.lib.eachDefaultSystem (
      system:
      let
        pkgs = import nixpkgs { inherit system; };

        # **The Lean 4 toolchain: nixpkgs' derivation, built from the pinned source.**
        # `lean4` (the output argument) is the flake input above — a source tree whose
        # immutable rev and hash `flake.lock` records. Taking `pkgs.lean4`'s
        # derivation keeps the build inputs (gmp, libuv, cctools, the `cadical` pin)
        # correct for this nixpkgs, so only the version and the source move.
        #
        # `version` is a *label* here, not the pin: the pin is `lean4`'s ref in
        # `inputs` above and its locked rev below. It is kept in step with that ref
        # because the string is what appears in the derivation name and in
        # `lean --version`'s banner — a stale label would be a sentence that disagrees
        # with the compiler, which is the defect class this repo records most often.
        #
        # **`v4.36.0` also needs cadical handed to CMake explicitly.** Its
        # `CMakeLists.txt` takes `CADICAL`, `CADICAL_LIB` and `CADICAL_INCLUDE_DIR`,
        # and when they are absent it falls through to `FetchContent`, which
        # `git clone`s `arminbiere/cadical` **at build time** — measured, in the
        # sandbox: `fatal: unable to access 'https://github.com/arminbiere/cadical/'`.
        # nixpkgs' 4.35.0 derivation passes the binary on `PATH` only, which was enough
        # for the older `find_program` path. So the three flags are supplied from
        # nixpkgs' own `cadical` (`lib` output for the static archive, `dev` for the
        # header) rather than re-fetched.

        # The cadical pin nixpkgs' own `lean4` derivation uses, named once here so the
        # three CMake flags below and the derivation's own build input cannot drift
        # apart. **2.1.3, not nixpkgs' default 3.0.1** — see `cmakeFlags` below.
        cadical' = pkgs.cadical.override { version = "2.1.3"; };

        lean4' = pkgs.lean4.overrideAttrs (o: {
          version = "4.36.0";
          src = lean4;
          # **cadical must be the 2.1.x line, not nixpkgs' default 3.0.1.** These
          # flags must point at the *same* `cadical'` the 4.35 derivation pins
          # (`cadical.override { version = "2.1.3"; }`), not bare `pkgs.cadical`.
          # Measured, and it is the failure the first attempt hit:
          #   src/runtime/cadical.cpp:172: no member named 'reserve' in 'CaDiCaL::Solver'
          # Lean's own comment beside that call says why:
          #   "`reserve` was renamed to `resize` (with unchanged semantics) in CaDiCaL 2.2."
          # so Lean 4.36.0 requires cadical <= 2.1.x, and 3.0.1 cannot link against it.
          cmakeFlags = (o.cmakeFlags or [ ]) ++ [
            (pkgs.lib.cmakeFeature "CADICAL" "${cadical'}/bin/cadical")
            (pkgs.lib.cmakeFeature "CADICAL_LIB" "${cadical'.lib}/lib/libcadical.a")
            (pkgs.lib.cmakeFeature "CADICAL_INCLUDE_DIR" "${cadical'.dev}/include")
          ];
        });

        # Lean package: the `default.nix` native derivation + proof check.
        _pkg = import ./default.nix {
          lean4 = lean4';
          inherit (pkgs) lib;
          inherit (pkgs) stdenv;
        };

        treefmtModule = treefmt-nix.lib.evalModule pkgs ./treefmt.nix;

        # OpenSpec validation as a flake check: run `openspec validate --all`
        # over the repository's `openspec/` root.
        openspec-check =
          pkgs.runCommand "openspec-validate"
            {
              nativeBuildInputs = [
                pkgs.openspec
                pkgs.git
              ];
            }
            ''
              runHook preBuild
              cd ${self}
              openspec validate --all --no-interactive
              touch "$out"
              runHook postBuild
            '';
        # The benchmark lane, **built and run**, with its value-check lines required.
        #
        # `codec-audit-round-nine` §1.9. Until this existed, `Bench.lean` was outside
        # every gate: `flake.nix` had `checks.{lean,openspec,formatting}` and nothing
        # for the bench, so the `example`s and the runtime value checks in it **could
        # not fail CI** — a green `nix flake check` said nothing about the bench. Two
        # halves are needed, and only one of them is a build:
        #
        # * the `example`s are value-checked at COMPILE time (they are `rfl`), so
        #   `lake build bench` already covers them — and since §1.8 the exe root
        #   carries `-DwarningAsError`, so a `sorry` there is an error too;
        # * the *runtime* checks (the seam boundary/aliasing checks, the C-reference
        #   cross-check, the `benchBurst` non-invariance assertions) run only when the
        #   binary runs. Those are the ones this check makes reachable.
        #
        # The check **fails if the binary exits non-zero** (a `throw` in any value
        # check or any invariance assertion) and if any of the print lines whose
        # absence would mean a check silently stopped running is missing. It is a
        # `checks` entry and not merely `packages.bench` because a value check that
        # cannot fail the gate is not a check — the distinction `../lean-basen` draws
        # in the other direction (its bench is a package *because* its checks are
        # build-time `example`s and it has no runtime checks).
        #
        # It is slow (it runs the whole bench lane, ~15 s here and much longer in the
        # sandbox), which is why the dev loop is still `lake build bench` + running
        # the binary by hand.
        # **The build inputs are `lean4` and a C compiler, and the first version of this
        # check declared neither** (`codec-audit-round-nine` review P1-NB4). It ran
        # `lake build bench` with `nativeBuildInputs = [ pkgs.git ]`, so the sandbox
        # failed with `lake: command not found` (exit 127) — the check was **red from the
        # day it was written** and was never built, only `nix eval`'d for its drvPath.
        # That is the round's own defect class in its purest form: a check nobody ran,
        # described in three comments and two documents as one that cannot be skipped.
        # ```
        # $ nix build .#checks.aarch64-darwin.bench
        # codec-bench-check> line 3: lake: command not found
        # error: builder failed with exit code 127
        # ```
        # `lean4` supplies `lake`/`lean`; `stdenv.cc` is what Lean's C backend needs to
        # compile the exe and what links `byteSliceO`/`cRefO`.
        bench-check =
          pkgs.runCommand "codec-bench-check"
            {
              nativeBuildInputs = [
                _pkg.lean4
                pkgs.stdenv.cc
                pkgs.git
              ];
            }
            ''
              # **`set -euo pipefail` is load-bearing, and its absence was the third
              # defect found in this check** (`codec-audit-round-nine` review P1-NB4 and its
              # follow-ups). Two of the three defects in this derivation were invisible
              # for the same reason — nobody built it — and this one would have stayed
              # invisible after fixing the other two: `runCommand`'s builder does not run
              # its body under `set -e`, so a failing `grep -q`, which is the *entire
              # point* of the check, printed nothing and the build still exited 0.
              #
              # Mutation-tested after the fix: replacing the `^done$` assertion with a
              # grep for a line that never appears makes the build fail
              # (`exit=1, builder failed with exit code 1`); before it, the same mutation
              # exited 0 on a freshly built, freshly timed run. Every assertion below is
              # now a failure rather than a log line.
              set -euo pipefail
              runHook preBuild
              # **Build in a writable copy.** `${self}` is a read-only store path, so
              # `lake build` cannot create `.lake/` there — the second defect the review
              # found in this check (`permission denied ... /nix/store/…-source/.lake`).
              # Copying is also what makes the check hermetic: it compiles the tree the
              # flake pins rather than whatever is in the working directory.
              cp -r ${self} work
              chmod -R u+w work
              cd work
              # A `.lake` carried over from the copy is read-only and stale; start clean
              # rather than inherit a build directory this sandbox did not produce.
              rm -rf .lake
              lake build bench
              ./.lake/build/bin/bench > bench.out 2>&1 || {
                echo "bench exited non-zero — a value check or an invariance assertion failed:"
                cat bench.out
                exit 1
              }
              cat bench.out
              # Every line here is a check whose *silence* would be indistinguishable
              # from a check that was deleted, and that is the defect class this round
              # is about. Pinning them makes the deletion a build failure.
              grep -q 'seam boundaries OK' bench.out
              grep -q 'seam aliasing OK' bench.out
              grep -q 'count step \[n=1\]: round trip OK' bench.out
              grep -q 'count step \[n=3\]: round trip OK' bench.out
              grep -q 'decodeFullFast root \[4096\]: value + bridge OK' bench.out
              grep -q 'decodeFullArray root \[4096\]: value + bridge OK' bench.out
              grep -q 'decodeWhole \[4096\]: value + decodeWhole_eq OK' bench.out
              grep -q 'decodeWholeBytes \[4096\]: agrees with decodeWhole' bench.out
              grep -q 'C reference value check: 6 of 6 inputs agree' bench.out
              grep -q '^done$' bench.out
              # A `benchBurst` row that printed nothing is a row that did not run.
              test "$(grep -c 'steps/burst' bench.out)" -ge 16
              touch "$out"
              runHook postBuild
            '';
        # **The mirror check** (`codec-audit-round-nine` review P3-M4).
        #
        # `gen-axioms.lean` cannot import `Axioms.lean` (bootstrap cycle), so its copies
        # of the classifier's name lists can drift — and `AGENTS.md` records that drift
        # un-pinning `Codec.Suffix.hle` for a whole round. `lake build` **cannot** catch
        # an *undercounting* drift: the generator writes its smaller set into the
        # generated `gatedNames` region, so `partition`/`gateCoverage` then read that list
        # and agree with it by construction. `headerNumbers`' `expectedGated` is only a
        # speed bump, because the same regenerating session bumps it.
        #
        # The check that works is this one: **run the generator and diff.** A drifted
        # mirror produces a different `Axioms.lean`, and a diff needs no parsing of Lean
        # literals — which is the fragility that made a first attempt at this check report
        # vacuous agreement (two lists that both failed to parse compared equal).
        mirror-check =
          pkgs.runCommand "codec-mirror-check"
            {
              nativeBuildInputs = [
                _pkg.lean4
                pkgs.stdenv.cc
                pkgs.git
              ];
            }
            ''
              set -euo pipefail
              runHook preBuild
              cp -r ${self} work
              chmod -R u+w work
              cd work
              rm -rf .lake
              lake build Codec > /dev/null
              cp Axioms.lean Axioms.before
              lake env lean scripts/gen-axioms.lean
              if ! diff -q Axioms.before Axioms.lean > /dev/null; then
                echo "gen-axioms.lean's mirrors disagree with the committed Axioms.lean:"
                diff -u Axioms.before Axioms.lean | head -80
                echo ""
                echo "A mirror has drifted. Fix the mirror in scripts/gen-axioms.lean, NOT the"
                echo "committed file: an undercounting mirror rewrites Axioms.lean with its"
                echo "smaller set and the gate then agrees with it by construction. That is the"
                echo "Codec.Suffix.hle regression."
                exit 1
              fi
              echo "mirror check: the generator is idempotent against the committed Axioms.lean"
              touch "$out"
              runHook postBuild
            '';
        reviews-check =
          pkgs.runCommand "codec-review-ids"
            {
              nativeBuildInputs = [ pkgs.python3 ];
            }
            ''
              set -euo pipefail
              runHook preBuild
              cd ${self}
              python3 - <<'PY'
              import re, sys, glob
              files = ["README.md", "Axioms.lean", "flake.nix", "Bench.lean",
                       "scripts/gen-axioms.lean"] + sorted(glob.glob("Codec/*.lean"))
              texts = {f: open(f).read() for f in files}
              cited = set()
              for f in files:
                  cited |= set(re.findall(r"review (P[0-9]-[A-Z]+[0-9]+[a-z]?)", texts[f]))
              # The archived path: round nine landed 2026-11-13. This line is the
              # SECOND thing that broke when the change moved (the first was this
              # check itself going red), and it is worth stating: `checks.reviews`
              # resolves every `review P<pass>-<axis><n>` citation from the source to
              # one file, so moving that file silently breaks the reconciliation in
              # the direction it exists to catch. A future archive that moves a
              # cited review file must update this path in the same commit.
              doc = "openspec/changes/archive/2026-11-13-codec-audit-round-nine/reviews/round-ten.md"
              tabled = set(re.findall(r"^\| `(P[0-9]-[A-Z]+[0-9]+[a-z]?)`", open(doc).read(), re.M))
              bad = []
              for c in sorted(cited - tabled):
                  bad.append(f"{c}: cited in the source but has no row in {doc}")
              for t in sorted(tabled - cited):
                  bad.append(f"{t}: listed in {doc} but cited nowhere in the source")
              # **Round seven's ids, cited from source and docstrings**
              # (`docs-truth-closure` §5.3, `GC-S7`). The check above scans source
              # `review P<n>-...` citations against ONE archived ledger. Round seven
              # was never an archived change — its commits landed straight onto
              # `master` — so its `GC-nn`/`SHOULD-n`/`N-nn`/`NITPICK-n` ids were cited
              # from `Axioms.lean`, `Codec/Combinators.lean`, `README.md` and `AGENTS.md`
              # and resolved NOWHERE. `openspec/reviews/round-seven-ids.md` is the
              # record; this arm requires every cited id to have a row there, and every
              # row to be cited. A fabricated id fails the build by name.
              # `AGENTS.md` is a source of citations too, so it is scanned here.
              r7files = files + ["AGENTS.md"]
              r7texts = {f: open(f).read() for f in r7files}
              r7doc = "openspec/reviews/round-seven-ids.md"
              r7src = open(r7doc).read()
              r7cited = set()
              for f in r7files:
                  # The id may sit on the next line or after a comma within a short
                  # window; `R7-nn` is round six's and is excluded here.
                  for m in re.finditer(r"`codec-audit-round-seven`([\s\S]{0,120})", r7texts[f]):
                      for mm in re.finditer(r"\b((?:GC|SHOULD|NITPICK|N|H)-[0-9]+)\b", m.group(1)):
                          r7cited.add(mm.group(1))
              # A row marked `†` is cited only from `lean-basen`, which this build
              # cannot read; `‡` is a record with no live citation. Both are exempt
              # from the "tabled but not cited" direction, not from the other.
              r7rows = {}
              for line in r7src.splitlines():
                  m = re.match(r"^\| `((?:GC|SHOULD|NITPICK|N|H|R7)-[0-9]+)`(\s*(.)?)", line)
                  if m:
                      r7rows[m.group(1)] = m.group(3)
              for c in sorted(r7cited - set(r7rows)):
                  bad.append(f"{c}: cited as a `codec-audit-round-seven` id in the source but has no row in {r7doc}")
              exempt = {k for k, mk in r7rows.items() if mk in ("†", "‡")}
              for t in sorted(set(r7rows) - r7cited - exempt):
                  bad.append(f"{t}: listed in {r7doc} without a `†`/`‡` marker but cited nowhere in the source")
              if bad:
                  print("reviewer ids do not reconcile:")
                  for b in bad: print("  " + b)
                  sys.exit(1)
              print(f"reviewer ids reconcile: {len(cited)} cited, {len(tabled)} tabled, zero orphans")
              print(f"round-seven ids reconcile: {len(r7cited)} cited, {len(r7rows)} tabled ({len(exempt)} exempt), zero orphans")
              PY
              touch "$out"
              runHook postBuild
            '';
        # **The gate-lines check** (`codec-drift-closure` §2.2, design D2 mechanism (b)).
        #
        # The README quotes the `axiom gate:` lines `lake build` prints. That quotation
        # is a *figure* — a quotation of an assertable output — so per the spec it must
        # be generated by the run it quotes. This check regenerates it and diffs, the
        # same mechanism `checks.mirror` uses, chosen over a marked region because it
        # needs no new convention inside a markdown file (D2's stated preference).
        #
        # **Measured at `codec-drift-closure`'s start: 3 of the 14 committed lines were
        # stale at HEAD** (`constant kinds`, `stated footprints`, `recursion-principle
        # promotion`) while the prose above them said "pasted verbatim from a green
        # build". That is the defect this check closes, and it is not hypothetical.
        #
        # The check builds in a writable copy for the reasons `bench-check` documents:
        # `${self}` is a read-only store path, so `lake build` cannot create `.lake/`
        # there.
        gate-lines-check =
          pkgs.runCommand "codec-gate-lines-check"
            {
              nativeBuildInputs = [
                _pkg.lean4
                pkgs.stdenv.cc
                pkgs.git
                pkgs.python3
              ];
            }
            ''
              set -euo pipefail
              runHook preBuild
              cp -r ${self} work
              chmod -R u+w work
              cd work
              rm -rf .lake
              lake build Codec > /dev/null
              # The generator asserts its own denominator (14 gate lines) and fails if
              # the gate did not run, so a zero-line block cannot match vacuously.
              bash scripts/gen-readme-gate.sh --write
              if ! diff -q ${self}/README.md README.md > /dev/null; then
                echo "README's quoted gate block disagrees with a fresh build:"
                diff -u ${self}/README.md README.md | head -60
                echo ""
                echo "Regenerate it: nix develop --command scripts/gen-readme-gate.sh --write"
                echo "The BUILD is canonical. Do not edit the block by hand -- a hand-written"
                echo "quotation of an asserted output is what went 3-of-14 stale."
                exit 1
              fi
              echo "gate-lines check: README's quoted gate block matches a fresh build"
              touch "$out"
              runHook postBuild
            '';
        # **The documentation-count check** (`codec-drift-closure` §2.3,
        # `docs-conformance`: "A count in documentation is derivable by a command").
        #
        # `README.md` states two counts a porter is told to reproduce: [S1]'s "19
        # `Iso`-valued definitions" (`13 + 4 + 2`) and [S3]'s "7 constructors + 8
        # bounded values = 15", with four further counterexample witnesses. Both were
        # hand-derived paragraphs with no command behind them — the shape the spec
        # calls "a completeness claim that fails silently: it is not wrong-looking, it
        # is merely short".
        #
        # `scripts/count-values.lean` walks the environment, prints both lists, and
        # **asserts** the totals against `expectedIsoValues` / `expectedCodecValues`.
        # The predicate is in that file, including its removals (the compiler
        # auxiliaries `_f`, `_sunfold`, `_unsafe_rec`, `_flat_ctor`, counted so the
        # removal is visible).
        values-check =
          pkgs.runCommand "codec-values-check"
            {
              nativeBuildInputs = [
                _pkg.lean4
                pkgs.stdenv.cc
                pkgs.git
              ];
            }
            ''
              set -euo pipefail
              runHook preBuild
              cp -r ${self} work
              chmod -R u+w work
              cd work
              rm -rf .lake
              lake build Codec > /dev/null
              # `lean` exits non-zero on the `throwError` in the script, so the
              # assertion is a build failure, not a log line.
              lake env lean scripts/count-values.lean
              touch "$out"
              runHook postBuild
            '';
        # **The weakness-section census check.** The README's `[W1]`–`[W7]` entries used to
        # sit under one heading, "Weaknesses (a lost guarantee, and the reason it was
        # accepted)". That heading asserts a property of every entry, and it is **false of
        # three** of them: `[W3]` is a machine-checked refutation of the paper's
        # conjecture, `[W1]` is a definition-order cycle in the host language, and `[W7]`
        # is a decision with a recorded withdrawal. You cannot "lose" `¬ (1 = 2)`.
        #
        # So the section is split into three groups (`Findings`, `Trust boundaries`,
        # `Open work and scope`), and this check enforces the property that makes the
        # split honest rather than decorative:
        #
        # 1. every `[Wn]`, `n` in `1..7`, is **defined** exactly once (an id prefix in
        #    `<strong>` position, not a mere citation) — so re-grouping cannot drop one;
        # 2. the group membership read **from the headings** equals the census the prose
        #    states (3 / 2 / 2). The count is derived from where the entries are, not
        #    from a constant beside them: a constant that agrees with itself is the
        #    defect class this repo has recorded nineteen times.
        #
        # The denominator is the seven ids; the removals are none (a missing id is a
        # failure, not a skip), and both are printed so a green run says what it read.
        weaknesses-check =
          pkgs.runCommand "codec-weakness-census"
            {
              nativeBuildInputs = [ pkgs.python3 ];
            }
            ''
              set -euo pipefail
              runHook preBuild
              cd ${self}
              python3 - <<'PY'
              import re, sys
              src = open("README.md").read()
              section = src.split("### Findings, trust boundaries, and judgement calls", 1)
              if len(section) != 2:
                  sys.exit("README.md: the 'Findings, trust boundaries, and judgement calls' "
                           "section heading is missing")
              body = section[1].split("\n---\n", 1)[0]

              # Split the body at its `#### ` group headings; the ids defined under each
              # heading are the group's membership. `**[Wn] ` is a definition; a bare
              # `[Wn]` in prose is a citation and is deliberately not counted.
              groups, current = {}, None
              for line in body.splitlines():
                  h = re.match(r"^#### (.+)$", line)
                  if h:
                      current = h.group(1).strip()
                      groups[current] = []
                      continue
                  d = re.match(r"^\*\*\[(W[0-9]+)\]", line)
                  if d and current is not None:
                      groups[current].append(d.group(1))

              defined = [i for ids in groups.values() for i in ids]
              expected = [f"W{i}" for i in range(1, 8)]
              problems = []
              if sorted(defined) != expected:
                  problems.append(
                      f"ids defined by group headings are {defined}, "
                      f"expected exactly {expected}")
              dupes = {i for i in defined if defined.count(i) > 1}
              if dupes:
                  problems.append(f"defined more than once: {sorted(dupes)}")

              # The census the prose states: 3 findings, 2 trust boundaries, 1 judgement
              # call, 1 scoping. **No group is "weakness"** — the section's whole point is
              # that none of the seven claims a lost guarantee.
              want = {"Findings": 3, "Trust boundaries": 2,
                      "A judgement call": 1, "Scoping": 1}
              got = {g: len(ids) for g, ids in groups.items()}
              if got != want:
                  problems.append(f"group sizes are {got}, the census says {want}")
              if "**3 findings**, **2 trust boundaries**, **1 judgement call**" not in body:
                  problems.append("the prose census (3 findings, 2 trust boundaries, "
                                  "1 judgement call, 1 scoping) is not stated beside the table")
              # The negation, extended: neither the old heading nor the old claim that
              # speed was "the only entry ... literally true" may return, and no group
              # heading may be named a weakness.
              if re.search(r"^### Weaknesses ", src, re.M):
                  problems.append("the '### Weaknesses' heading is back; it asserts a "
                                  "lost guarantee, which is false of [W1], [W3] and [W7]")
              if "literally true" in body:
                  problems.append("a sentence calling an entry a literal shortfall is back; "
                                  "[W6] is a judgement call with a priced decomposition")
              if any("weakness" in g.lower() for g in groups):
                  problems.append(f"a group heading is named a weakness: {sorted(groups)}")

              if problems:
                  print("weakness-section census does not reconcile:")
                  for p in problems:
                      print("  " + p)
                  sys.exit(1)
              print("weakness census: 7 ids defined once "
                    f"({', '.join(f'{g}={len(i)}' for g, i in groups.items())}), "
                    "3 findings + 2 trust boundaries + 1 judgement call + "
                    "1 scoping = 7, no entry a lost guarantee")
              PY
              touch "$out"
              runHook postBuild
            '';
      in
      {
        # The default target builds the native library (`lake build` → `.olean`).
        packages.default = _pkg.native;
        packages.native = _pkg.native;
        # The benchmark executable (a plain `lean_exe` that also links the
        # Layer-2 C seam object — not a C-extraction step).
        packages.bench = _pkg.bench;

        # Lean proof validation: the same `lake build`, no `sorry` (the gate).
        checks.lean = _pkg.check;
        # OpenSpec planning validation.
        checks.openspec = openspec-check;
        # The benchmark lane, built **and run**, with its value-check lines pinned
        # (§1.9) — see the `bench-check` definition for why it is a check and not a
        # package.
        checks.bench = bench-check;
        checks.mirror = mirror-check;
        checks.reviews = reviews-check;
        # The README's quoted gate block, regenerated and diffed (§2.2).
        checks.gate-lines = gate-lines-check;
        # The README's two stated value counts ([S1]'s 19, [S3]'s 12), re-derived by
        # an environment walk (§2.3). A count in documentation with no command behind
        # it is the defect class this change closes.
        checks.values = values-check;
        # The weakness section's census: 7 ids defined once, grouped 3/2/2, and the
        # `### Weaknesses` heading (false of `[W1]`, `[W3]`, `[W7]`) stays gone.
        checks.weaknesses = weaknesses-check;

        # Formatting check (treefmt).
        checks.formatting = treefmtModule.config.build.check self;

        formatter = treefmtModule.config.build.wrapper;

        devShells.default = pkgs.mkShellNoCC {
          name = "codec";
          packages = [
            _pkg.lean4 # lean, lake, leanc, and the Lean 4 LSP (lean --server)
            pkgs.stdenv.cc # the Nix clang wrapper (provides cc/clang/c++ with libc++)
            pkgs.elan # toolchain manager (matches ../workflow)
            pkgs.openspec # spec-driven development CLI
            pkgs.git
          ];
          shellHook = ''
            echo "codec dev shell — lean $(lean --version | head -1 | awk '{print $2}')"
            echo "openspec $(openspec --version)"
            # Activate the repo's pre-commit hook (runs `nix fmt` and fails if
            # staged files would be reformatted). Stored under .githooks/.
            git config core.hooksPath "$PWD/.githooks"
          '';
        };
      }
    );
}
