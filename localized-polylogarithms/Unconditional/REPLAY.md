# Replaying the proofs

The directory `Unconditional` belongs next to `Lean` under `localized-polylogarithms`. The archive contains the additions only. An existing checkout at the reference commit is sufficient. The tests in [verification.json](verification.json) used these revisions.

| Build | Pinned source | Lean | mathlib |
|---|---|---|---|
| Project | [LocalizedZagierPolylogarithms](https://github.com/nous67/LocalizedZagierPolylogarithms/tree/94925049187a7c7239cc0af433aed4c841639914/localized-polylogarithms/Lean) | 4.24.0 | [f897ebc](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7) |
| OpenAI | [openai/math](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Transcendence) | 4.34.1 | [d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) |
| Tau | [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti/tree/3950d3e65adecfd7c8ff05aa7e8f406370c30566) | 4.37.0 | [b19a33d](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a) |

The recorded audit covers **40 module checks and 88 endpoint checks across 85 distinct declarations**. All reported dependencies were exactly the three standard Lean axioms. The OpenAI section was replayed after the kernel criterion was added. The other OpenAI modules matched the earlier run. The combined report was checked against regenerated SHA-256 hashes for every module.

## From source

Use Python 3.10 or newer, Git, elan and Lake. Allow room for three toolchains and three mathlib builds. The external dependency directories and caches are deliberately omitted from the archive. The preparation step uses the network. Work from this directory.

```bash
python3 prepare.py
python3 verify.py --report replay.json
```

The first command prepares the pinned upstream repositories in `.deps`, retrieves mathlib caches and builds only the upstream modules needed by the proofs. It also builds the two entry modules from the original project. The main project's dependency manifest and toolchain are left in place. The OpenAI build uses a sparse checkout and a standalone mathlib-only Lake configuration with the upstream mathlib revision. This avoids unrelated dependencies of the larger upstream project. Tau Ceti uses its own Lake configuration.

If the dependencies already exist, these are the equivalent commands. The rank directory must contain the [standalone configuration](OpenAI/lakefile.toml) and an `OAI` symlink to the pinned OpenAI source tree. The Tau directory must be a Lake project containing the pinned `TauCeti` source tree. These are the paths used by the local replay, with machine-specific directory names omitted.

```bash
python3 prepare.py --existing "$TAU_PROJECT" "$RANK_PROJECT" --no-cache
python3 verify.py --tau "$TAU_PROJECT" --openai "$RANK_PROJECT" --jobs 3 --report replay.json
```

The default is one toolchain at a time. The option `--jobs 3` runs the independent builds concurrently. Use `--only Project`, `--only Tau` or `--only OpenAI` for an individual check. OpenAI also reads the Tau Ceti pre-Bloch source. Both external checks read definitions from the adjacent original Lean project. Pass `--project /path/to/localized-polylogarithms/Lean` if that directory is elsewhere.

## What the checks cover

[verify.py](verify.py) creates empty temporary output directories. It checks toolchain versions, external git revisions and the three mathlib pins, re-elaborates every new Lean module with warnings treated as errors, and checks that every requested `#print axioms` line was returned. It rejects any reported axiom outside `propext`, `Classical.choice` and `Quot.sound`. The report records each source module's SHA-256 and each audited declaration's actual dependencies. Dependencies from Lake can use prebuilt objects. The procedure is a fresh check of the additions against the pinned dependencies.

An axiom audit concerns dependence on global constants. It does not eliminate explicit mathematical hypotheses. For example, `ZagierRank.symbol_upper` has a `SymbolComparison` argument, while `ZagierBridge.Results.eisenstein_local` requires only the field hypotheses and a positive radius.

### Source compatibility

* [definitions.py](definitions.py) imports declarations from the original files by name. The recursive packet construction uses two explicit projection steps in the newer simplifier. The definitions of the period, boundary and final statements are read directly from source. The same script adapts Tau Ceti's pre-Bloch file for the older OpenAI environment. It uses the earlier name for the free abelian group, proves the unit-inverse lemma and makes one coercion explicit. That temporary module retains the upstream copyright notice.
* [window.py](window.py) builds two temporary modules from the public project's five-term and archimedean arguments. It uses the identical region inequality from the Tau build, adapts deprecated tactic names and applies the newer transparency setting for two limit proofs. The real-sign extension with a uniform factor of four is separate Lean source.
* [Shared/CycleSpace.lean](Shared/CycleSpace.lean) compiles without changes on both recent toolchains. In the Tau environment, the temporary module `TCPreBloch` imports the upstream file directly. In the OpenAI environment, it is the compatibility version described above.
* The three versions share source-level statements. A proof compiled on one version is never passed to a different kernel as an axiom. The report does not certify a single combined proof of the general conjecture.
