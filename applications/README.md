# Applications of the localization method

[Zagier’s formula](../README.md) · [Original Lean guide](../localized-polylogarithms/LEAN.md) · [Verification script](verify.py)

Each folder contains a paper, a guide matching its claims to Lean declarations and a list of open proof obligations. The guides describe the checked implications. The research drafts retain their original wording and files.

| Result | Start with | Main remaining input |
| --- | --- | --- |
| [Higher Kronecker](higher-kronecker/) | [ordinary_binary](higher-kronecker/Lean/KroneckerMellin.lean) | Ideal-class interpretation of the binary series, regulator ratios and arithmetic comparisons |
| [Arithmetic localization](arithmetic-localization/) | [Counting guide](arithmetic-localization/Counting.md), [simultaneous_cutoff](arithmetic-localization/Lean/WindowCutoff.lean) and [exact_of_padded](arithmetic-localization/Lean/LocalizationFaces.lean) | Sieve weights, estimates on the full arcs and continuum restriction for general windows |
| [Common prime cutoff](common-prime-cutoff/) | [Count.common](common-prime-cutoff/Lean/RationalCount.lean) and [rank_eventually](common-prime-cutoff/Lean/CommonCutoffRank.lean) | Uniform estimates for the same laws, continuum restriction and motivic realization |
| [Artin regulators](artin-regulators/) | [Presentation.squares](artin-regulators/Lean/ArtinPresentation.lean) and [window_orbits](artin-regulators/Lean/ArtinWindow.lean) | Arithmetic comparisons, character lattices and determinant inputs |

The [midpoint argument](arithmetic-localization/Midpoint.md) uses the main project’s integral boundary and its simultaneous separation of period rows. It supplies the common sum to Higher Kronecker and the classical Artin formulas. The prime cutoff paper instead uses the [interpolation argument](arithmetic-localization/Lean/LocalizationBoxes.lean) for a growing set of prime coordinates. The main project builds independently of this directory.

Both cutoff papers use [one conditional count](arithmetic-localization/Counting.md). The [prime-power argument](arithmetic-localization/PrimePowers.md) proves a local estimate needed for the construction of the laws. [Assignment and localization](arithmetic-localization/Assignment.md) derives the outside-integral estimate from weighted candidates and gives the remaining inputs for the global count.

## Reproduce the checks

Run from the repository root with Python 3.11 or later. The examples use the standard library only. The full replay requires the pinned Lean project and a system supporting symbolic links.

```bash
python3 applications/verify.py --records
python3 applications/verify.py --examples
(cd localized-polylogarithms && bash verify.sh --full)
python3 applications/verify.py --replay
```

* `--records` checks the file inventory and [SHA-256 digests](SHA256SUMS). It detects missing, changed and additional files.
* `--examples` runs each `checks/check_*.py` in an isolated Python process. These include exact arithmetic and one explicitly numerical Artin example.
* `--lean` compiles the application sources in dependency order into a fresh temporary directory. It uses the original Lake environment and checks the axiom reports named in each module.
* `--replay` includes `--lean`. It runs the original [kernel checker](../localized-polylogarithms/Lean/stages/KernelCheck.lean) unchanged over both sets of modules. The checker rejects local axioms, placeholders and dependencies on excluded compiler entries. The allowed transitive axioms are `propext`, `Classical.choice` and `Quot.sound`. Theorem arguments such as a uniform estimate remain mathematical obligations even when this check passes.
* `--full` combines the three application checks after the main build. The main project’s three standalone supplements are checked separately by its own script.

## Add another result

1. Create `applications/<slug>/` with `README.md`, `paper/` and `Lean/`. Preserve supplied files in `paper/`. Place corrections, new experiments and supporting notes alongside them in the application directory.
2. State the main claim, its relationship to Zagier’s formula, the precise hypotheses and the remaining work. Link paper sections to the relevant Lean declarations.
3. Choose unique module names across this directory and the main project. Put each module directly in `Lean/` and write one import per line. Use a namespace for the result and include at least one `#print axioms` report per module. The checker discovers dependencies automatically.
4. Put optional finite checks in `checks/check_*.py` with explicit assertions. Identify the calculations that use floating point or conjectural constants.
5. Link the guide here and in the [main index](../README.md). Review the file list, run `python3 applications/verify.py --update` to refresh the digests, then run `python3 applications/verify.py --full`. Review the manifest diff before committing.
