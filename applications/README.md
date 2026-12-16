# Applications of the localization method

[Zagier’s formula](../README.md) · [Original Lean guide](../localized-polylogarithms/LEAN.md) · [Verification script](verify.py)

Each folder contains a paper, a guide matching its claims to Lean declarations and a list of open proof obligations. The guides describe the checked implications. The research drafts retain their original wording and files.

| Result | Start with | Main remaining input |
| --- | --- | --- |
| [Higher Kronecker](higher-kronecker/) | [from_zagier](higher-kronecker/Lean/HigherKronecker.lean) and [Characters.special](higher-kronecker/Lean/KroneckerCharacters.lean) | Arithmetic character ratios, regulator conventions and partial zeta functional equation |
| [Arithmetic localization](arithmetic-localization/) | [criterion](arithmetic-localization/Lean/LocalizationCriterion.lean) and [gridOfMarginals](arithmetic-localization/Lean/MatrixTransfer.lean) | Uniform estimates and grids at large cutoffs |
| [Common prime cutoff](common-prime-cutoff/) | [full_rank](common-prime-cutoff/Lean/CommonColumns.lean) and [generate](common-prime-cutoff/Lean/CommonGeneration.lean) | Prescribed-factor estimates and motivic realization of the tests |
| [Artin regulators](artin-regulators/) | [three_weights and localized_orbits](artin-regulators/Lean/ArtinCycles.lean) | General odd returns, comparison theorems and the arithmetic determinant inputs |

The main project supplies `SourceZagier` to Higher Kronecker and `FiniteANOVATransfer` to arithmetic localization. The cutoff argument imports arithmetic localization’s polynomial and grid results. The Artin application uses its simultaneous-cycle result for the arbitrary-range version. The main project builds independently of this directory.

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
