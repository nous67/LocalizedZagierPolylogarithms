# Localized polylogarithm symbols over number fields

George Huo · December 2026 · Lean 4.24.0 and Mathlib 4.24.0

**Extensive use of AI.** OpenAI systems assisted with mathematical development, proof search, writing and debugging the Lean sources, preparing the exposition, and reviewing the statements against the literature. Reviews by AI agents are additional checks within the same workflow. They provide no independent human certification.

## Read the result

The main declaration is [NumberFieldAudit.full_results](SourceFullResults.lean). Start with the last declaration of [statements.txt](statements.txt). Its eleven explicit premises concern abstract data. The cited arithmetic objects have no closed construction in this project. [Hypothesis-Check.md](Hypothesis-Check.md) describes the status of each premise and [ALIGNMENT.md](ALIGNMENT.md) links definitions to sources.

| Topic | Entry point |
| --- | --- |
| Integral cycle diagram, rank and determinant | [SourceZagier.lean](SourceZagier.lean) and [ZagierPublished.lean](ZagierPublished.lean) |
| Restriction and arithmetic grids | [DirectRestriction.lean](DirectRestriction.lean) and [ZagierComparison.lean](ZagierComparison.lean) |
| Simultaneous generation | [GoncharovTensorCorrectionKRS.lean](GoncharovTensorCorrectionKRS.lean) and [GoncharovArithmeticReduction.lean](GoncharovArithmeticReduction.lean) |
| Formal symbols and the full kernel | [SourceAssembly.lean](SourceAssembly.lean) and [SourcePrimitive.lean](SourcePrimitive.lean) |
| Classical span, depth, and the graded statement | [SourceTargets.lean](SourceTargets.lean), [SourceFullClassical.lean](SourceFullClassical.lean) and [SourceFullResults.lean](SourceFullResults.lean) |
| Distinct-edge proof and alternate pairing convention | [SourceSpanning.lean](SourceSpanning.lean) and [SourceConvention.lean](SourceConvention.lean) |
| Independent estimate on paired labels | [PairedNormalized.lean](PairedNormalized.lean) |

## Reproduce

Run the commands inside this folder in a fresh extraction. The records check needs Bash, Python 3.9 or newer and shasum or sha256sum. The full run also needs git, elan with the pinned Lean toolchain and access to the pinned packages or a populated Lake cache. Allow space for a full Mathlib build. All project sources are included. Generated build files and dependency caches are omitted.

```bash
bash reproduce.sh --records
bash reproduce.sh
```

The first command checks stored results without invoking Lean. The second builds the project, compares the printed statements, regenerates and checks ten dependency traces, and replays the local safe declarations against Mathlib. For a shorter local inspection after the build, run `lake env lean -s65536 SourceFullResults.lean`.

## Verification record

The project contains 948 top-level modules. [The kernel log](kernel-check.txt) records 14,015 distinct safe declarations. The replay excludes 30 unsafe or partial entries, checks the safe dependency boundary and explicitly confirms the main theorem. Its standard axiom list is propext, Classical.choice and Quot.sound. The eleven mathematical hypotheses are arguments of the theorem. An axiom scan cannot discharge them.

[The full trace](result-dependencies.tsv) uses one line per label, module and Lean name. The label Full has 7,802 distinct declarations in 703 modules. [The scope checks](scope-check.txt) separate the direct proof from the paired estimate. [Result counts](result-counts.txt) count whole files containing a dependency and include other declarations in those files. [The saved build log](verification.log) includes cached Lake targets. This archive was checked by replay over an imported Mathlib base. See [reproduce.sh](reproduce.sh) for the exact procedures.
