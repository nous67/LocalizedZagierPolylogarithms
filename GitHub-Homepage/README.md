# Localized polylogarithm symbols over number fields

**George Huo** · Research preprint · 15 December 2026

[Read the paper (PDF)](localized-polylogarithms/Paper/Huo-Localized-Polylogarithms.pdf) · [Review the hypotheses](localized-polylogarithms/REVIEW.md) · [Lean project](localized-polylogarithms/LEAN.md) · [Hodge comparison](localized-polylogarithms/Paper/Hodge-Identification.pdf)

Can the arguments of the classical polylogarithms in Zagier’s determinant all lie arbitrarily close to $1/2$ under every embedding of a number field?

I give an argument for this localization in every weight $n \ge 2$. The same construction lets me vary the components of classical symbols independently in any finite range of weights. I use this to address Goncharov’s formal depth criteria over number fields, in the sense of Conjectures 42 and 44 of [Charlton, Matveiakin, Radchenko and Rudenko](https://arxiv.org/abs/2411.15071v2).

## What Lean checks

Lean verifies the deductions from explicit hypotheses. Section 9 of the paper gives the mathematical arguments connecting those hypotheses to results in the literature. These identifications remain outside the formal verification.

I welcome independent review, especially of the following steps.

- **Restriction.** Does the estimate in Theorem 4.2 cover every function allowed by the label count in Lemma 6.2?
- **Zagier.** Do the integral cycle comparison and the regulator normalization in Section 2 agree with the cited theorems?
- **Goncharov.** Do the dimension bound for the full primitive kernel and the scalar Hodge period apply to the formal quotient used here?

Table 1 on page 54 lists the eleven inputs to the [joint Lean theorem](localized-polylogarithms/Lean/SourceFullResults.lean). Please [open an issue](https://github.com/nous67/LocalizedZagierPolylogarithms/issues/new/choose) with the section or declaration you checked and any corrections.

## Reproduce the checks

From the repository root, run the following commands to check the archived verification records and the finite coefficient calculation.

```bash
cd localized-polylogarithms
bash verify.sh --records
python3 scripts/coefficients.py
```

To build the project, replay the proofs and check the three supplements, run `bash verify.sh --full` from that same subdirectory. See the [setup instructions](localized-polylogarithms/Lean/README.md) for the pinned Lean and Mathlib versions and the [project overview](localized-polylogarithms/README.md) for the proof structure.

## AI disclosure

I used ChatGPT and Codex extensively to develop the arguments, write and check Lean code, and prepare the manuscript. The AI reviews were part of the same development process. I take responsibility for the claims and welcome independent scrutiny.
