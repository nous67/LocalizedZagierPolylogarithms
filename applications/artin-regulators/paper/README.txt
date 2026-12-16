Artin L-values from one Galois orbit
AI-assisted research draft for independent review
16 December 2026

Artin-Regulators.pdf is the typeset paper. Artin-Regulators.tex is a
single self-contained LaTeX file with an embedded bibliography. Run
"sh build.sh" with pdfLaTeX and a standard LaTeX installation to rebuild.

Results and dependencies
------------------------
Theorem 1.1 (page 1) gives one common rational sum for every irreducible
character of an S_d-extension of Q across the classical weights 2, 3
and 4. The exact normalization for positive-rank blocks is existential.
The main steps are the multiplicity-space identity in Section 2, known
low-weight comparison results in Lemma 3.1, and the simultaneous lift
in Proposition 4.7. The simultaneous sum has unrestricted support.

Corollary 3.2 (page 6) is explicitly conditional on the surjectivity
claim in the separate Arithmetic localization manuscript. That claim
is stated completely in equation (5). No other result here needs it.

Proposition 4.3 and Theorem 4.4 (pages 7 and 9) give the integral
obstruction for the five-term presentation and its sharp exponent.
The square-generation argument in Lemmas 4.5 and 4.6 is independent
of this integral argument except for elementary five-term identities.

Theorems 5.1 and 6.1 (pages 14 and 17) give quantitative localization
for formal multiple polylogarithms over every number field. Check the
coordinate identity in Lemma 5.2, the denominator calculation in
Lemma 5.3, and the two smallest labels argument in Theorem 6.1.
Theorems 5.1 and 6.1 use the formal Lie coalgebra of Charlton et al.
The Artin and Dedekind applications in Theorem 6.2 and Corollary 6.3
use the Kupers, Rudenko and Sierra preprint arXiv:2608.26392.
The localized quantities are the suffix products of the arguments.
These applications use separate sums in each weight and allow depth
greater than one.

The general strengthened classical conjecture for arbitrary individual
Artin characters is not established. Priority has not been determined.
The mathematics should receive independent expert review.

Reproducing the checks
----------------------
Use Python 3.11 or newer with no extra packages. Run from this directory
with assertions enabled. A transcript is in expt/results.txt.

python3 expt/certify.py
    Exact unit, wedge and rational interval computations in Section 7.
    This certifies nonvanishing of the determinant.

python3 expt/recurrence.py
    Exact check of the eleven projective steps of Lemma 4.6 in the
    example with a^5 = a+1.

python3 expt/coordinates.py
    Finite checks of rational coordinate changes, order distributions
    and adjacent crossings in Sections 5 and 6.

python3 expt/s5.py 21000
    Independent numerical estimate of the Artin value by a Mellin series.
    It suggests a rational coefficient of 128/2869. This coefficient
    has no proof here. The prime cutoff and series errors in this last
    script are not certified.

Finite tests are included for reproducibility. They do not verify the
general proofs or the external theorems.
