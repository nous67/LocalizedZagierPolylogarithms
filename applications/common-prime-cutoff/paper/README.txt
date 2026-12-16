Integral depth one with a common prime cutoff
Research draft for review | 16 December 2026

Common-Prime-Cutoff.pdf is the paper. Common-Prime-Cutoff.tex contains
the complete source with inline references. Run the following command
three times from this folder to rebuild the PDF with TeX Live.

    pdflatex -interaction=nonstopmode -halt-on-error Common-Prime-Cutoff.tex

Theorem 1.1 proposes a proof of Dan-Cohen and Corwin's integral depth-1
conjecture for all fixed degree bounds. The original formulation is in
Conjecture 2.3.6 at https://arxiv.org/pdf/1811.07364 (page 10).
The paper adapts the localization technique in the manuscripts cited
as [HS] and [HK]. It does not assume the conclusions of those drafts.

The guide on the final page suggests checks. The main arithmetic claim
is Proposition 6.2, especially its uniformity in the prescribed values.
For the motivic normalization see Lemma 2.2. This AI-assisted argument
has not been independently refereed or formally verified.

Optional finite example
-----------------------
Run the following command with Python 3.9 or newer. No third-party
packages are needed.

    python3 verify.py

Compare the printed lines to expected-output.txt. The script uses
integer arithmetic and rigorous series bounds to check the rank
criterion for the primes up to 19 in degrees through 4. The general
proof does not rely on this example. The test cannot establish the
asymptotic claim or give a threshold for it.
