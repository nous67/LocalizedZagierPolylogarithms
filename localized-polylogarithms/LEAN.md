# Lean materials for Localized polylogarithm symbols over number fields

George Huo · Research preprint · Lean 4.24.0

Start with Section 9 and Table 1 of the article. The last declaration in
[statements.txt](Lean/statements.txt) displays all eleven inputs to the original
joint theorem. [Hypothesis-Check.md](Lean/Hypothesis-Check.md) and
[ALIGNMENT.md](Lean/ALIGNMENT.md) compare definitions and sources.

The three additional files are siblings of the Lean directory.
CycleComparison treats denominators. DepthFromTwoTests treats the
primitive bound and the period test. HodgeDescent derives scalar descent
from the differential and classical value laws. Its depth conclusion also
needs the primitive bound. Interpreting external results in these types
requires mathematical arguments outside the formal project.

Run the following commands from the directory containing this file.

```bash
bash verify.sh --records
python3 scripts/coefficients.py
bash verify.sh --full
```

The first checks saved records without invoking Lean. The second checks
the coefficients in Appendix B up to weight 128. The last command builds
and replays the archived project and checks the three supplements with
Lean. See [the project guide](Lean/README.md) for prerequisites. The
14,015 replayed declarations exclude the supplements.

ChatGPT, Codex and multiple AI agents generated substantial parts of the
mathematics, code and exposition. The author is responsible for the paper.
The AI checks were part of development. Independent review is welcome.
