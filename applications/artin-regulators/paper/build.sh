set -e
for i in 1 2 3; do pdflatex -interaction=nonstopmode -halt-on-error Artin-Regulators.tex > build.txt || (tail -n12 build.txt | cut -c1-240; exit 1); done
grep -E '^!|Overfull|Underfull|Warning|Output written' build.txt | cut -c1-180 | head -30
