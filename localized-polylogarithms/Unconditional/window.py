"""Re-use the original public archimedean proof with the 4.37 toolchain.

Only the group-valued part is needed. No sign reduction or presentation
of the abstract iterated cut enters the Tau Ceti build.
"""
from pathlib import Path
import re


def generate(project: Path, output: Path):
    parts = ["import RealQuadratic", "import Mathlib.Analysis.Normed.Module.Connected"]
    names = ["Symmetry", "BoxAlgebra"] + ["Arch" + suffix for suffix in
        "Basic Omega Domain Ops Density Limit Defect Midpoint Propagate Switch Increment Rigidity Final".split()]
    for name in names:
        source = "Goncharov" + name + ".lean"
        body = (project / source).read_text()
        if name == "Symmetry":
            body = body.split("namespace FiveRelation\n")[0] + "end GoncharovDilogr\n"
        if name == "ArchFinal":
            body = body.split("theorem rigidity ")[0] + "end GoncharovArch\n"
        body = re.sub(r"^(?:import |#print axioms ).*\n", "", body, flags=re.M)
        body = body.replace("PeriodCriterion.region", "ZagierBridge.region")
        body = body.replace("noncomputable section\n", "")
        body = body.replace("if_pos ", "ite_eq_left ").replace("if_neg ", "ite_eq_right ")
        body = body.replace("change f a = 0 ↔ f b = 0; ", "")
        # In this mathlib Tendsto.div concludes with pointwise function division.
        body = body.replace("[emb,map_div₀,Pi.div_apply] using", "[emb,map_div₀,Pi.div_apply] using!")
        body = body.replace("[add_zero] using\n      (ht.const_add", "[add_zero] using!\n      (ht.const_add")
        parts.append(f"\n/- Adapted from {source} -/\nnoncomputable section\n{body.strip()}\nend")
    parts.append("#print axioms GoncharovArch.vanish\n")
    output.write_text("\n".join(parts))


def positive(project: Path, output: Path):
    """Only the elementary real inequalities and the additive chamber lemma."""
    p = (project / "GoncharovPositive.lean").read_text()
    p = p[:p.index("variable [Infinite F]")].replace("private theorem regular", "theorem regular")
    p += "end FiveRelation\nend GoncharovDilogr\n"
    p += (project / "GoncharovSign.lean").read_text()
    p = re.sub(r"^(?:import |#print axioms ).*\n", "", p, flags=re.M)
    output.write_text("import WindowCore\n" + p +
        "\n#print axioms GoncharovDilogr.FiveRelation.same_mul\n#print axioms GoncharovDilogr.positive_aux\n")
