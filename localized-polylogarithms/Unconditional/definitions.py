"""Compile the project's declarations on the two other versions of Lean.

The declaration bodies are read verbatim, with their original names.
We supply imports, namespaces, notation and section variables only.
"""
from pathlib import Path
import re


def generate(project: Path, output: Path):
    here = Path(__file__).resolve().parent
    lines = ["""import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.LinearAlgebra.ExteriorPower.Basic
noncomputable section
open Module NumberField
open scoped Classical TensorProduct
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 4200
namespace PeriodCriterion
variable (F : Type*) [Field F] [NumberField F]"""]

    def take(module, *names):
        folder = here / "Project" if module in ("UpperRank", "ImaginaryReduction") else project
        body = (folder / (module + ".lean")).read_text()
        lines.append("\n/- From " + module + ".lean -/")
        for name in names:
            match = re.search(r"^(?:abbrev|def|structure) " + name + r"(?= |$)[^\n]*(?:\n [^\n]*)*",
                              body, flags=re.M)
            if not match:
                raise ValueError(f"Missing {module}.{name}")
            lines.append(match[0] + "\n")

    take("PeriodCriterion", "term", "polylog", "correction", "component", "zagier",
         "Place", "period", "periods", "scale", "region")
    lines.append("""end PeriodCriterion
namespace DirectSymbol
variable {F : Type} [Field F] {V : Type*} [AddCommGroup V] (ℓ : Additive Fˣ →+ V)""")
    take("DirectSymbol", "logValue")
    lines.append("end DirectSymbol\nopen PeriodCriterion")
    # Includes the recursive packet construction and proofs on generators.
    integral = (project / "ZagierIntegral.lean").read_text()
    segment = integral[integral.index("namespace ZagierIntegral"):integral.index("#print axioms")]
    # The newer simp sets need an explicit coercion in two generator proofs.
    for index, component in ((1, "d"), (2, "p")):
        segment = segment.replace("simp [build,ha,joint,Finsupp.linearCombination_single]",
            f"""simp only [build, dite_eq_left ha]
  change (joint d p (Finsupp.single ⟨a,ha⟩ 1)).{index} = {component} a
  simp [joint,Finsupp.linearCombination_single]""", 1)
    lines.append(segment)
    lines.append("""namespace ZagierIntegral
variable (F : Type) [Field F] (v : Values F) (j i : ℕ)""")
    take("ZagierLocalizationSymbols", "FormalZ", "sumBoundary", "sumPeriods")
    take("ZagierGlobalValues", "globalPeriod", "globalValues")
    lines.append("end ZagierIntegral\nnamespace ZagierIntegral\nvariable (F : Type) [Field F] [NumberField F] (i : ℕ)")
    take("ZagierFormal", "basis")
    take("ZagierClassical", "classicalColumn")
    lines.append("""end ZagierIntegral
open ZagierIntegral
namespace ZagierReference
variable (F : Type) [Field F] (v : Values F) (j : ℕ)""")
    take("ZagierLocalizationReference", "Cycles")
    lines.append("""end ZagierReference
open ZagierReference
namespace BBDR
variable (F : Type) [Field F] [NumberField F] (i : ℕ)""")
    take("ZagierPrimitiveQuotient", "Cycle", "cyclePeriod")
    lines.append("""variable {E : Type} [AddCommGroup E] [Module ℚ E] (r : E →ₗ[ℚ] Reg F i)""")
    take("ZagierCited", "ContainsPeriods")
    lines.append("namespace UpperRank")
    take("UpperRank", "Upper")
    lines.append("end UpperRank\nnamespace PeriodDescent")
    take("ImaginaryReduction", "Cover", "Below", "Tuple", "det", "GlobalValue", "WindowValue")
    lines.append("end PeriodDescent\nend BBDR\n#print axioms ZagierIntegral.δ_symbol")
    output.write_text("\n".join(lines) + "\n")


def prebloch(tau: Path, output: Path):
    """Compile the pre-Bloch presentation from Tau Ceti in OpenAI's toolchain."""
    source = (tau / "TauCeti/RingTheory/BlochGroup/PreBloch.lean").read_text()
    source = source.replace("FreeAddCommGroup", "FreeAbelianGroup")
    source = source.replace("MonoidHom.coe_ofClass",
        "show ∀ a, (f : A →* B) a = f a from fun _ => rfl")
    compat = """
/- Adaptation for the 4.34.1 mathlib API. -/
theorem IsUnit.map_ringInverse {R S : Type*} [Ring R] [Ring S]
    {H : Type*} [FunLike H R S] [RingHomClass H R S]
    {x : R} (hx : IsUnit x) (f : H) : f x⁻¹ʳ = (f x)⁻¹ʳ := by
  obtain ⟨u,rfl⟩ := hx
  rw [Ring.inverse_unit]
  change f ((u⁻¹ : Rˣ) : R) = ((Units.map (f : R →* S) u : Sˣ) : S)⁻¹ʳ
  rw [Ring.inverse_unit]
  rfl

"""
    source = source.replace("namespace TauCeti\n", compat + "namespace TauCeti\n", 1)
    output.write_text(source + "\n#print axioms TauCeti.preBlochSymbol_fiveTerm\n")
