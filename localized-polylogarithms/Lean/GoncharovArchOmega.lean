import GoncharovArchBasic

/-! # The archimedean domain for propagation of the five-term relation -/
noncomputable section
open scoped Classical
namespace GoncharovArch

def Ω (F : Type) [Field F] : Set (Ambient F) :=
  {p | ∀ σ, if σ.IsReal then (p σ).im = 0 ∧ 0 < (p σ).re ∧ (p σ).re < 1
    else p σ ≠ 0 ∧ p σ ≠ 1}

end GoncharovArch
