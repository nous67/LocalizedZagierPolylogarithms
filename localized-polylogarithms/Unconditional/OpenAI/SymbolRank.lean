import ModelCover
import CycleSpace

/-!
# An algebraic target for the degree-three comparison

It suffices to hit each integral symbol class in the rational pre-Bloch
group by a linear map from a subspace of the exact-category model.
There is no condition on the other images, nor any regulator identity.
Constructing such a map is still a hypothesis of this theorem.
-/
noncomputable section
namespace ZagierRank
open ZagierSymbols NumberField Module BBDR
open scoped Classical

variable (F : Type) [Field F] [NumberField F] [IsTotallyComplex F]

def SymbolComparison : Prop :=
  ∃ (S : Submodule ℚ (WeightSpace F 0)) (φ : S →ₗ[ℚ] Ambient F),
    ∀ z : Cycle F 0, symbol F z ∈ LinearMap.range φ

theorem symbol_upper (h : SymbolComparison F) : RankBound F := by
  obtain ⟨S,φ,hφ⟩ := h
  obtain ⟨hf,hr⟩ := upper F 0
  have hs : space F ≤ LinearMap.range φ := by
    rw [space,Submodule.span_le]
    rintro _ ⟨z,rfl⟩
    exact hφ z
  let inc := Submodule.inclusion hs
  have hi : Function.Injective inc := Submodule.inclusion_injective hs
  exact ⟨Module.Finite.of_injective inc hi,
    (LinearMap.finrank_le_finrank_of_injective hi).trans
      (φ.finrank_range_le.trans (S.finrank_le.trans hr))⟩

theorem symbol_cover (h : SymbolComparison F)
    (p : TauCeti.preBloch F →+ ZagierIntegral.Reg F 0) (hp : Compatible F p) :
    Nonempty (PeriodDescent.Cover F 0) :=
  ⟨ZagierSymbols.toCover F (symbol_upper F h) p hp⟩

end ZagierRank
#print axioms ZagierRank.symbol_upper
#print axioms ZagierRank.symbol_cover
