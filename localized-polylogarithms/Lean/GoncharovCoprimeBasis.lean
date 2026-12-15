import GoncharovCoprime
import GoncharovLogSpan
import GoncharovBasis

/-!
# Affine grids in the canonical space of logarithms

A finite set of algebraic integers suffices to express a pair of vectors.
Replace its logarithms by a coprime spanning family before interpolation.
-/
noncomputable section
open NumberField SingularProduct DirectSymbol
open scoped Classical
namespace Goncharov
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 310000
set_option maxRecDepth 4200

variable (F : Type) [Field F] [NumberField F]

theorem canonical_grids_of_finite (N : ℕ)
    (hc : ∀ S : Finset (𝓞 F), ∃ (m : ℕ) (y : Fin m → 𝓞 F),
      (∀ j, y j ≠ 0) ∧ (∀ j, ∀ σ : F →+* ℝ, 0 < σ (y j : F)) ∧
      (Pairwise fun j k => IsCoprime (y j) (y k)) ∧
      (∀ v, primeNorm F v = 2 → ∃ j, y j ∈ v.asIdeal) ∧
      ∀ x ∈ S, logValue (canonical F) (x : F) ∈
        Submodule.span ℝ (Set.range fun j => logValue (canonical F) (y j : F))) :
    AffineGrids N ((fun d : MainData.Coeff F => d.offsets (canonical F)) ''
      {d | d.TotallyPositive}) := by
  apply coprime_grids F (canonical F) N
  intro q p
  obtain ⟨S,hq,hp⟩ := finite_logs F q p
  obtain ⟨m,y,hn,hpos,hcop,h2,hspan⟩ := hc S
  have hle : Submodule.span ℝ ((fun x : 𝓞 F => logValue (canonical F) (x : F)) ''
      (S : Set (𝓞 F))) ≤ Submodule.span ℝ (Set.range fun j =>
        logValue (canonical F) (y j : F)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact hspan x hx
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hle hq)
  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hle hp)
  exact ⟨m,y,a,b,hn,hpos,hcop,h2,ha.symm,hb.symm⟩

theorem canonical_grids (N : ℕ) :
    AffineGrids N ((fun d : MainData.Coeff F => d.offsets (canonical F)) ''
      {d | d.TotallyPositive}) :=
  canonical_grids_of_finite F N (GoncharovBasis.coprime_logs (canonical F))

end Goncharov

#print axioms Goncharov.canonical_grids_of_finite
#print axioms Goncharov.canonical_grids

