import Normalization
import TauCeti.NumberTheory.LFunctions.DedekindZeta.LeadingTerm

/-!
# Positive values versus leading coefficients for every number field

This file consumes Tau Ceti's actual continuation and functional equation.
The final equivalence is valid in positive rank as well as in rank zero.
-/

noncomputable section
open NumberField NumberField.InfinitePlace Module
open TauCeti.LFunctions
open scoped Classical ComplexConjugate
namespace ZagierBridge

variable (F : Type) [Field F] [NumberField F] {n : ℕ}

theorem tate_rank (hn : 2 ≤ n) :
    finrank ℝ (TauCeti.NumberField.tateEmbeddingSpace F (n - 1)) = places F n := by
  rw [TauCeti.NumberField.finrank_tateEmbeddingSpace_pred F (by omega), places_eq]

theorem real_zeta (n : ℕ) : ((dedekindZeta F n).re : ℂ) = dedekindZeta F n := by
  apply Complex.conj_eq_iff_re.mp
  rw [← NumberField.dedekindZeta_conj, map_natCast]

theorem volume_iff (hn : 2 ≤ n) (V : ℝ) :
    ZetaVolume F n V ↔ CoefficientVolume F n (dedekindZetaCLeadingCoeff F n) V := by
  have h := dedekindZeta_continuation_leadingTerm F hn
    (Z := dedekindZetaC F) (fun _ h => analyticAt_dedekindZetaC F h)
      (fun _ h => dedekindZetaC_eq_dedekindZeta F h)
  dsimp only at h
  rw [tate_rank F hn] at h
  exact volume_iff_aux F hn _ V (real_zeta F n) h.2.2.2.2.1

/-- In rank zero there is no derivative and the continued value is nonzero. -/
theorem rank_zero (hn : 2 ≤ n) (hz : places F n = 0) :
    dedekindZetaC F (1 - n) = (dedekindZetaCLeadingCoeff F n : ℂ) ∧
    dedekindZetaCLeadingCoeff F n ≠ 0 := by
  have h := dedekindZeta_continuation_leadingTerm F hn
    (Z := dedekindZetaC F) (fun _ h => analyticAt_dedekindZetaC F h)
      (fun _ h => dedekindZetaC_eq_dedekindZeta F h)
  dsimp only at h
  rw [tate_rank F hn,hz] at h
  exact ⟨by simpa using h.2.1.symm,h.2.2.1⟩

theorem rank_zero_iff (hn : 2 ≤ n) (hz : places F n = 0) :
    ZetaVolume F n 1 ↔ ∃ q : ℚ, dedekindZetaC F (1 - n) = q := by
  obtain ⟨he,hc⟩ := rank_zero F hn hz
  rw [volume_iff F hn,he,CoefficientVolume,hz,Nat.mul_zero,pow_zero,mul_one]
  constructor
  · rintro ⟨q,_,hq⟩
    exact ⟨q, by rw [hq,mul_one,Complex.ofReal_ratCast]⟩
  · rintro ⟨q,hq⟩
    have h : dedekindZetaCLeadingCoeff F n = (q : ℝ) :=
      Complex.ofReal_injective (by rw [hq,Complex.ofReal_ratCast])
    exact ⟨q,fun h0 => hc (by rw [h,h0,Rat.cast_zero]),by rw [mul_one,h]⟩

end ZagierBridge
#print axioms ZagierBridge.volume_iff
#print axioms ZagierBridge.rank_zero_iff
