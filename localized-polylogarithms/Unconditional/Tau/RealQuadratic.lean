import Leading
import CharacterValues
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Quadratic

/-!
# The even-weight Zagier determinant over all real quadratic fields

The arithmetic content is rationality and nonvanishing of the normalized
zeta value. The matrix has size zero, so the result holds uniformly in
the definition of the cycle predicate and the column map.
-/

noncomputable section
namespace ZagierBridge
open NumberField NumberField.InfinitePlace Module
open TauCeti.LFunctions TauCeti.Multiquadratic
open NumberField.QuadraticField (isFundamentalDiscr_discr)
open scoped Classical

variable (F : Type) [Field F] [NumberField F] {n : ℕ}

theorem quadratic_rational (hF : finrank ℚ F = 2) (hn : 2 ≤ n) :
    ∃ q : ℚ, dedekindZetaC F (1 - n) = q := by
  have h : (1 : ℂ) - n ≠ 1 :=
    fun e => (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)) (sub_eq_self.mp e)
  rw [dedekindZetaC_eq_riemannZeta_mul_LFunction hF h]
  have : NeZero (discr F).natAbs := ⟨Int.natAbs_ne_zero.mpr (discr_ne_zero F)⟩
  let χ := fundamentalDiscriminantChar (discr F) (@isFundamentalDiscr_discr F _ _ ⟨hF⟩)
  obtain ⟨a,ha⟩ := riemann_rational (show 1 ≤ n by omega)
  obtain ⟨b,hb⟩ := character_rational χ (show 1 ≤ n by omega)
  exact ⟨a*b,by rw [ha,hb,Rat.cast_mul]⟩

theorem quadratic_even_volume [IsTotallyReal F] (hF : finrank ℚ F = 2)
    (hn : 2 ≤ n) (he : Even n) : ZetaVolume F n 1 := by
  have hz : places F n = 0 := by simp [places_eq,he]
  exact (rank_zero_iff F hn hz).mpr (quadratic_rational F hF hn)

abbrev FormalZ := {x : F // x ≠ 0 ∧ x ≠ 1} →₀ ℤ

def region (η : ℝ) (x : F) : Prop :=
  ∀ v : InfinitePlace F, ‖v.embedding x - 1/2‖ < min η (1/4)

def scale (n : ℕ) : ℝ :=
  Real.pi ^ (n * (finrank ℚ F - places F n)) / Real.sqrt |(discr F : ℝ)|

theorem localized_of_rank_zero (hz : places F n = 0) (hv : ZetaVolume F n 1)
    (η : ℝ) (cycle : FormalZ F → Prop) (column : FormalZ F → Place F n → ℝ) :
    ∃ w : Place F n → FormalZ F, (∀ j, cycle (w j)) ∧
      (∀ j x, x ∈ (w j).support → region F η x.val) ∧
      (Pi.basisFun ℝ (Place F n)).det (fun j => column (w j)) ≠ 0 ∧
      ∃ q : ℚ, q ≠ 0 ∧ dedekindZeta F n =
        (((q : ℝ) * scale F n * (Pi.basisFun ℝ (Place F n)).det
          (fun j => column (w j)) : ℝ) : ℂ) := by
  have : IsEmpty (Place F n) := Fintype.card_eq_zero_iff.mp hz
  obtain ⟨q,hq,he⟩ := hv
  refine ⟨fun _ => 0,fun j => isEmptyElim j,fun j => isEmptyElim j,?_⟩
  rw [Basis.det_isEmpty]
  refine ⟨one_ne_zero,q,hq,?_⟩
  have hD : (Real.sqrt |(discr F : ℝ)| : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F)))).ne'
  change dedekindZeta F n = (((q : ℝ) * scale F n * 1 : ℝ) : ℂ)
  rw [mul_one,scale,← mul_div_assoc,Complex.ofReal_div,eq_div_iff hD]
  simpa only [mul_one] using he

theorem real_quadratic_even [IsTotallyReal F] (hF : finrank ℚ F = 2)
    (hn : 2 ≤ n) (he : Even n) (η : ℝ)
    (cycle : FormalZ F → Prop) (column : FormalZ F → Place F n → ℝ) :
    ∃ w : Place F n → FormalZ F, (∀ j, cycle (w j)) ∧
      (∀ j x, x ∈ (w j).support → region F η x.val) ∧
      (Pi.basisFun ℝ (Place F n)).det (fun j => column (w j)) ≠ 0 ∧
      ∃ q : ℚ, q ≠ 0 ∧ dedekindZeta F n =
        (((q : ℝ) * scale F n * (Pi.basisFun ℝ (Place F n)).det
          (fun j => column (w j)) : ℝ) : ℂ) :=
  localized_of_rank_zero F (by simp [places_eq,he]) (quadratic_even_volume F hF hn he)
    η cycle column

end ZagierBridge
#print axioms ZagierBridge.quadratic_rational
#print axioms ZagierBridge.quadratic_even_volume
#print axioms ZagierBridge.real_quadratic_even
