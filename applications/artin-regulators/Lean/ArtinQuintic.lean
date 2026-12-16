import Mathlib
/-! Algebraic and interval checks for the quintic in §7. -/
noncomputable section
namespace ArtinRegulators.Quintic

/-- All denominators and complements used in the two cycles. -/
theorem complements {F : Type*} [Field F] (a : F) (h : a^5 = a + 1) :
    a ≠ 0 ∧ a-1 ≠ 0 ∧
    1 - 1/a^4 = 1/a^5 ∧
    1 - (a-1)/a^6 = 1/((a-1)*a^12) ∧
    1 - 1/a = (a-1)/a := by
  have ha : a ≠ 0 := by intro hz; simp [hz] at h
  have hb : a-1 ≠ 0 := by
    intro hz
    have h1 := sub_eq_zero.mp hz
    simp [h1] at h
  refine ⟨ha,hb,?_,?_,?_⟩
  · field_simp
    linear_combination h
  · have e : (a-1)*a^12 - (a-1)^2*a^6 = 1 := by
      linear_combination (a^8-a^7+a^4-a^3+a^2-a+1)*h
    calc
      _ = ((a-1)*a^12 - (a-1)^2*a^6) / ((a-1)*a^12) := by field_simp
      _ = _ := by rw [e]
  · field_simp

/-- Any alternating boundary sends the exponent vectors to the
coefficients 0, -18 and 1, using (1-x) ∧ x. -/
theorem boundaries {M V : Type} [AddCommGroup M] [Module ℚ M]
    [AddCommGroup V] [Module ℚ V] (w : M →ₗ[ℚ] M →ₗ[ℚ] V)
    (hw : ∀ x, w x x = 0) (a b : M) :
    w ((-5:ℚ) • a) ((-4:ℚ) • a) = 0 ∧
    w ((-1:ℚ) • b - (12:ℚ) • a) (b - (6:ℚ) • a) +
      (18:ℚ) • w (b-a) (-a) = 0 := by
  have alt : w b a = -w a b := by
    have e := hw (a+b)
    simp only [map_add,LinearMap.add_apply,hw,zero_add,add_zero] at e
    exact eq_neg_of_add_eq_zero_left e
  simp only [map_smul,map_sub,map_neg,LinearMap.sub_apply,LinearMap.smul_apply,hw,alt]
  constructor <;> module

/-- Outward round the four enclosures to 15 decimal places. The
12-place displayed enclosures alone have insufficient precision. -/
theorem enclosure {a b c d : ℝ}
    (ha : 0.850171406786152 ≤ a ∧ a ≤ 0.850171406786153)
    (hb : -17.180725559199159 ≤ b ∧ b ≤ -17.180725559199158)
    (hc : 0.764375379908572 ≤ c ∧ c ≤ 0.764375379908573)
    (hd : -5.696418009074570 ≤ d ∧ d ≤ -5.696418009074569) :
    8.289591914000 < a*d-b*c ∧ a*d-b*c < 8.289591914001 := by
  constructor
  · nlinarith [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2,hd.1,hd.2]
  · nlinarith [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2,hd.1,hd.2]

/-- A real determinant detects a rational basis, in the two-dimensional
case of Proposition 7.1. No numerical value of an L-function is needed. -/
theorem rational_basis {V : Type} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (hV : Module.finrank ℚ V = 2)
    (r s : V →ₗ[ℚ] ℝ) (x y : V) (hd : 0 < r x * s y - r y * s x) :
    ∃ b : Module.Basis (Fin 2) ℚ V, b 0 = x ∧ b 1 = y := by
  have independent : LinearIndependent ℚ ![x,y] := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    rw [Fin.sum_univ_two] at hc
    have e := congrArg r hc
    have f := congrArg s hc
    simp only [map_add,map_smul,map_zero,Matrix.cons_val_zero,Matrix.cons_val_one,
      ← Rat.cast_smul_eq_qsmul ℝ,smul_eq_mul] at e f
    intro i
    fin_cases i
    · have h : (c 0 : ℝ) * (r x * s y - r y * s x) = 0 := by
        linear_combination s y * e - r y * f
      exact_mod_cast (mul_eq_zero.mp h).resolve_right hd.ne'
    · have h : (c 1 : ℝ) * (r x * s y - r y * s x) = 0 := by
        linear_combination r x * f - s x * e
      exact_mod_cast (mul_eq_zero.mp h).resolve_right hd.ne'
  let b := basisOfLinearIndependentOfCardEqFinrank independent (by simp [hV])
  exact ⟨b,by simp [b],by simp [b]⟩

end ArtinRegulators.Quintic
#print axioms ArtinRegulators.Quintic.complements
#print axioms ArtinRegulators.Quintic.boundaries
#print axioms ArtinRegulators.Quintic.enclosure
#print axioms ArtinRegulators.Quintic.rational_basis
