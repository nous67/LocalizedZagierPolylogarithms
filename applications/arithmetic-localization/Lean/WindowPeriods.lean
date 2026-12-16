import WindowCutoff

/-! Read one coordinate of the regulator of a shared rational cycle
at any embedding. The factor is (n-1)! in weight n. -/
open Filter NumberField Module PeriodCriterion ZagierIntegral BBDR.Published
open scoped Classical TensorProduct
noncomputable section
namespace ArithmeticLocalization.Local
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 430000
set_option synthInstance.maxSize 950
set_option maxRecDepth 4400

variable {F : Type} [Field F] [NumberField F] {i : ℕ} {η : ℝ}
    (K : ℕ → Type) [∀ n, AddCommGroup (K n)] [∀ n, Module ℚ (K n)]
    (ρ : ∀ j, K (j+2) →ₗ[ℚ] target F j)
    (ψ : ∀ j, NativeQuot F standard j →+ K (j+2))
    (hb : ∀ j, BBDR.Published.Borel F j (ρ j))
    (hg : ∀ j, BBDR.Published.Diagram F standard j (ρ j) (ψ j))

def coordinate (F : Type) [Field F] (i : ℕ) (σ : F →+* ℂ) : target F i →ₗ[ℚ] ℝ :=
  ((readAxis (i+2)).comp
    ((LinearMap.proj σ : AllComplex F →ₗ[ℝ] ℂ).comp (target F i).subtype)).restrictScalars ℚ

def scaledPeriod (q : ℚ) (z : CommonZ F i η) (j : Wt i) (σ : F →+* ℂ) : ℝ :=
  (q:ℝ) * component (j.val+2) (vector F j.val (standard j.val) z.val.val σ)

include hg in
theorem shared_period (q : ℚ) (z : CommonZ F i η) (j : Wt i) (σ : F →+* ℂ) :
    coordinate F j.val σ (ρ j.val (q • imageAt K ψ z j)) =
      ((j.val+1).factorial : ℝ) * scaledPeriod q z j σ := by
  rw [map_smul,map_smul,← Rat.cast_smul_eq_qsmul ℝ,smul_eq_mul]
  change _ * readAxis (j.val+2)
    ((ρ j.val (ψ j.val (nativeMk F standard j.val (nativeAt z j)))).val σ) = _
  rw [hg,Pi.smul_apply,map_nsmul,nsmul_eq_mul,readAxis_apply,same_sum]
  unfold scaledPeriod
  ring

include hb hg in
/-- Realize every coordinate of the regulator of any rational tuple
as a period of one common sum. Absorb the factorial into the tuple. -/
theorem prescribe (i : ℕ) (hη : 0 < η) :
    ∀ᶠ X in atTop, ∀ t : ∀ j : Wt i, K (j.val+2),
      ∃ (q : ℚ) (z : CommonZ F i η), 0 < q ∧
        (∀ a ∈ z.val.val.support, admissible η X a) ∧
        ∀ j σ, scaledPeriod q z j σ = coordinate F j.val σ (ρ j.val (t j)) := by
  filter_upwards [at_large_cutoffs K ρ ψ hb hg i hη] with X hX
  intro t
  obtain ⟨q,z,hq,hs,hz⟩ := hX (fun j => ((j.val+1).factorial : ℚ) • t j)
  refine ⟨q,z,hq,hs,fun j σ => ?_⟩
  have e := shared_period K ρ ψ hg q z j σ
  rw [hz,map_smul,map_smul,← Rat.cast_smul_eq_qsmul ℝ,smul_eq_mul,Rat.cast_natCast] at e
  exact mul_left_cancel₀ (by positivity : ((j.val+1).factorial : ℝ) ≠ 0) e.symm

end ArithmeticLocalization.Local
#print axioms ArithmeticLocalization.Local.shared_period
#print axioms ArithmeticLocalization.Local.prescribe
