import WindowPeriods

/-!
Recursive contraction tests in Arithmetic Localization §11.2. The
relation at weight two uses the wedge and all period coordinates. A
comparison with a presentation by five-term relations is separate.
-/
open NumberField Module PeriodCriterion ZagierIntegral BBDR.Published ZagierLocalization
open scoped Classical TensorProduct
noncomputable section
namespace ArithmeticLocalization.Local
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 480000
set_option synthInstance.maxSize 950
set_option maxRecDepth 4400

abbrev FormalQ (F : Type) [Field F] := ℚ ⊗[ℤ] FormalZ F
abbrev LogTest (F : Type) [Field F] := Additive Fˣ →ₗ[ℤ] ℤ

variable {F : Type} [Field F]

/-- Multiply the coefficient at x by φ(x), for an integral homomorphism
of the multiplicative group (written additively). -/
def contract (φ : LogTest F) : FormalZ F →ₗ[ℤ] FormalZ F :=
  Finsupp.linearCombination ℤ fun a : Args F => φ (logZ F a.val) • Finsupp.single a 1

def readLast {A M : Type} [AddCommGroup A] [AddCommGroup M] (φ : M →ₗ[ℤ] ℤ) :
    A ⊗[ℤ] M →ₗ[ℤ] A :=
  (TensorProduct.rid ℤ A).toLinearMap.comp (TensorProduct.map LinearMap.id φ)

theorem readLast_tmul {A M : Type} [AddCommGroup A] [AddCommGroup M] (φ : M →ₗ[ℤ] ℤ)
    (a : A) (m : M) : readLast φ (a ⊗ₜ[ℤ] m) = φ m • a := by
  simp [readLast]

theorem contract_eq (j : ℕ) (φ : LogTest F) :
    (rels F standard j).mkQ.comp (contract φ) =
    (readLast (A := FormalZ F ⧸ rels F standard j) φ).comp
      (table F standard (j+1)).d.toIntLinearMap := by
  apply Finsupp.lhom_ext
  intro a n
  change (rels F standard j).mkQ (contract φ (Finsupp.single a n)) =
    readLast φ (Finsupp.linearCombination ℤ (fun b : Args F =>
      (rels F standard j).mkQ (Finsupp.single b 1) ⊗ₜ[ℤ] logZ F b.val) (Finsupp.single a n))
  simp only [contract,Finsupp.linearCombination_single,map_zsmul,readLast_tmul]

/-- The right side tests the actual rationalized tensor boundary. -/
theorem contraction_test (j : ℕ) (φ : LogTest F) (x : FormalQ F) :
    (contract φ).baseChange ℚ x ∈ commonQ (table F standard j).d (vector F j (standard j)) ↔
      (readLast (A := FormalZ F ⧸ rels F standard j) φ).baseChange ℚ
        (rational (table F standard (j+1)).d x) = 0 := by
  rw [← ker_common,LinearMap.mem_ker]
  change (rels F standard j).mkQ.baseChange ℚ ((contract φ).baseChange ℚ x) = 0 ↔ _
  rw [← LinearMap.comp_apply,← LinearMap.baseChange_comp,contract_eq,LinearMap.baseChange_comp]
  rfl

/-- Start with the wedge test in weight two. At each subsequent
weight every contraction must be allowable one weight below and have
zero period there. -/
def Allowable : ℕ → FormalQ F → Prop
  | 0, x => rational (table F standard 0).d x = 0
  | j+1, x => ∀ φ : LogTest F, Allowable j ((contract φ).baseChange ℚ x) ∧
      period (vector F j (standard j)) ((contract φ).baseChange ℚ x) = 0

theorem allowable_of_cycle (j : ℕ) (x : FormalQ F) (hx : rational (table F standard j).d x = 0) :
    Allowable j x := by
  induction j generalizing x with
  | zero => exact hx
  | succ j ih =>
    rw [Allowable]
    intro φ
    have h := (contraction_test j φ x).mpr (by rw [hx,map_zero])
    rw [mem_commonQ] at h
    exact ⟨ih _ h.1,h.2⟩

variable [NumberField F] {i : ℕ} {η : ℝ}

def rationalSum (q : ℚ) (z : CommonZ F i η) : FormalQ F := q ⊗ₜ[ℤ] z.val.val

theorem allowable_all (q : ℚ) (z : CommonZ F i η) (j : Wt i) :
    Allowable j.val (rationalSum q z) := by
  apply allowable_of_cycle
  have h : (table F standard j.val).d z.val.val = 0 := (nativeAt z j).property
  rw [rationalSum,rational_tmul,h,TensorProduct.tmul_zero]

theorem period_rationalSum (q : ℚ) (z : CommonZ F i η) (j : Wt i) (σ : F →+* ℂ) :
    readAxis (j.val+2) (period (vector F j.val (standard j.val)) (rationalSum q z) σ) =
      scaledPeriod q z j σ := by
  rw [rationalSum,period_tmul,Pi.smul_apply,← Rat.cast_smul_eq_qsmul ℝ,
    map_smul,smul_eq_mul,readAxis_apply]
  rfl

end ArithmeticLocalization.Local
#print axioms ArithmeticLocalization.Local.contraction_test
#print axioms ArithmeticLocalization.Local.allowable_of_cycle
#print axioms ArithmeticLocalization.Local.allowable_all
#print axioms ArithmeticLocalization.Local.period_rationalSum
