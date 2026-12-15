import GoncharovTensorCorrection
import GoncharovPlaceLog

/-!
# The even lower-period correction on simultaneous columns

We use the explicit binomial coefficients of the proposed period
normalization. This file proves the linear algebra and evaluates the
corrected columns. The actual realization of formal symbols by these
periods remains a hypothesis for rational descent.
-/
noncomputable section
open NumberField PeriodCriterion DirectSymbol Goncharov Finset DepthLift
open scoped Classical TensorProduct
namespace GoncharovTensor
set_option maxHeartbeats 6900000
set_option synthInstance.maxHeartbeats 460000
set_option synthInstance.maxSize 730
set_option maxRecDepth 4200

variable (F : Type) [Field F] [NumberField F] (i : ℕ)

def testPlace : PeriodCriterion.Index F i → Option (InfinitePlace F)
  | .inl none => none
  | .inl (some ⟨_,σ⟩) => some σ.val
  | .inr σ => some σ.val

def testLog (k : PeriodCriterion.Index F i) : RealLog F →ₗ[ℝ] ℝ :=
  (testPlace F i k).elim 0 (placeLog F)

def krsFactor (m d : ℕ) : ℝ :=
  (2:ℝ)^d / ((d+1).factorial:ℝ) *
    ((Nat.choose (2*m-d-3) (m-1) : ℝ) / (Nat.choose (2*m-3) (m-1) : ℝ))

def krsScalar (j : PeriodCriterion.Index F i) (r : Deg i)
    (k : PeriodCriterion.Index F i) (s : Deg i) : ℝ :=
  if testPlace F i j = testPlace F i k ∧ Even (r.val - s.val)
  then krsFactor (weight F i k) (r.val - s.val) else 0

def krsCoeff : Coeff F i :=
  fun j r k s => krsScalar F i j r k s • contract (testLog F i k) r.val s.val

omit [NumberField F] in
theorem krs_diagonal : Diagonal F i (krsCoeff F i) := by
  intro j r k s h p
  refine ⟨krsScalar F i j r k s * (testLog F i k p)^(r.val-s.val),?_⟩
  rw [krsCoeff,LinearMap.smul_apply,contract_pure _ _ _ (Nat.le_of_lt h.2.2.2.2),smul_smul]

def krsOperator := correction F i (krsCoeff F i)

def krsColumn (x : F) : Target F i := (1+krsOperator F i) (matrixColumn F i x)

theorem krs_pow : krsOperator F i ^ (i+1) = 0 :=
  correction_pow F i (krsCoeff F i)

theorem krs_preserves : ∀ x ∈ space F i, krsOperator F i x ∈ space F i :=
  correction_preserves F i _ (krs_diagonal F i)

theorem krs_bottom (x : F) (r : Deg i) :
    (krsColumn F i x).1 r =
      if 2 ≤ r.val then bottom (r.val-2) (logValue (canonical F) (1-x)) (logValue (canonical F) x)
      else 0 := by
  rw [krsColumn,LinearMap.add_apply,Module.End.one_apply,Prod.fst_add,krsOperator,
    correction_bottom,add_zero]
  exact column_bottom F i x r

def krsPeriod (x : F) (k : PeriodCriterion.Index F i) (s : Deg i) (σ : InfinitePlace F) : ℝ :=
  tests F i id x k +
    ∑ j : PeriodCriterion.Index F i, ∑ r : Deg i, if allowed F i j r k s then
      tests F i id x j * (krsScalar F i j r k s * Real.log ‖σ.embedding x‖ ^ (r.val-s.val))
    else 0

theorem krs_tail (x : F) (k : PeriodCriterion.Index F i) (s : Deg i) (σ : InfinitePlace F)
    (hσ : testPlace F i k = some σ) (hw : weight F i k + s.val ≤ i+2) :
    (krsColumn F i x).2 k s =
      krsPeriod F i x k s σ • pure s.val (logValue (canonical F) x) := by
  have hk : k ≠ base F i := by
    intro e
    subst k
    cases hσ
  have hL : testLog F i k = placeLog F σ := by rw [testLog,hσ]; rfl
  rw [krsColumn,LinearMap.add_apply,Module.End.one_apply,Prod.snd_add,Pi.add_apply,Pi.add_apply,
    krsOperator,correction_tail,krsPeriod,add_smul]
  congr 1
  · exact (column_tail F i x k s).trans (if_pos ⟨hk,hw⟩)
  · rw [Finset.sum_smul]
    refine sum_congr rfl fun j _ => ?_
    rw [Finset.sum_smul]
    refine sum_congr rfl fun r _ => ?_
    split
    · next h =>
      have hr : weight F i j + r.val ≤ i+2 := h.2.2.1.trans_le h.2.2.2.1
      have he := (column_tail F i x j r).trans (if_pos ⟨h.1,hr⟩)
      rw [matrixColumn,he,map_smul,krsCoeff,LinearMap.smul_apply,hL,
        contract_log _ _ _ _ (Nat.le_of_lt h.2.2.2.2),smul_smul,smul_smul,mul_assoc]
    · rw [zero_smul]

/-- The corrected scalar at a place is independent of the length of the
remaining tail. Only periods at the same place, of strictly lower weight
and the same parity, enter the additional sum. -/
def lowerPeriod (x : F) (k : PeriodCriterion.Index F i) (σ : InfinitePlace F) : ℝ :=
  tests F i id x k +
    ∑ j : PeriodCriterion.Index F i,
      if testPlace F i j = some σ ∧ weight F i j < weight F i k ∧
          Even (weight F i k - weight F i j) then
        tests F i id x j * (krsFactor (weight F i k) (weight F i k - weight F i j) *
          Real.log ‖σ.embedding x‖ ^ (weight F i k - weight F i j)) else 0

theorem krsPeriod_eq (x : F) (k : PeriodCriterion.Index F i) (s : Deg i) (σ : InfinitePlace F)
    (hσ : testPlace F i k = some σ) (hw : weight F i k + s.val ≤ i+2) :
    krsPeriod F i x k s σ = lowerPeriod F i x k σ := by
  have hk : k ≠ base F i := by
    intro e
    subst k
    cases hσ
  unfold krsPeriod lowerPeriod
  refine congrArg (tests F i id x k + ·) (sum_congr rfl fun j _ => ?_)
  let r : Deg i := ⟨s.val + (weight F i k - weight F i j), by omega⟩
  have hr : r.val = s.val + (weight F i k - weight F i j) := rfl
  rw [sum_eq_single_of_mem r (mem_univ _)]
  · have hd : r.val - s.val = weight F i k - weight F i j := by omega
    by_cases ha : allowed F i j r k s
    · have hlt : weight F i j < weight F i k := by
        rcases ha with ⟨_,_,he,_,hp⟩
        omega
      rw [if_pos ha,krsScalar,hσ,hd]
      by_cases h : testPlace F i j = some σ ∧ Even (weight F i k - weight F i j)
      · rw [if_pos h,if_pos ⟨h.1,hlt,h.2⟩]
      · rw [if_neg h,if_neg (fun h' => h ⟨h'.1,h'.2.2⟩),zero_mul,mul_zero]
    · rw [if_neg ha,if_neg]
      rintro ⟨hj,hle,_⟩
      apply ha
      refine ⟨?_,hk,by omega,hw,by omega⟩
      intro e
      subst j
      cases hj
  · intro t _ ht
    apply if_neg
    rintro ⟨_,_,he,_,hp⟩
    exact ht (Fin.ext (by omega))

theorem krs_tail_period (x : F) (k : PeriodCriterion.Index F i) (s : Deg i) (σ : InfinitePlace F)
    (hσ : testPlace F i k = some σ) (hw : weight F i k + s.val ≤ i+2) :
    (krsColumn F i x).2 k s =
      lowerPeriod F i x k σ • pure s.val (logValue (canonical F) x) := by
  rw [krs_tail F i x k s σ hσ hw,krsPeriod_eq F i x k s σ hσ hw]

theorem krs_unused (x : F) (k : PeriodCriterion.Index F i) (s : Deg i)
    (h : ¬(k ≠ base F i ∧ weight F i k + s.val ≤ i+2)) :
    (krsColumn F i x).2 k s = 0 := by
  rw [krsColumn,LinearMap.add_apply,Module.End.one_apply,Prod.snd_add,Pi.add_apply,Pi.add_apply,
    krsOperator,correction_tail,matrixColumn,column_tail,if_neg h,zero_add]
  refine sum_eq_zero fun j _ => sum_eq_zero fun r _ => ?_
  exact if_neg (fun e => h ⟨e.2.1,e.2.2.2.1⟩)

variable {η : ℝ} (hη : 0 < η)
include hη

theorem krs_span :
    Submodule.span ℝ (Set.range fun x : Points F η => krsColumn F i x.val) = space F i :=
  correction_span F i _ (krs_diagonal F i) hη

theorem krs_rational {M : Type*} [AddCommGroup M] [Module ℚ M]
    (u : Points F η → M)
    (A : (ℝ ⊗[ℚ] M) →ₗ[ℝ] Target F i) (hA : Function.Injective A)
    (hh : LinearMap.range A ≤ space F i)
    (ha : ∀ x, A ((1:ℝ) ⊗ₜ[ℚ] u x) = krsColumn F i x.val) :
    LinearMap.range A = space F i ∧ Submodule.span ℚ (Set.range u) = ⊤ :=
  correction_rational F i _ (krs_diagonal F i) hη u A hA hh ha

variable {I : Type*} [Fintype I] [DecidableEq I]
    {K : I → Type*} [∀ a, AddCommGroup (K a)] [∀ a, Module ℚ (K a)]
    {X : Type*} [AddCommGroup X] [Module ℚ X]
    {T : ℕ → Type*} [∀ j, AddCommGroup (T j)] [∀ j, Module ℚ (T j)]

theorem krs_depth (wt : I → ℕ) (n : ℕ)
    (u : Points F η → ∀ a, K a)
    (A : (ℝ ⊗[ℚ] (∀ a, K a)) →ₗ[ℝ] Target F i) (hA : Function.Injective A)
    (hh : LinearMap.range A ≤ space F i)
    (ha : ∀ x, A ((1:ℝ) ⊗ₜ[ℚ] u x) = krsColumn F i x.val)
    (P : ℕ → Submodule ℚ X) (hmono : Monotone P)
    (cut : ∀ j, X →ₗ[ℚ] T j) (hzero : LinearMap.ker (cut 0) = ⊥)
    (B : ∀ j (m : Fin (j+1) → I), MultilinearMap ℚ (fun a => K (m a)) (T j))
    (lift : ∀ j, (Fin (j+1) → Points F η) → X)
    (hupper : ∀ j, P j ≤ LinearMap.ker (cut j))
    (hwords : ∀ j, Submodule.map (cut j) (LinearMap.ker (cut (j+1))) ≤
        wordSpace wt n (B j))
    (hmem : ∀ j a, lift j a ∈ P (j+1))
    (hcut : ∀ j a, cut j (lift j a) =
      ∑ m ∈ patterns wt n (j+1), B j m (fun b => u (a b) (m b))) (k : ℕ) :
    P k = LinearMap.ker (cut k) ∧
    Submodule.map (cut k) (P (k+1)) = wordSpace wt n (B k) ∧
    Nonempty (((P (k+1)) ⧸ (P k).comap (P (k+1)).subtype) ≃ₗ[ℚ] wordSpace wt n (B k)) := by
  exact depth_criterion F i hη (krsOperator F i) (krs_preserves F i)
    (correction_local F i (krsCoeff F i)) wt n u A hA hh ha P hmono cut hzero B lift
    hupper hwords hmem hcut k

end GoncharovTensor
#print axioms GoncharovTensor.krs_pow
#print axioms GoncharovTensor.krs_preserves
#print axioms GoncharovTensor.krs_bottom
#print axioms GoncharovTensor.krs_tail
#print axioms GoncharovTensor.krs_tail_period
#print axioms GoncharovTensor.krs_unused
#print axioms GoncharovTensor.krs_span
#print axioms GoncharovTensor.krs_rational
#print axioms GoncharovTensor.krs_depth
