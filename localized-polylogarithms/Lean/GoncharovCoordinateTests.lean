import GoncharovKoszulExact
import GoncharovTensorMembership

/-! # Local tests for membership in the simultaneous tensor coordinates

Adjacent swaps test symmetry in each tensor tail. An active exterior
block with a nonempty tail also has a single wedge test. No equations
are imposed on active degree-zero tensors or the weight-two exterior
block. All inactive coordinates must vanish. -/

noncomputable section
open scoped TensorProduct
open DirectSymbol GoncharovKoszul Finset
namespace GoncharovTensor
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 360000

section Symmetry
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}

/-- Acting by precomposition on the family of tensor factors. -/
def tailPerm (V : Type*) [AddCommGroup V] [Module ℝ V] (σ : Equiv.Perm (Fin k)) :
    TensorPower ℝ k V →ₗ[ℝ] TensorPower ℝ k V :=
  (PiTensorProduct.reindex ℝ (fun _ : Fin k => V) σ.symm).toLinearMap

theorem tailPerm_apply (σ : Equiv.Perm (Fin k)) (v : Fin k → V) :
    tailPerm V σ (PiTensorProduct.tprod ℝ (s := fun _ : Fin k => V) v) =
      PiTensorProduct.tprod ℝ (s := fun _ : Fin k => V) (v ∘ σ) := by
  rw [tailPerm, LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod]
  rfl

theorem tailPerm_sum_mem (z : TensorPower ℝ k V) :
    (∑ σ : Equiv.Perm (Fin k), tailPerm V σ z) ∈
      Submodule.span ℝ (Set.range (DirectSymbol.pure k (V := V))) := by
  induction z using PiTensorProduct.induction_on with
  | add a b ha hb =>
    simp only [map_add, sum_add_distrib]
    exact Submodule.add_mem _ ha hb
  | smul_tprod c f =>
    simp only [map_smul, ← Finset.smul_sum, tailPerm_apply]
    apply Submodule.smul_mem
    have h := byImage_mem (V := V) (Z := TensorPower ℝ k V) (k := k)
      (PiTensorProduct.tprod ℝ (s := fun _ : Fin k => V)) f
      (Submodule.span ℝ (Set.range (DirectSymbol.pure k (V := V))))
      (fun p => Submodule.subset_span ⟨p,rfl⟩) univ
    rw [byImage_univ] at h
    exact h

theorem pure_iff_fixed (z : TensorPower ℝ k V) :
    z ∈ Submodule.span ℝ (Set.range (DirectSymbol.pure k (V := V))) ↔
      ∀ σ : Equiv.Perm (Fin k), tailPerm V σ z = z := by
  constructor
  · intro hz σ
    induction hz using Submodule.span_induction with
    | zero => exact map_zero _
    | add a b _ _ ha hb => rw [map_add, ha, hb]
    | smul a x _ hx => rw [map_smul, hx]
    | mem x hx =>
      obtain ⟨p,rfl⟩ := hx
      exact tailPerm_apply σ (fun _ => p)
  · intro hz
    have h := tailPerm_sum_mem z
    simp only [hz, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ] at h
    exact ((Submodule.span ℝ (Set.range (DirectSymbol.pure k (V := V)))).smul_mem_iff
      (by positivity)).mp h

theorem tailPerm_mul (σ τ : Equiv.Perm (Fin k)) (z : TensorPower ℝ k V) :
    tailPerm V (σ * τ) z = tailPerm V τ (tailPerm V σ z) := by
  induction z using PiTensorProduct.induction_on with
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | smul_tprod c f =>
    rw [map_smul, map_smul, map_smul, tailPerm_apply, tailPerm_apply, tailPerm_apply]
    rfl

theorem tailPerm_one (z : TensorPower ℝ k V) : tailPerm V 1 z = z := by
  induction z using PiTensorProduct.induction_on with
  | add a b ha hb => rw [map_add, ha, hb]
  | smul_tprod c f => rw [map_smul, tailPerm_apply]; rfl

theorem pure_iff_adjacent (z : TensorPower ℝ (k+1) V) :
    z ∈ Submodule.span ℝ (Set.range (DirectSymbol.pure (k+1) (V := V))) ↔
      ∀ i : Fin k, tailPerm V (Equiv.swap i.castSucc i.succ) z = z := by
  rw [pure_iff_fixed]
  refine ⟨fun hz _ => hz _, fun hz σ => ?_⟩
  have hs : σ ∈ Submonoid.closure
      (Set.range fun i : Fin k => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    exact Submonoid.mem_top _
  induction hs using Submonoid.closure_induction with
  | mem π hπ => obtain ⟨i,rfl⟩ := hπ; exact hz i
  | one => exact tailPerm_one _
  | mul π ρ _ _ hπ hρ => rw [tailPerm_mul, hπ, hρ]

def TailTest : ∀ {r : ℕ}, TensorPower ℝ r V → Prop
  | 0, _ => True
  | r+1, z => ∀ i : Fin r, tailPerm V (Equiv.swap i.castSucc i.succ) z = z

def BottomTest : ∀ {r : ℕ}, Bottom V r → Prop
  | 0, _ => True
  | r+1, z => (∀ i : Fin r, perm V (Equiv.swap i.castSucc i.succ) z = z) ∧
       boundary V r z = 0

theorem tail_test_iff (z : TensorPower ℝ k V) : TailTest z ↔
    z ∈ Submodule.span ℝ (Set.range (DirectSymbol.pure k (V := V))) := by
  cases k with
  | zero =>
    rw [pure_iff_fixed]
    refine ⟨fun _ σ => ?_, fun _ => trivial⟩
    rw [Subsingleton.elim σ 1, tailPerm_one]
  | succ r => exact (pure_iff_adjacent z).symm

theorem bottom_test_iff (z : Bottom V k) : BottomTest z ↔ z ∈ B V k := by
  cases k with
  | zero => rw [B_zero]; exact iff_of_true trivial Submodule.mem_top
  | succ r => exact (B_iff z).symm

end Symmetry

variable (F : Type) [Field F] [NumberField F] (i : ℕ)

structure LocalTests (v : Target F i) : Prop where
  bottom_test (r : Deg i) (h : 2 ≤ r.val) : BottomTest (v.1 r)
  bottom_zero (r : Deg i) (h : r.val < 2) : v.1 r = 0
  tail_test (j : PeriodCriterion.Index F i) (r : Deg i)
      (hj : j ≠ base F i) (hw : weight F i j + r.val ≤ i+2) : TailTest (v.2 j r)
  tail_zero (j : PeriodCriterion.Index F i) (r : Deg i)
      (h : ¬(j ≠ base F i ∧ weight F i j + r.val ≤ i+2)) : v.2 j r = 0

omit [NumberField F] in
theorem local_iff (v : Target F i) : LocalTests F i v ↔ Components F i v := by
  constructor
  · intro h
    exact ⟨fun r hr => (bottom_test_iff _).mp (h.bottom_test r hr), h.bottom_zero,
      fun j r hj hr => (tail_test_iff _).mp (h.tail_test j r hj hr), h.tail_zero⟩
  · intro h
    exact ⟨fun r hr => (bottom_test_iff _).mpr (h.bottom_mem r hr), h.bottom_zero,
      fun j r hj hr => (tail_test_iff _).mpr (h.tail_mem j r hj hr), h.tail_zero⟩

theorem mem_space_iff_local (v : Target F i) : v ∈ space F i ↔ LocalTests F i v :=
  (mem_space_iff F i v).trans (local_iff F i v).symm

theorem range_le_space_iff_local {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : V →ₗ[ℝ] Target F i) :
    LinearMap.range A ≤ space F i ↔ ∀ x, LocalTests F i (A x) := by
  simp only [local_iff, range_le_space_iff]

theorem range_le_space_tmul_iff_local {M : Type*} [AddCommGroup M] [Module ℚ M]
    (A : (ℝ ⊗[ℚ] M) →ₗ[ℝ] Target F i) :
    LinearMap.range A ≤ space F i ↔ ∀ x : M, LocalTests F i (A ((1:ℝ) ⊗ₜ[ℚ] x)) := by
  simp only [local_iff, range_le_space_tmul_iff]

end GoncharovTensor
#print axioms GoncharovTensor.pure_iff_adjacent
#print axioms GoncharovTensor.local_iff
#print axioms GoncharovTensor.mem_space_iff_local
#print axioms GoncharovTensor.range_le_space_iff_local
#print axioms GoncharovTensor.range_le_space_tmul_iff_local
