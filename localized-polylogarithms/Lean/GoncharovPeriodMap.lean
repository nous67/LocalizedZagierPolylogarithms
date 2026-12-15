import GoncharovPeriod
import GoncharovCutNumberField
import GoncharovKoszulSplit

/-! # Iterated real period coordinates of the classical subspaces

Weight m+2 is indexed by m. The first factor is the scalar extension
of the actual kernel for the truncated cobracket. The step extracts a
weight-one slot. We append it after the existing slots. The map called
base includes the minus sign of the weight-two boundary. -/
noncomputable section
open scoped Classical TensorProduct
open DirectSymbol GoncharovCut GoncharovTensor TensorProduct
namespace GoncharovPeriod
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 420000
set_option synthInstance.maxSize 700
set_option maxRecDepth 3600

section Tail
variable (E D : Type*) [AddCommGroup E] [Module ℝ E] [AddCommGroup D] [Module ℝ D]

def separate (r : ℕ) : TensorPower ℝ (r+1) D ≃ₗ[ℝ] D ⊗[ℝ] TensorPower ℝ r D :=
  (TensorPower.mulEquiv (n := r) (m := 1)).symm.trans
    ((TensorProduct.congr (LinearEquiv.refl ℝ (TensorPower ℝ r D))
      (PiTensorProduct.subsingletonEquiv (R := ℝ) (M := D) (0 : Fin 1))).trans
      (TensorProduct.comm ℝ _ _))

def append (r : ℕ) : D ⊗[ℝ] TensorPower ℝ r D ≃ₗ[ℝ] TensorPower ℝ (r+1) D :=
  (separate D r).symm

def join (r : ℕ) :
    (E ⊗[ℝ] D) ⊗[ℝ] TensorPower ℝ r D ≃ₗ[ℝ] E ⊗[ℝ] TensorPower ℝ (r+1) D :=
  (TensorProduct.assoc ℝ _ _ _).trans
    (TensorProduct.congr (LinearEquiv.refl ℝ E) (append D r))

variable {E D}
theorem split_append (r : ℕ) (z : D ⊗[ℝ] TensorPower ℝ r D) :
    GoncharovKoszul.split r (append D r z) = z :=
  (separate D r).apply_symm_apply z

theorem append_pure (r : ℕ) (p : D) :
    append D r (p ⊗ₜ[ℝ] DirectSymbol.pure r p) = DirectSymbol.pure (r+1) p :=
  (separate D r).symm_apply_eq.mpr (GoncharovKoszul.split_pure r p).symm

theorem join_tmul (r : ℕ) (a : E) (p : D) (w : TensorPower ℝ r D) :
    join E D r ((a ⊗ₜ[ℝ] p) ⊗ₜ[ℝ] w) = a ⊗ₜ[ℝ] append D r (p ⊗ₜ[ℝ] w) := rfl

theorem join_pure (r : ℕ) (a : E) (p : D) :
    join E D r ((a ⊗ₜ[ℝ] p) ⊗ₜ[ℝ] DirectSymbol.pure r p) =
      a ⊗ₜ[ℝ] DirectSymbol.pure (r+1) p := by
  rw [join_tmul, append_pure]

end Tail

variable {F V : Type} [Field F] [AddCommGroup V] [Module ℚ V]

abbrev U (B : Coalgebra F V) (m : ℕ) := ℝ ⊗[ℚ] ↥(B.K (m+2))

structure Data (B : Coalgebra F V) where
  base : U B 0 →ₗ[ℝ] ⋀[ℝ]^2 (RealLog F)
  step : ∀ m : ℕ, U B (m+1) →ₗ[ℝ] U B m ⊗[ℝ] RealLog F
  period : ∀ m : ℕ, U B m →ₗ[ℝ] (PeriodCriterion.Place F (m+2) → ℝ)

namespace Data
variable {B : Coalgebra F V} (S : Data B) (i : ℕ)

def unpack (B : Coalgebra F V) (i : ℕ) :
    (ℝ ⊗[ℚ] B.Letters i) ≃ₗ[ℝ] ∀ m : Fin (i+1), U B m.val :=
  TensorProduct.piRight ℚ ℝ ℝ (fun m : Fin (i+1) => ↥(B.K (m.val+2)))

def component (B : Coalgebra F V) (i m : ℕ) :
    (ℝ ⊗[ℚ] B.Letters i) →ₗ[ℝ] U B m :=
  if hm : m < i+1 then
    (LinearMap.proj (R := ℝ) (φ := fun j : Fin (i+1) => U B j.val)
      ⟨m,hm⟩).comp (unpack B i).toLinearMap
  else 0

def T : ∀ m r : ℕ, (ℝ ⊗[ℚ] B.Letters i) →ₗ[ℝ]
    U B m ⊗[ℝ] TensorPower ℝ r (RealLog F)
  | m, 0 => ((TensorProduct.mk ℝ (U B m) (TensorPower ℝ 0 (RealLog F))).flip
      (DirectSymbol.pure 0 (0 : RealLog F))).comp (component B i m)
  | m, r+1 => (join (U B m) (RealLog F) r).toLinearMap.comp
      (((S.step m).rTensor (TensorPower ℝ r (RealLog F))).comp (T (m+1) r))

theorem T_zero (m : ℕ) (hm : m < i+1) (y : B.Letters i) :
    S.T i m 0 ((1:ℝ) ⊗ₜ[ℚ] y) =
      ((1:ℝ) ⊗ₜ[ℚ] y ⟨m,hm⟩) ⊗ₜ[ℝ] DirectSymbol.pure 0 (0 : RealLog F) := by
  rw [T, component, dif_pos hm]
  rfl

theorem T_succ (m r : ℕ) (y : ℝ ⊗[ℚ] B.Letters i) :
    S.T i m (r+1) y = join (U B m) (RealLog F) r
      ((S.step m).rTensor (TensorPower ℝ r (RealLog F)) (S.T i (m+1) r y)) := by
  rw [T]
  rfl

theorem T_oversize (m r : ℕ) (h : i < m+r) (y : ℝ ⊗[ℚ] B.Letters i) :
    S.T i m r y = 0 := by
  induction r generalizing m with
  | zero =>
    rw [T, component, dif_neg (by omega), LinearMap.comp_apply, LinearMap.zero_apply, map_zero]
  | succ r ih => rw [T_succ, ih (m+1) (by omega), map_zero, map_zero]

variable [NumberField F]

def tails (r : Deg i) : PeriodCriterion.Index F i →
    (ℝ ⊗[ℚ] B.Letters i) →ₗ[ℝ] TensorPower ℝ r.val (RealLog F)
  | .inl none => 0
  | .inl (some ⟨m,σ⟩) =>
      (LinearMap.proj (R := ℝ) (φ := fun _ : PeriodCriterion.Place F (m.val+2) =>
        TensorPower ℝ r.val (RealLog F)) σ).comp
        ((read (S.period m.val) _).comp (S.T i m.val r.val))
  | .inr σ =>
      (LinearMap.proj (R := ℝ) (φ := fun _ : PeriodCriterion.Place F (i+2) =>
        TensorPower ℝ r.val (RealLog F)) σ).comp
        ((read (S.period i) _).comp (S.T i i r.val))

def A : (ℝ ⊗[ℚ] B.Letters i) →ₗ[ℝ] Target F i :=
  LinearMap.prod
    (LinearMap.pi fun r : Deg i =>
      if 2 ≤ r.val then
        (S.base.rTensor (TensorPower ℝ (r.val-2) (RealLog F))).comp (S.T i 0 (r.val-2))
      else 0)
    (LinearMap.pi fun j : PeriodCriterion.Index F i =>
      LinearMap.pi fun r : Deg i => S.tails i r j)

variable (y : ℝ ⊗[ℚ] B.Letters i)

theorem A_bottom (r : Deg i) : (S.A i y).1 r =
    if 2 ≤ r.val then S.base.rTensor _ (S.T i 0 (r.val-2) y) else 0 := by
  change (if 2 ≤ r.val then (S.base.rTensor (TensorPower ℝ (r.val-2) (RealLog F))).comp
    (S.T i 0 (r.val-2)) else 0) y = _
  split <;> rfl

theorem A_base (r : Deg i) : (S.A i y).2 (GoncharovTensor.base F i) r = 0 := rfl

theorem A_lower (m : Fin i) (σ : PeriodCriterion.Place F (m.val+2)) (r : Deg i) :
    (S.A i y).2 (.inl (some ⟨m,σ⟩)) r =
      read (S.period m.val) _ (S.T i m.val r.val y) σ := rfl

theorem A_upper (σ : PeriodCriterion.Place F (i+2)) (r : Deg i) :
    (S.A i y).2 (.inr σ) r =
      read (S.period i) _ (S.T i i r.val y) σ := rfl

end Data
end GoncharovPeriod
#print axioms GoncharovPeriod.Data.T_zero
#print axioms GoncharovPeriod.Data.A
