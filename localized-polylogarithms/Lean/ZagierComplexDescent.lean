import ZagierLiterature

/-!
# Descent through a separate complex of symbols

Only the boundary formulas on generators and the regulator on external
cycles are used. No map from the recursively defined joint images, rank
of a symbol image, or surjectivity on the external kernel is assumed.
Indices start at 0 for weight two.
-/
noncomputable section
open Module NumberField PeriodCriterion ZagierIntegral ZagierReference
open scoped Classical TensorProduct
namespace ZagierComplex
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 390000
set_option maxRecDepth 4900
variable (F : Type) [Field F] [NumberField F]

structure Tower where
  M : ℕ → Type
  Y : ℕ → Type
  K : ℕ → Type
  [madd : ∀ i, AddCommGroup (M i)]
  [yadd : ∀ i, AddCommGroup (Y i)]
  [kadd : ∀ i, AddCommGroup (K i)]
  [kmod : ∀ i, Module ℚ (K i)]
  d : ∀ i, M i →+ Y i
  sym : ∀ i : ℕ, Args F → M i
  botMap : (⋀[ℤ]^2 (Additive Fˣ)) →+ Y 0
  step : ∀ i, (M i ⊗[ℤ] Additive Fˣ) →+ Y (i+1)
  bottom : ∀ a, d 0 (sym 0 a) = botMap (bot F a.val)
  next : ∀ i a, d (i+1) (sym (i+1) a) = step i (sym i a ⊗ₜ[ℤ] logZ F a.val)
  k : ∀ i, Basis (Place F (i+2)) ℚ (K i)
  reg : ∀ i, K i →ₗ[ℚ] Reg F i
  independent : ∀ i, (basis F i).det (fun j => reg i (k i j)) ≠ 0
  ι : ∀ i, (d i).ker →+ K i
  inject : ∀ i, Function.Injective (ι i)

attribute [instance] Tower.madd Tower.yadd Tower.kadd Tower.kmod
variable (T : Tower F)

def total (i : ℕ) : FormalZ F →+ T.M i :=
  (Finsupp.linearCombination ℤ (T.sym i)).toAddMonoidHom

theorem single (i : ℕ) (a : Args F) :
    total F T i (Finsupp.single a 1) = T.sym i a := by
  simp [total,Finsupp.linearCombination_single]

/-- It suffices that the period calculation holds on sums that are cycles
in both complexes. This allows boundary corrections on arbitrary symbols. -/
def Agreement (i : ℕ) : Prop :=
  ∀ z : FormalZ F, sumBoundary F (globalValues F) i z = 0 →
    ∀ h : T.d i (total F T i z) = 0,
      T.reg i (T.ι i ⟨total F T i z,h⟩) =
        ((i+1).factorial:ℝ) • sumPeriods F (globalValues F) i z

theorem reg_injective (i : ℕ) : Function.Injective (T.reg i) := by
  have hi := ((basis F i).is_basis_iff_det (v:=fun j => T.reg i (T.k i j))).mpr
    (isUnit_iff_ne_zero.mpr (T.independent i))
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hz : ∑ j, (((T.k i).repr x j : ℚ) : ℝ) • T.reg i (T.k i j) = 0 := by
    rw [← (T.k i).sum_repr x] at hx
    simpa only [map_sum,map_smul,Rat.cast_smul_eq_qsmul] using hx
  apply (T.k i).repr.injective
  ext j
  simpa using Fintype.linearIndependent_iff.mp hi.1 _ hz j

def Compatible (i : ℕ) : Prop :=
  ∀ z : FormalZ F, sumBoundary F (globalValues F) i z = 0 → T.d i (total F T i z) = 0

theorem by_generators (i : ℕ) (b : D F (globalValues F) i →+ T.Y i)
    (hb : ∀ a : Args F, T.d i (T.sym i a) = b (raw F (globalValues F) i a.val)) :
    Compatible F T i := by
  intro z hz
  have he : T.d i (total F T i z) = b (sumBoundary F (globalValues F) i z) := by
    simp only [total,sumBoundary,LinearMap.toAddMonoidHom_coe,
      Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_zsmul,hb]
  rw [he,hz,map_zero]

theorem lift (i : ℕ) (h : Compatible F T i) (ha : Agreement F T i) :
    ∃ f : B F (globalValues F) i →+ T.M i,
      ∀ a : Args F, f (s F (globalValues F) i a.val) = T.sym i a := by
  let q := (realize F (globalValues F) i).toAddMonoidHom
  have hk : q.ker ≤ (total F T i).ker := by
    intro z hz
    change realize F (globalValues F) i z = 0 at hz
    have hd : sumBoundary F (globalValues F) i z = 0 := by
      rw [sumBoundary_eq,hz,map_zero]
    have hp : sumPeriods F (globalValues F) i z = 0 := by
      rw [sumPeriods_eq,hz,map_zero]
    have hv := ha z hd (h z hd)
    rw [hp,smul_zero] at hv
    have he := T.inject i (reg_injective F T i
      (hv.trans (by rw [map_zero,map_zero])))
    exact congrArg Subtype.val he
  obtain ⟨u,hu⟩ := (show Function.Surjective q from realize_surj F (globalValues F) i).hasRightInverse
  let f := q.liftOfRightInverse u hu ⟨total F T i,hk⟩
  refine ⟨f,fun a => ?_⟩
  have he : f (q (Finsupp.single a 1)) = total F T i (Finsupp.single a 1) :=
    q.liftOfRightInverse_comp_apply u hu ⟨total F T i,hk⟩ _
  simpa only [q,LinearMap.toAddMonoidHom_coe,realize_single,single] using he

theorem compatible (i : ℕ) (ha : ∀ j, j < i → Agreement F T j) : Compatible F T i := by
  induction i with
  | zero => exact by_generators F T 0 T.botMap T.bottom
  | succ i ih =>
    obtain ⟨f,hf⟩ := lift F T i (ih (fun j hj => ha j (by omega))) (ha i (by omega))
    let b := (T.step i).comp (TensorProduct.map f.toIntLinearMap
      (LinearMap.id : Additive Fˣ →ₗ[ℤ] Additive Fˣ)).toAddMonoidHom
    apply by_generators F T (i+1) b
    intro a
    rw [T.next]
    change _ = T.step i (TensorProduct.map f.toIntLinearMap
      (LinearMap.id : Additive Fˣ →ₗ[ℤ] Additive Fˣ)
      (s F (globalValues F) i a.val ⊗ₜ[ℤ] logZ F a.val))
    rw [TensorProduct.map_tmul,LinearMap.id_apply]
    exact congrArg (fun y => T.step i (y ⊗ₜ[ℤ] logZ F a.val)) (hf a).symm

end ZagierComplex
#print axioms ZagierComplex.compatible
#print axioms ZagierComplex.lift
