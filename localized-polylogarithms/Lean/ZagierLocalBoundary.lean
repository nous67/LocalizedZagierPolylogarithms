import ZagierBoundary
import ZagierLocalData

/-!
# Boundary tests from periods of cycles in a local region

Restrict the joint symbol group at the lower weight to the image of
formal sums supported in the region. Its boundary still takes values
in the original integral target, so the additive part of the split
extends to a test on that entire target.
-/
noncomputable section
open Finset NumberField Module PeriodCriterion
open scoped Classical TensorProduct
namespace ZagierIntegral
open ZagierLabels
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 3600

variable (F : Type) [Field F] [NumberField F] (v : Values F)

theorem split_local (η : ℝ) (j : ℕ) (hr : LocalRational F v η j) (R : B F v j →+ ℝ) :
    ∃ (g : D F v j →+ ℝ) (φ : Dual ℝ (Reg F j)), ∀ a : Args F, region F η a.val →
      R (s F v j a.val) = g (raw F v j a.val) + φ (v j a.val) := by
  let H := (supportGroup F η).map (realize F v j).toAddMonoidHom
  obtain ⟨b,hb⟩ := hr
  let d := (δ F v j).comp H.subtype
  let p := (π F v j).comp H.subtype
  have joint : ∀ y, d y = 0 → p y = 0 → y = 0 :=
    fun y hd hp => Subtype.ext (inj F v j y.val hd hp)
  have rat : ZagierSplit.RationalOn d p b := by
    intro y hy
    obtain ⟨z,hz,he⟩ := y.property
    change realize F v j z = y.val at he
    have hd : sumBoundary F v j z = 0 := by rw [sumBoundary_eq,he]; exact hy
    have h := hb z hz hd
    rw [sumPeriods_eq,he] at h
    exact h
  obtain ⟨g,φ,h⟩ := ZagierSplit.split d p b joint rat (R.comp H.subtype)
  refine ⟨g,φ,fun a ha => ?_⟩
  have hm : s F v j a.val ∈ H :=
    ⟨Finsupp.single a 1,supported_single F η a ha,realize_single F v j a⟩
  rw [← δ_symbol F v j a.val a.property,← π_symbol F v j a.val a.property]
  exact h ⟨_,hm⟩

variable (i : ℕ) {I X : Type} [Fintype I] {α : I → Type} [∀ l, Fintype (α l)]
    (pr : X → ∀ l, α l) (a : X → F)
    (ha : ∀ x, a x ≠ 0 ∧ a x ≠ 1)
    (hv : ∀ j, j ≤ i → ∀ x, v j (a x) = periods F (j+2) (a x))
    (hq : ∃ (c : Additive Fˣ) (u : ∀ l, α l → Additive Fˣ),
      ∀ x, logZ F (1-a x) = c + ∑ l, u l (pr x l))
    (hp : ∃ (c : Additive Fˣ) (u : ∀ l, α l → Additive Fˣ),
      ∀ x, logZ F (a x) = c + ∑ l, u l (pr x l))

include ha hv hq hp in
theorem boundary_rep_local (η : ℝ) (hl : ∀ x, region F η (a x))
    (hr : ∀ j, j < i → LocalRational F v η j)
    (j : ℕ) (hj : j ≤ i) (L : D F v j →+ ℝ) :
    Rep pr (coeffs F i a) (j+2) (fun x => L (raw F v j (a x))) := by
  induction j with
  | zero => exact initial F i pr a hq hp L
  | succ j ih =>
    obtain ⟨c,u,hu⟩ := hp
    let T : X → Additive Fˣ →+ ℝ := fun x =>
      AddMonoidHom.mk' (fun t => L (s F v j (a x) ⊗ₜ[ℤ] t))
        (fun y z => by simp only [TensorProduct.tmul_add,map_add])
    have ht (t : Additive Fˣ) : Rep pr (coeffs F i a) (j+2) (fun x => T x t) := by
      let R : B F v j →+ ℝ := AddMonoidHom.mk' (fun y => L (y ⊗ₜ[ℤ] t))
        (fun y z => by simp only [TensorProduct.add_tmul,map_add])
      obtain ⟨g,φ,e⟩ := split_local F v η j (hr j hj) R
      have eq (x : X) : R (s F v j (a x)) = g (raw F v j (a x)) + φ (v j (a x)) :=
        e ⟨_,ha x⟩ (hl x)
      change Rep _ _ _ (fun x => R (s F v j (a x)))
      simp_rw [eq]
      exact (ih (Nat.le_of_lt hj) g).add (lower_period F v i pr a hv j hj φ)
    change Rep pr _ (j+2+1) (fun x => T x (logZ F (a x)))
    simp_rw [hu]
    exact Rep.affine T ht c u

end ZagierIntegral
#print axioms ZagierIntegral.split_local
#print axioms ZagierIntegral.boundary_rep_local
