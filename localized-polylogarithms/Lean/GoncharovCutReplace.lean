import GoncharovCutGrading
import GoncharovCutLift
import GoncharovCutDynkin

/-!
# Replacement of homogeneous leaves in a tree

Contracting against a fixed subtree leaves a vector in the span of the
correlators. Vanishing on trees with one more leaf therefore descends to
each branch. A leaf can be replaced by a projection fixing primitives
as soon as the tests with two homogeneous siblings detect primitivity.
-/

noncomputable section
open scoped TensorProduct
namespace GoncharovCut
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

variable {I F V : Type*} [Field F] [AddCommGroup V] [Module ℚ V]

private def fixRight (b : Module.Dual ℚ V) : V ⊗[ℚ] V →ₗ[ℚ] V :=
  (TensorProduct.rid ℚ V).toLinearMap.comp (TensorProduct.map LinearMap.id b)

private def fixLeft (a : Module.Dual ℚ V) : V ⊗[ℚ] V →ₗ[ℚ] V :=
  (TensorProduct.lid ℚ V).toLinearMap.comp (TensorProduct.map a LinearMap.id)

private theorem dual_apply_right (a b : Module.Dual ℚ V) (t : V ⊗[ℚ] V) :
    TensorProduct.dualDistrib ℚ V V (a ⊗ₜ[ℚ] b) t = a (fixRight b t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [fixRight, mul_comm]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

private theorem dual_apply_left (a b : Module.Dual ℚ V) (t : V ⊗[ℚ] V) :
    TensorProduct.dualDistrib ℚ V V (a ⊗ₜ[ℚ] b) t = b (fixLeft a t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [fixLeft]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

namespace Coalgebra
variable (B : Coalgebra F V)

theorem cor_mem_iSup (L : List F) : B.cor L ∈ ⨆ m, B.weights m := by
  cases L with
  | nil => rw [B.cor_nil]; exact Submodule.zero_mem _
  | cons x L => exact (le_iSup B.weights L.length) (B.cor_mem_weights rfl)

theorem map_d_mem (f : V ⊗[ℚ] V →ₗ[ℚ] V)
    (hf : ∀ x y, x ∈ ⨆ m, B.weights m → y ∈ ⨆ m, B.weights m →
      f (x ⊗ₜ[ℚ] y) ∈ ⨆ m, B.weights m)
    {z : V} (hz : z ∈ ⨆ m, B.weights m) : f (B.d z) ∈ ⨆ m, B.weights m := by
  suffices h : (⨆ m, B.weights m) ≤ (⨆ m, B.weights m).comap (f.comp B.d) from h hz
  apply iSup_le
  intro m
  apply Submodule.span_le.mpr
  rintro _ ⟨e,L,_,rfl⟩
  change f (B.d (B.cor (readList e L))) ∈ ⨆ m, B.weights m
  rw [B.split, map_sum]
  apply Submodule.sum_mem
  intro j _
  rw [map_sum]
  apply Submodule.sum_mem
  intro a _
  rw [map_sub]
  exact Submodule.sub_mem _
    (hf _ _ (B.cor_mem_iSup _) (B.cor_mem_iSup _))
    (hf _ _ (B.cor_mem_iSup _) (B.cor_mem_iSup _))

theorem contract_right (b : Module.Dual ℚ V) {z : V} (hz : z ∈ ⨆ m, B.weights m) :
    ∃ y ∈ ⨆ m, B.weights m, ∀ a, dualBracket B.d a b z = a y := by
  refine ⟨fixRight b (B.d z), B.map_d_mem _ ?_ hz, fun a => dual_apply_right a b _⟩
  intro x y hx _
  simpa [fixRight] using (⨆ m, B.weights m).smul_mem (b y) hx

theorem contract_left (a : Module.Dual ℚ V) {z : V} (hz : z ∈ ⨆ m, B.weights m) :
    ∃ y ∈ ⨆ m, B.weights m, ∀ b, dualBracket B.d a b z = b y := by
  refine ⟨fixLeft a (B.d z), B.map_d_mem _ ?_ hz, fun b => dual_apply_left a b _⟩
  intro x y _ hy
  simpa [fixLeft] using (⨆ m, B.weights m).smul_mem (a x) hy

variable (hi : iSupIndep B.weights) (wt : I → ℕ) (P : I → Module.End ℚ V)

private theorem relabel (t : Tree I (Module.Dual ℚ V)) :
    ∃ u : Tree I (Module.Dual ℚ V), u.size = t.size ∧ u.mass wt = t.mass wt ∧
      B.bracket (B.tests hi wt) u =
        B.bracket (fun i a => (a.comp (P i)).comp (B.pi hi (wt i))) t := by
  induction t with
  | leaf i a => exact ⟨.leaf i (a.comp (P i)), rfl, rfl, rfl⟩
  | node l r hl hr =>
    obtain ⟨l',hl',hlm,hle⟩ := hl
    obtain ⟨r',hr',hrm,hre⟩ := hr
    refine ⟨.node l' r', ?_, ?_, ?_⟩
    · rw [Tree.size, Tree.size, hl', hr']
    · rw [Tree.mass, Tree.mass, hlm, hrm]
    · rw [bracket, bracket, hle, hre]

variable (hfix : ∀ i z, z ∈ B.weights (wt i) → B.d z = 0 → P i z = z)
    (hsib : ∀ i (z : V), z ∈ ⨆ m, B.weights m →
      (∀ p q, wt p + wt q = wt i → ∀ a b,
        dualBracket B.d (B.tests hi wt p a) (B.tests hi wt q b) z = 0) →
      B.d (B.pi hi (wt i) z) = 0)
include hfix hsib

theorem replace_bracket (t : Tree I (Module.Dual ℚ V)) {z : V}
    (hz : z ∈ ⨆ m, B.weights m)
    (h : ∀ u : Tree I (Module.Dual ℚ V), u.size = t.size + 1 →
      u.mass wt = t.mass wt → B.bracket (B.tests hi wt) u z = 0) :
    B.bracket (B.tests hi wt) t z =
      B.bracket (fun i a => (a.comp (P i)).comp (B.pi hi (wt i))) t z := by
  induction t generalizing z with
  | leaf i a =>
    have hd : B.d (B.pi hi (wt i) z) = 0 := by
      apply hsib i z hz
      intro p q hpq b c
      exact h (.node (.leaf p b) (.leaf q c)) rfl hpq
    have hm : B.pi hi (wt i) z ∈ B.weights (wt i) := by
      rw [← B.pi_range hi]
      exact ⟨z, rfl⟩
    change a (B.pi hi (wt i) z) = a (P i (B.pi hi (wt i) z))
    rw [hfix i _ hm hd]
  | node l r hl hr =>
    let f := B.tests hi wt
    let g := fun i (a : Module.Dual ℚ V) => (a.comp (P i)).comp (B.pi hi (wt i))
    obtain ⟨y,hy,ey⟩ := B.contract_right (B.bracket f r) hz
    obtain ⟨w,hw,ew⟩ := B.contract_left (B.bracket g l) hz
    change dualBracket B.d (B.bracket f l) (B.bracket f r) z =
      dualBracket B.d (B.bracket g l) (B.bracket g r) z
    trans dualBracket B.d (B.bracket g l) (B.bracket f r) z
    · rw [ey, ey]
      apply hl hy
      intro u hu hum
      rw [← ey]
      apply h (.node u r)
      · rw [Tree.size, Tree.size, hu]; omega
      · rw [Tree.mass, Tree.mass, hum]
    · rw [ew, ew]
      apply hr hw
      intro u hu hum
      obtain ⟨l',hl',hlm,hle⟩ := B.relabel hi wt P l
      rw [← ew]
      change dualBracket B.d (B.bracket (fun i a => (a.comp (P i)).comp (B.pi hi (wt i))) l)
        (B.bracket (B.tests hi wt) u) z = 0
      rw [← hle]
      apply h (.node l' u)
      · rw [Tree.size, Tree.size, hl', hu]; omega
      · rw [Tree.mass, Tree.mass, hlm, hum]

theorem replace_leaves {n j : ℕ} (x : B.weights n)
    (hx : B.cut wt (B.tests hi wt) (B.weights n) n (j+1) x = 0)
    (t : Tree I (Module.Dual ℚ V)) (ht : t.size = j+1) (hm : t.mass wt = n) :
    B.bracket (B.tests hi wt) t x.val =
      B.bracket (fun i a => (a.comp (P i)).comp (B.pi hi (wt i))) t x.val := by
  apply B.replace_bracket hi wt P hfix hsib t ((le_iSup B.weights n) x.property)
  intro u hu hum
  exact congrFun hx ⟨u, hu.trans (congrArg (· + 1) ht), hum.trans hm⟩

omit hfix hsib in
theorem rightNorm_tree {A : Type*} (w : List (I × A)) (hw : w ≠ []) :
    ∃ t : Tree I A, t.size = w.length ∧ t.mass wt = (w.map (fun z => wt z.1)).sum ∧
      ∀ f : I → A → Module.Dual ℚ V, B.bracket f t = rightNorm (dualBracket B.d) f w := by
  induction w with
  | nil => contradiction
  | cons x w ih =>
    cases w with
    | nil => exact ⟨.leaf x.1 x.2, rfl, by simp [Tree.mass], fun f => rfl⟩
    | cons y w =>
      obtain ⟨t,ht,hm,he⟩ := ih (by simp)
      refine ⟨.node (.leaf x.1 x.2) t, ?_, ?_, ?_⟩
      · simp only [Tree.size, ht, List.length_cons, Nat.add_comm 1]
      · simp only [Tree.mass, hm, List.map_cons, List.sum_cons]
      · intro f
        rw [bracket, he]
        rfl

theorem replace_rightNorm {n j : ℕ} (x : B.weights n)
    (hx : B.cut wt (B.tests hi wt) (B.weights n) n (j+1) x = 0)
    (w : List (I × Module.Dual ℚ V)) (hw : w.length = j+1)
    (hm : (w.map (fun z => wt z.1)).sum = n) :
    rightNorm (dualBracket B.d) (B.tests hi wt) w x.val =
      rightNorm (dualBracket B.d)
        (fun i a => (a.comp (P i)).comp (B.pi hi (wt i))) w x.val := by
  obtain ⟨t,ht,htm,he⟩ := B.rightNorm_tree wt w (by rintro rfl; simp at hw)
  rw [← he, ← he]
  exact B.replace_leaves hi wt P hfix hsib x hx t (ht.trans hw) (htm.trans hm)

end Coalgebra
end GoncharovCut

#print axioms GoncharovCut.Coalgebra.replace_leaves
#print axioms GoncharovCut.Coalgebra.replace_rightNorm
