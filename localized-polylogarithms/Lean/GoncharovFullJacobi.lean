import GoncharovFullDescent

/-!
# The Lie identity for the full cyclic cut

For a general affine quotient, it suffices that the full cut descends.
Each bracket on the dual is the scalar sum over all cyclic splits, including
the two-letter pieces. In the double cut all terms then cancel by the
cyclic determinant identity.
-/
noncomputable section
open Finset CyclicSum
open scoped TensorProduct
namespace GoncharovCut.Presentation.Full
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 3200

variable {F : Type*} [Field F] (W : Submodule ℚ (Free F)) (ha : Arel F ≤ W)
    (d₁ : Space W →ₗ[ℚ] Square W) (hd : ∀ L, d₁ (cor W L) = cut W L)

def extend : V W →ₗ[ℚ] Square W := d₁.comp (LinearMap.fst ℚ _ _)

abbrev Br := dualBracket (extend W d₁)

def eval (a : Module.Dual ℚ (V W)) (L : List F) := a (fullCor W L)

include ha hd in
theorem bracket_eval (a b : Module.Dual ℚ (V W)) (L : List F) :
    eval W (Br W d₁ a b) L = part L (fun p q =>
      eval W a p * eval W b q - eval W a q * eval W b p) := by
  change TensorProduct.dualDistrib ℚ (V W) (V W) (a ⊗ₜ[ℚ] b) (d₁ (cor W L)) = _
  rw [hd,cut_eq,part_range]
  simp only [map_sum,wedge,map_sub,TensorProduct.dualDistrib_apply,eval]
  refine sum_congr rfl fun j _ => sum_subset ?_ ?_
  · intro r hr
    rw [mem_Icc] at hr
    rw [mem_range]
    omega
  · intro r hr hn
    rw [mem_range] at hr
    rw [mem_Icc] at hn
    by_cases h : r = 0
    · rw [fullCor_short W ha (first L j r) (by rw [first,List.length_take]; omega)]
      simp
    · rw [fullCor_short W ha (second L j r) (by
        rw [second,List.length_append,List.length_take,List.length_drop,List.length_rotate]
        omega)]
      simp

include ha hd in
private theorem det_cut (a b c : Module.Dual ℚ (V W)) (L U : List F) :
    part L (fun p q => determinant (eval W a) (eval W b) (eval W c) p q U) =
      eval W (Br W d₁ a b) L * eval W c U +
      eval W (Br W d₁ b c) L * eval W a U -
      eval W (Br W d₁ a c) L * eval W b U := by
  rw [bracket_eval W ha d₁ hd,bracket_eval W ha d₁ hd,bracket_eval W ha d₁ hd,
    ← part_mul,← part_mul,← part_mul,← part_add,← part_sub]
  rfl

include ha hd in
theorem jacobi_eval (a b c : Module.Dual ℚ (V W)) (L : List F) :
    eval W (Br W d₁ a (Br W d₁ b c)) L =
      eval W (Br W d₁ (Br W d₁ a b) c) L + eval W (Br W d₁ b (Br W d₁ a c)) L := by
  have cyc (f : Module.Dual ℚ (V W)) (U : List F) (j : ℕ) :
      eval W f (U.rotate j) = eval W f U := congrArg f (fullCor_rotate W ha U j)
  have h := CyclicSum.cancel L _ (determinant_alt _ _ _ (cyc a) (cyc b) (cyc c))
  symm
  apply sub_eq_zero.mp
  refine Eq.trans ?_ h
  rw [bracket_eval W ha d₁ hd,bracket_eval W ha d₁ hd,bracket_eval W ha d₁ hd,
    ← part_add,← part_sub,nest]
  apply congrArg (part L)
  funext U Z
  rw [det_cut W ha d₁ hd,det_cut W ha d₁ hd]
  ring

private theorem ext_brackets (a b : Module.Dual ℚ (V W))
    (ha : ∀ x : V W, a x = a (x.1,0)) (hb : ∀ x : V W, b x = b (x.1,0))
    (h : ∀ L, eval W a L = eval W b L) : a = b := by
  have h' : a.comp (LinearMap.inl ℚ (Space W) (G F)) =
      b.comp (LinearMap.inl ℚ (Space W) (G F)) := by
    apply quotient_ext
    intro L
    exact (ha (fullCor W L)).symm.trans ((h L).trans (hb (fullCor W L)))
  apply LinearMap.ext
  intro x
  exact (ha x).trans ((LinearMap.congr_fun h' x.1).trans (hb x).symm)

include ha hd in
theorem jacobi (a b c : Module.Dual ℚ (V W)) :
    Br W d₁ a (Br W d₁ b c) =
      Br W d₁ (Br W d₁ a b) c + Br W d₁ b (Br W d₁ a c) :=
  ext_brackets W _ _ (fun _ => rfl) (fun _ => rfl) (jacobi_eval W ha d₁ hd a b c)

include ha hd in
theorem antisymm (a b : Module.Dual ℚ (V W)) :
    Br W d₁ a b = -Br W d₁ b a := by
  refine ext_brackets W _ _ (fun _ => rfl) (fun _ => rfl) fun L => ?_
  change eval W (Br W d₁ a b) L = -eval W (Br W d₁ b a) L
  rw [bracket_eval W ha d₁ hd,bracket_eval W ha d₁ hd]
  simp only [part_range,← sum_neg_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

section
variable (F : Type*) [Field F]

theorem delta_jacobi (a b c : Module.Dual ℚ (V (Arel F))) :
    dualBracket (delta F) a (dualBracket (delta F) b c) =
      dualBracket (delta F) (dualBracket (delta F) a b) c +
      dualBracket (delta F) b (dualBracket (delta F) a c) :=
  jacobi (Arel F) le_rfl (d F) (d_cor F) a b c

theorem delta_antisymm (a b : Module.Dual ℚ (V (Arel F))) :
    dualBracket (delta F) a b = -dualBracket (delta F) b a :=
  antisymm (Arel F) le_rfl (d F) (d_cor F) a b

end
end GoncharovCut.Presentation.Full
#print axioms GoncharovCut.Presentation.Full.jacobi
#print axioms GoncharovCut.Presentation.Full.antisymm
#print axioms GoncharovCut.Presentation.Full.delta_jacobi
#print axioms GoncharovCut.Presentation.Full.delta_antisymm
