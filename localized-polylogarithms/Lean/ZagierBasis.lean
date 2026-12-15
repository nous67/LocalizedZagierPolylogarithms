import Mathlib

/-!
# Extracting a regulator determinant from an additive image

Vanishing of the annihilator implies that the original image contains
a basis. Rationality of its coordinates relative to a reference basis
then gives the determinant ratio. Both statements include the case
of a zero-dimensional target.
-/

noncomputable section
open Module
namespace ZagierBasis

variable {G I : Type*} [AddCommGroup G] [Fintype I] [DecidableEq I]
    (p : G →+ (I → ℝ))
    (h : ∀ L : Module.Dual ℝ (I → ℝ), (∀ x, L (p x) = 0) → L = 0)

include h in
omit [DecidableEq I] in
theorem span_image : Submodule.span ℝ (Set.range p) = ⊤ := by
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  apply le_bot_iff.mp
  intro L hL
  change L = 0
  exact h L fun x =>
    (Submodule.mem_dualAnnihilator L).mp hL (p x) (Submodule.subset_span ⟨x,rfl⟩)

include h in
omit [DecidableEq I] in
theorem image_basis :
    ∃ (z : I → G) (B : Basis I ℝ (I → ℝ)), ∀ i, B i = p (z i) := by
  classical
  obtain ⟨κ,a,_,hs,hi⟩ := exists_linearIndependent' ℝ p
  rw [span_image p h] at hs
  let b := Basis.mk hi hs.ge
  haveI := Module.Finite.finite_basis b
  letI := Fintype.ofFinite κ
  let e : κ ≃ I := Fintype.equivOfCardEq
    ((finrank_eq_card_basis b).symm.trans (finrank_eq_card_basis (Pi.basisFun ℝ I)))
  refine ⟨a ∘ e.symm,b.reindex e,fun i => ?_⟩
  rw [Basis.reindex_apply]
  exact Basis.mk_apply hi hs.ge _

include h in
theorem independent :
    ∃ z : I → G, (Pi.basisFun ℝ I).det (fun i => p (z i)) ≠ 0 := by
  obtain ⟨z,B,hB⟩ := image_basis p h
  refine ⟨z,?_⟩
  rw [← funext hB]
  exact ((Pi.basisFun ℝ I).is_basis_iff_det.mp ⟨B.linearIndependent,B.span_eq⟩).ne_zero

/-- Rationality of the change-of-basis determinant uses only the selected columns. -/
theorem rational_det (b : Basis I ℝ (I → ℝ)) (v : I → I → ℝ)
    (hq : ∀ j i, ∃ q : ℚ, b.coord i (v j) = (q:ℝ)) :
    ∃ d : ℚ, b.det v = (d : ℝ) := by
  choose q hq' using hq
  let M : Matrix I I ℚ := Matrix.of (fun i j => q j i)
  refine ⟨M.det,?_⟩
  change b.det v = (Rat.castHom ℝ) M.det
  rw [Basis.det_apply,RingHom.map_det,RingHom.mapMatrix_apply]
  congr 1
  ext i j
  rw [Basis.toMatrix_apply,Matrix.map_apply]
  exact hq' j i

include h in
theorem compare (b : Basis I ℝ (I → ℝ))
    (hq : ∀ x i, ∃ q : ℚ, b.coord i (p x) = (q:ℝ)) :
    ∃ z : I → G, (Pi.basisFun ℝ I).det (fun i => p (z i)) ≠ 0 ∧
      ∃ a : ℚ, a ≠ 0 ∧ (Pi.basisFun ℝ I).det (fun i => b i) =
        (a:ℝ) * (Pi.basisFun ℝ I).det (fun i => p (z i)) := by
  obtain ⟨z,hz⟩ := independent p h
  let v := fun i => p (z i)
  let f := (Pi.basisFun ℝ I).det
  obtain ⟨d,hd⟩ := rational_det b v (fun j => hq (z j))
  have he : f v = (d:ℝ) * f b := by
    rw [mul_comm,← hd]
    exact congrArg (fun g : (I → ℝ) [⋀^I]→ₗ[ℝ] ℝ => g v) (f.eq_smul_basis_det b)
  have hn : (d:ℝ) ≠ 0 := by
    intro hh
    rw [hh,zero_mul] at he
    exact hz he
  refine ⟨z,hz,d⁻¹,inv_ne_zero (Rat.cast_ne_zero.mp hn),?_⟩
  change f b = (↑(d⁻¹) : ℝ) * f v
  rw [Rat.cast_inv,he,inv_mul_cancel_left₀ hn]

end ZagierBasis

#print axioms ZagierBasis.span_image
#print axioms ZagierBasis.image_basis
#print axioms ZagierBasis.independent
#print axioms ZagierBasis.rational_det
#print axioms ZagierBasis.compare
