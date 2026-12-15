import GoncharovRatAffine

/-! # Reparametrizing two finite specializations

For a ≠ b the affine automorphism sends 0 to a and 1 to b in the
parameter. The statements concern the affine quotient, so no choice
of logarithmic uniformizer is involved. -/

noncomputable section
open scoped Polynomial Classical
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 2300000
variable {F : Type*} [Field F] (a b : F) (h : a ≠ b)

theorem ρ_finite_iff (t : F) (f : RatFunc F) :
    ρ a b h f ∈ finiteRing t ↔ f ∈ finiteRing (a+(b-a)*t) := by
  constructor
  · intro hf
    have he (p : F[X]) : ((affinePoly a b h).symm p).eval (a+(b-a)*t) =
        RingEquiv.refl F (p.eval t) := by
      rw [← eval_affinePoly a b h, RingEquiv.apply_symm_apply]
      rfl
    have H := (finite_of_poly (affinePoly a b h).symm (RingEquiv.refl F)
      t (a+(b-a)*t) he _ hf).1
    change (ρ a b h).symm (ρ a b h f) ∈ _ at H
    rwa [RingEquiv.symm_apply_apply] at H
  · intro hf
    exact (finite_of_poly (affinePoly a b h) (RingEquiv.refl F) (a+(b-a)*t) t
      (fun p => eval_affinePoly a b h p t) f hf).1

theorem ρ_res (t : F) (f : RatFunc F) :
    res (finiteResidue t) (ρ a b h f) = res (finiteResidue (a+(b-a)*t)) f := by
  by_cases hf : f ∈ finiteRing (a+(b-a)*t)
  · exact (finite_of_poly (affinePoly a b h) (RingEquiv.refl F) (a+(b-a)*t) t
      (fun p => eval_affinePoly a b h p t) f hf).2
  · rw [res, dif_neg (mt (ρ_finite_iff a b h t f).mp hf), res, dif_neg hf]

theorem sp_act_affine (t : F) (x : Space (Arel (RatFunc F))) :
    sp (finiteResidue t) (act (ρ a b h) x) = sp (finiteResidue (a+(b-a)*t)) x := by
  exact (sp_of_poly (affinePoly a b h) (RingEquiv.refl F) (a+(b-a)*t) t
    (fun p => eval_affinePoly a b h p t) x).trans (act_refl _)

theorem sp_act_zero (x : Space (Arel (RatFunc F))) :
    sp (finiteResidue (0:F)) (act (ρ a b h) x) = sp (finiteResidue a) x := by
  exact (sp_act_affine a b h 0 x).trans
    (congrArg (fun y : F => sp (finiteResidue y) x) (show a+(b-a)*0 = a by ring))

theorem sp_act_one (x : Space (Arel (RatFunc F))) :
    sp (finiteResidue (1:F)) (act (ρ a b h) x) = sp (finiteResidue b) x := by
  exact (sp_act_affine a b h 1 x).trans
    (congrArg (fun y : F => sp (finiteResidue y) x) (show a+(b-a)*1 = b by ring))

theorem word_affine_zero (w : List (RatFunc F)) :
    word (finiteResidue (0:F)) (w.map (ρ a b h)) = word (finiteResidue a) w := by
  simpa only [act_cor,sp_cor] using sp_act_zero a b h (cor _ w)

theorem word_affine_one (w : List (RatFunc F)) :
    word (finiteResidue (1:F)) (w.map (ρ a b h)) = word (finiteResidue b) w := by
  simpa only [act_cor,sp_cor] using sp_act_one a b h (cor _ w)

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms ρ_finite_iff
#print axioms ρ_res
#print axioms sp_act_affine
#print axioms sp_act_zero
#print axioms sp_act_one
#print axioms word_affine_zero
#print axioms word_affine_one
