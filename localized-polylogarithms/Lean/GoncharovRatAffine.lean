import GoncharovRatAffineAct
import GoncharovRatSpec

/-! # Polynomial changes of variable at finite places

Compatibility of polynomial evaluation suffices for transportation of
the valuation ring, residue and affine specialization. This applies to
both coefficient isomorphisms and nonconstant affine substitutions. -/

noncomputable section
open scoped Polynomial Classical
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 2400000

section Transport
variable {K L : Type*} [Field K] [Field L] (e : K[X] ≃+* L[X]) (d : K ≃+* L)
    (x : K) (y : L) (he : ∀ p, (e p).eval y = d (p.eval x))

include he in
theorem finite_of_poly (f : RatFunc K) (hf : f ∈ finiteRing x) :
    (IsFractionRing.ringEquivOfRingEquiv e : RatFunc K ≃+* RatFunc L) f ∈ finiteRing y ∧
    res (finiteResidue y) ((IsFractionRing.ringEquivOfRingEquiv e :
      RatFunc K ≃+* RatFunc L) f) = d (res (finiteResidue x) f) := by
  have hq : f.denom.eval x ≠ 0 := (finiteRing_iff x f).mp hf
  have hs : res (finiteResidue x) (algebraMap K[X] (RatFunc K) f.denom) ≠ 0 := by
    rw [finiteResidue_poly]
    exact hq
  have ht : res (finiteResidue y) (algebraMap L[X] (RatFunc L) (e f.denom)) ≠ 0 := by
    rw [finiteResidue_poly,he]
    exact (map_ne_zero_iff d d.injective).mpr hq
  rw [← RatFunc.num_div_denom f, map_div₀,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  refine ⟨finiteRing_div y (finiteRing_poly _ _) (finiteRing_poly _ _) ht, ?_⟩
  rw [finiteResidue_div y (finiteRing_poly _ _) (finiteRing_poly _ _) ht,
    finiteResidue_div x (finiteRing_poly _ _) (finiteRing_poly _ _) hs,
    finiteResidue_poly, finiteResidue_poly, finiteResidue_poly, finiteResidue_poly,
    he, he, map_div₀]

include he in
theorem sp_of_poly (z : Space (Arel (RatFunc K))) :
    sp (finiteResidue y) (act (IsFractionRing.ringEquivOfRingEquiv e :
      RatFunc K ≃+* RatFunc L) z) = act d (sp (finiteResidue x) z) :=
  sp_act _ _ _ _ (fun f hf => (finite_of_poly e d x y he f hf).1)
    (fun f hf => (finite_of_poly e d x y he f hf).2) z

end Transport

section Affine
open Polynomial
variable {F : Type*} [Field F] (a b : F) (h : a ≠ b)

/-- X ↦ a+(b−a)X with polynomial inverse X ↦ (X−a)/(b−a). -/
def affinePoly (h : a ≠ b) : F[X] ≃+* F[X] :=
  RingEquiv.ofHomInv (compRingHom (Polynomial.C a + Polynomial.C (b-a) * X))
    (compRingHom (Polynomial.C ((b-a)⁻¹) * (X - Polynomial.C a)))
    (by
      apply RingHom.ext
      intro p
      change (p.comp _).comp _ = p
      rw [comp_assoc, add_comp, C_comp, mul_comp, C_comp, X_comp, ← mul_assoc,
        ← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr h.symm), map_one, one_mul,
        add_comm, sub_add_cancel, comp_X])
    (by
      apply RingHom.ext
      intro p
      change (p.comp _).comp _ = p
      rw [comp_assoc, mul_comp, C_comp, sub_comp, X_comp, C_comp, add_sub_cancel_left,
        ← mul_assoc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr h.symm), map_one,
        one_mul, comp_X])

def ρ (h : a ≠ b) : RatFunc F ≃+* RatFunc F :=
  IsFractionRing.ringEquivOfRingEquiv (affinePoly a b h)

theorem affinePoly_apply (p : F[X]) :
    affinePoly a b h p = p.comp (Polynomial.C a + Polynomial.C (b-a) * X) := rfl

theorem eval_affinePoly (p : F[X]) (x : F) :
    (affinePoly a b h p).eval x = p.eval (a+(b-a)*x) := by
  simp [affinePoly_apply]

theorem ρ_poly (p : F[X]) :
    ρ a b h (algebraMap F[X] (RatFunc F) p) =
      algebraMap F[X] (RatFunc F) (p.comp (Polynomial.C a + Polynomial.C (b-a) * X)) := by
  rw [ρ,IsFractionRing.ringEquivOfRingEquiv_algebraMap,affinePoly_apply]

@[simp] theorem ρ_C (c : F) : ρ a b h (RatFunc.C c) = RatFunc.C c := by
  rw [← RatFunc.algebraMap_C, ρ_poly, C_comp]

@[simp] theorem ρ_X :
    ρ a b h RatFunc.X = RatFunc.C a + RatFunc.C (b-a) * RatFunc.X := by
  rw [← RatFunc.algebraMap_X, ρ_poly, X_comp, map_add, map_mul, RatFunc.algebraMap_C,
    RatFunc.algebraMap_C]

end Affine
end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms finite_of_poly
#print axioms sp_of_poly
#print axioms ρ_X
