import GoncharovHomology
import GoncharovZagierTransfer

/-!
# Exactness at the unstable edge

The given map kills stabilization and covers the primitive classes.
The period lower bound forces its entire image to be primitive and
its kernel to consist exactly of the stabilized classes. This gives a
canonical rational isomorphism without choosing homology representatives.
-/
noncomputable section
open scoped Classical
open Module PeriodCriterion GoncharovPeriod
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 480000
set_option synthInstance.maxSize 900
set_option maxRecDepth 4200

namespace GoncharovHomology
variable {D U V : Type} [AddCommGroup D] [Module ℚ D]
    [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]

/-- The spaces are forced to coincide in the common ambient space
when the covered subspace has at least the dimension of the source. -/
theorem exhaustion [Module.Finite ℚ U] [Module.Finite ℚ V]
    (g : V →ₗ[ℚ] D) (f : U →ₗ[ℚ] D) (hf : Function.Injective f)
    (hc : ∀ u, ∃ v, g v = f u) (hd : finrank ℚ V ≤ finrank ℚ U) :
    ∃ e : V ≃ₗ[ℚ] U, ∀ v, f (e v) = g v := by
  let t : U →ₗ[ℚ] LinearMap.range g := f.codRestrict _ hc
  have ht : Function.Injective t := fun _ _ h => hf (congrArg Subtype.val h)
  have hl := LinearMap.finrank_le_finrank_of_injective ht
  have hu := hl.antisymm (g.finrank_range_le.trans hd)
  have hv := (hd.trans hl).antisymm g.finrank_range_le
  have hs : Function.Surjective g.rangeRestrict := by
    rintro ⟨_,v,rfl⟩
    exact ⟨v,rfl⟩
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hv).mpr hs
  let a := t.linearEquivOfInjective ht hu
  let b := g.rangeRestrict.linearEquivOfInjective hi hv
  refine ⟨b.trans a.symm,fun v => ?_⟩
  exact congrArg Subtype.val (a.apply_symm_apply (b v))

end GoncharovHomology

namespace GoncharovCut.Presentation.Spec
open GoncharovHomology
variable (F : Type) [Field F] [NumberField F] (i : ℕ)
    (H : BorelYang F (i+2)) (T : HomologyComparison F (i+2))
    (p : Periods F) (hd : Det (primitiveCut F i) (p i))

include H hd in
theorem exists_edgeIso :
    ∃ e : Coker F (i+2) ≃ₗ[ℚ] ↥(LinearMap.ker (primitiveCut F i)),
      ∀ x, (e (GoncharovHomology.project F (i+2) x)).val.val = T.edge x := by
  obtain ⟨g,hg⟩ := descends F (i+2) T.edge T.kills
  obtain ⟨hV,hc⟩ := coker_bound F (i+2) H
  obtain ⟨hU,hp⟩ := Det.dimension _ _ hd
  letI := hV
  letI := hU
  let f := ((formal F).K (i+2)).subtype.comp (LinearMap.ker (primitiveCut F i)).subtype
  have hf : Function.Injective f := Subtype.val_injective.comp Subtype.val_injective
  have he (u : LinearMap.ker (primitiveCut F i)) : ∃ v, g v = f u := by
    obtain ⟨x,hx⟩ := T.covers u.val.val u.val.property.1 (LinearMap.mem_ker.mp u.property)
    exact ⟨GoncharovHomology.project F (i+2) x,(hg x).trans hx⟩
  obtain ⟨e,he'⟩ := exhaustion g f hf he (hc.trans hp.ge)
  exact ⟨e,fun x => (he' (GoncharovHomology.project F (i+2) x)).trans (hg x)⟩

def edgeIso : Coker F (i+2) ≃ₗ[ℚ] ↥(LinearMap.ker (primitiveCut F i)) :=
  (exists_edgeIso F i H T p hd).choose

theorem edgeIso_apply (x : Absolute F (i+2)) :
    (edgeIso F i H T p hd (GoncharovHomology.project F (i+2) x)).val.val = T.edge x :=
  (exists_edgeIso F i H T p hd).choose_spec x

theorem edgeIso_unique (e : Coker F (i+2) ≃ₗ[ℚ] ↥(LinearMap.ker (primitiveCut F i)))
    (he : ∀ x, (e (GoncharovHomology.project F (i+2) x)).val.val = T.edge x) :
    e = edgeIso F i H T p hd := by
  apply LinearEquiv.ext
  intro y
  obtain ⟨x,rfl⟩ := (LinearMap.range (stabilize F (i+2))).mkQ_surjective y
  exact Subtype.ext (Subtype.ext ((he x).trans (edgeIso_apply F i H T p hd x).symm))

include H hd
theorem edge_kernel :
    LinearMap.ker T.edge = LinearMap.range (stabilize F (i+2)) := by
  ext x
  rw [LinearMap.mem_ker,← edgeIso_apply F i H T p hd]
  constructor
  · intro hx
    apply (Submodule.Quotient.mk_eq_zero _).mp
    apply (edgeIso F i H T p hd).injective
    rw [map_zero]
    exact Subtype.ext (Subtype.ext hx)
  · rintro ⟨y,rfl⟩
    rw [project_stabilize,map_zero]
    rfl

theorem edge_image :
    LinearMap.range T.edge = (formal F).weights (i+2) ⊓ LinearMap.ker (fullCut F) := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    rw [← edgeIso_apply F i H T p hd]
    let z := edgeIso F i H T p hd (GoncharovHomology.project F (i+2) x)
    exact ⟨z.val.property.1,z.property⟩
  · rintro ⟨hy,hz⟩
    exact T.covers y hy (LinearMap.mem_ker.mp hz)

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms GoncharovHomology.exhaustion
#print axioms edgeIso
#print axioms edgeIso_apply
#print axioms edgeIso_unique
#print axioms edge_kernel
#print axioms edge_image
