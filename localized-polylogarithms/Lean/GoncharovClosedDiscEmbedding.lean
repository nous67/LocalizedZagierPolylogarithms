import GoncharovClosedDiscAffine

/-!
# Functoriality of all specialization relations under field embeddings

An embedding extends to the rational parameter by keeping it fixed.
The endpoint specializations commute with this extension for every
correlator, including those that use arguments with poles. Induction on
the cut mod earlier relations then transports the defining relation space.
-/
noncomputable section
open scoped Polynomial TensorProduct Classical
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 3500

variable {F E : Type*} [Field F] [Field E] (e : F →+* E)

def embedRat : RatFunc F →+* RatFunc E :=
  RatFunc.mapRingHom (Polynomial.mapRingHom e)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ e.injective))

theorem embedRat_div (p q : F[X]) :
    embedRat e (algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q) =
      algebraMap E[X] (RatFunc E) (p.map e) / algebraMap E[X] (RatFunc E) (q.map e) :=
  RatFunc.map_apply_div (Polynomial.mapRingHom e)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ e.injective)) p q

theorem finite_embedRat (a : F) (f : RatFunc F) (hf : f ∈ finiteRing a) :
    embedRat e f ∈ finiteRing (e a) ∧
    res (finiteResidue (e a)) (embedRat e f) = e (res (finiteResidue a) f) := by
  have he (p : F[X]) : (p.map e).eval (e a) = e (p.eval a) := by
    rw [Polynomial.eval_map,Polynomial.eval₂_hom]
  have hq : f.denom.eval a ≠ 0 := (finiteRing_iff a f).mp hf
  have hs : res (finiteResidue a) (algebraMap F[X] (RatFunc F) f.denom) ≠ 0 := by
    rw [finiteResidue_poly]
    exact hq
  have ht : res (finiteResidue (e a)) (algebraMap E[X] (RatFunc E) (f.denom.map e)) ≠ 0 := by
    rw [finiteResidue_poly,he]
    exact (map_ne_zero_iff e e.injective).mpr hq
  rw [← RatFunc.num_div_denom f,embedRat_div]
  refine ⟨finiteRing_div _ (finiteRing_poly _ _) (finiteRing_poly _ _) ht, ?_⟩
  rw [finiteResidue_div _ (finiteRing_poly _ _) (finiteRing_poly _ _) ht,
    finiteResidue_div _ (finiteRing_poly _ _) (finiteRing_poly _ _) hs,
    finiteResidue_poly,finiteResidue_poly,finiteResidue_poly,finiteResidue_poly,
    he,he,map_div₀]

theorem atPoint_embedRat (a : F) (x : A (RatFunc F)) :
    atPoint (e a) (embedAffine (embedRat e) x) = embedAffine e (atPoint a x) :=
  sp_embedAffine _ _ _ _ (fun f hf => (finite_embedRat e a f hf).1)
    (fun f hf => (finite_embedRat e a f hf).2) x

theorem difference_embedRat (x : A (RatFunc F)) :
    difference E (embedAffine (embedRat e) x) = embedAffine e (difference F x) := by
  simp only [difference,LinearMap.sub_apply,map_sub,← atPoint_embedRat,map_one,map_zero]

theorem R_embed (n : ℕ) : R n F ≤ (R n E).comap (embedAffine e) := by
  induction n generalizing F E with
  | zero => rw [R]; exact bot_le
  | succ n ih =>
    rw [R,R]
    refine sup_le ((ih e).trans (Submodule.comap_mono le_sup_left)) ?_
    rintro _ ⟨x,hx,rfl⟩
    have hp := prim_map _ _ (Full.d_embedAffine (embedRat e)) _
      (embedAffine_weights _ _) (ih (embedRat e)) hx
    rw [Submodule.mem_comap,← difference_embedRat]
    exact diff_mem hp

theorem allRel_embed : allRel F ≤ (allRel E).comap (embedAffine e) := by
  apply iSup_le
  intro n
  exact (R_embed e n).trans (Submodule.comap_mono (R_le_all E n))

theorem embed_ker : W F ≤ LinearMap.ker
    ((bar E).comp ((embedAffine e).comp (Arel F).mkQ)) := by
  intro x hx
  rw [LinearMap.mem_ker,LinearMap.comp_apply,LinearMap.comp_apply]
  apply LinearMap.mem_ker.mp
  rw [bar_ker]
  exact allRel_embed e (show (Arel F).mkQ x ∈ allRel F from hx)

def embedFormal : Space (W F) →ₗ[ℚ] Space (W E) :=
  (W F).liftQ _ (embed_ker e)

theorem embedFormal_bar (x : A F) : embedFormal e (bar F x) = bar E (embedAffine e x) := by
  obtain ⟨u,rfl⟩ := (Arel F).mkQ_surjective x
  rfl

theorem embedFormal_cor (L : List F) :
    embedFormal e (cor (W F) L) = cor (W E) (L.map e) := by
  rw [← bar_cor,embedFormal_bar,embedAffine_cor,bar_cor]

variable [Infinite F] [Infinite E]

theorem embedFormal_poly (m : ℕ) (x : F) :
    embedFormal e ((formal F).poly m x) = (formal E).poly m (e x) := by
  change embedFormal e (-cor (W F) _) = -cor (W E) _
  rw [map_neg,embedFormal_cor,List.map_cons,List.map_append,List.map_replicate,
    List.map_cons,List.map_nil,map_one,map_zero]

abbrev embedFull := (embedFormal e).prodMap (Full.logEmbed e)

theorem embedFormal_cut (x : Space (W F)) :
    Full.descend _ (fullCompatible E) (embedFormal e x) =
    TensorProduct.map (embedFull e) (embedFull e) (Full.descend _ (fullCompatible F) x) := by
  have he : (embedFull e).comp (barFull F) = (barFull E).comp (Full.fullEmbedAffine e) := by
    apply LinearMap.ext
    rintro ⟨x,y⟩
    exact Prod.ext (embedFormal_bar e x) rfl
  obtain ⟨u,rfl⟩ := (W F).mkQ_surjective x
  rw [← bar_mkQ,embedFormal_bar,full_descend_bar (specializes E),
    full_descend_bar (specializes F),Full.d_embedAffine,TensorProduct.map_map,
    TensorProduct.map_map,he]

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms finite_embedRat
#print axioms atPoint_embedRat
#print axioms R_embed
#print axioms allRel_embed
#print axioms embedFormal_cor
#print axioms embedFormal_poly
#print axioms embedFormal_cut
