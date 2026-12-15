import GoncharovArchBasic

/-!
# Approximation at all infinite places

An integral basis of the field maps to a real basis of the mixed space.
Rational approximation of the basis coordinates is therefore sufficient,
including when real and nonreal embeddings occur together.
-/
noncomputable section
open scoped Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
namespace GoncharovArch

variable (F : Type) [Field F] [NumberField F]

theorem dense_mixed : DenseRange (mixedEmbedding F) := by
  let I := Module.Free.ChooseBasisIndex ℤ (𝓞 F)
  let e := (mixedEmbedding.latticeBasis F).equivFun
  let q : (I → ℚ) → (I → ℝ) := fun x i => x i
  have hq : DenseRange q :=
    DenseRange.piMap (X := fun _ : I => ℚ) (Y := fun _ : I => ℝ)
      (f := fun _ => (↑)) (fun _ => Rat.denseRange_cast)
  intro z
  have h := mem_closure_image e.symm.toContinuousLinearEquiv.continuous.continuousAt (hq (e z))
  change e.symm (e z) ∈ closure (e.symm '' Set.range q) at h
  rw [e.symm_apply_apply] at h
  refine closure_mono ?_ h
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  obtain ⟨a,rfl⟩ := (integralBasis F).equivFun.surjective x
  refine ⟨a,?_⟩
  apply e.injective
  rw [e.apply_symm_apply]
  funext i
  exact mixedEmbedding.latticeBasis_repr_apply F a i

omit [NumberField F] in
def unpack (z : mixedSpace F) : Ambient F := fun σ =>
  if h : σ.IsReal then (z.1 ⟨σ,h⟩ : ℂ) else z.2 ⟨σ,not_isReal_iff_isComplex.mp h⟩

omit [NumberField F] in
theorem continuous_unpack : Continuous (unpack F) := by
  apply continuous_pi
  intro σ
  unfold unpack
  split_ifs <;> fun_prop

omit [NumberField F] in
theorem unpack_mixed (x : F) : unpack F (mixedEmbedding F x) = emb F x := by
  funext σ
  unfold unpack emb
  split_ifs
  · rw [mixedEmbedding_apply_isReal,embedding_of_isReal_apply]
  · rw [mixedEmbedding_apply_isComplex]

theorem dense (p : Ambient F) (hr : ∀ σ, σ.IsReal → (p σ).im = 0) :
    p ∈ closure (Set.range (emb F)) := by
  let z : mixedSpace F := (fun σ => (p σ.val).re, fun σ => p σ.val)
  have he : unpack F z = p := by
    funext σ
    unfold unpack
    split_ifs with h
    · exact Complex.ext rfl (hr σ h).symm
    · rfl
  have h := mem_closure_image (continuous_unpack F).continuousAt (dense_mixed F z)
  rw [he] at h
  refine closure_mono ?_ h
  rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
  exact ⟨a,(unpack_mixed F a).symm⟩

end GoncharovArch
#print axioms GoncharovArch.dense_mixed
#print axioms GoncharovArch.dense
