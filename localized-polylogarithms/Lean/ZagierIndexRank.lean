import ZagierConclusion

/-!
# Additive rank of the regulator image

An injective additive map spanning a rational vector space becomes a
linear equivalence after tensoring with the rationals. This applies both
to the primitive group and to its image in a regulator diagram.
-/
noncomputable section
open Module NumberField PeriodCriterion ZagierIntegral ZagierReference
open scoped Classical TensorProduct
namespace Zagier
set_option maxHeartbeats 5900000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 600
set_option maxRecDepth 4200

open ZagierLocalization in
def rationalEquiv {A K : Type*} [AddCommGroup A] [AddCommGroup K] [Module ℚ K]
    (f : A →+ K) (hi : Function.Injective f)
    (hs : Submodule.span ℚ (Set.range f) = ⊤) :
    (ℚ ⊗[ℤ] A) ≃ₗ[ℚ] K := by
  refine LinearEquiv.ofBijective (period f) ⟨?_,?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨n,a,hn,he⟩ := clear x
    have h := congrArg (period f) he
    rw [map_zsmul,hx,smul_zero,period_one] at h
    have ha := hi (h.symm.trans (map_zero f).symm)
    rw [ha,TensorProduct.tmul_zero] at he
    exact (zsmul_zero hn x).mp he
  · apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact ⟨(1 : ℚ) ⊗ₜ[ℤ] a,period_one f a⟩

variable (F : Type) [Field F] [NumberField F] (i : ℕ) (R : Diagram F i)
    (earlier : ∀ j, j < i → Nonempty (Diagram F j))

def Diagram.imageEquiv : (ℚ ⊗[ℤ] ↥R.ψ.range) ≃ₗ[ℚ] R.K := by
  apply rationalEquiv R.ψ.range.subtype (fun _ _ h => Subtype.ext h)
  apply top_unique
  rw [← primitive_span F i R earlier]
  apply Submodule.span_mono
  rintro _ ⟨x,rfl⟩
  exact ⟨⟨R.ψ x,x,rfl⟩,rfl⟩

def Diagram.primitiveEquiv : (ℚ ⊗[ℤ] ↥(Primitives F (globalValues F) i)) ≃ₗ[ℚ] R.K :=
  rationalEquiv R.ψ (R.injective F i) (primitive_span F i R earlier)

include earlier in
theorem image_rank :
    finrank ℚ (ℚ ⊗[ℤ] ↥R.ψ.range) =
      if Even (i+2) then InfinitePlace.nrComplexPlaces F
      else InfinitePlace.nrRealPlaces F + InfinitePlace.nrComplexPlaces F := by
  rw [(R.imageEquiv F i earlier).finrank_eq, finrank_eq_card_basis R.k, card_places]

include R earlier in
theorem primitive_additive_rank :
    finrank ℚ (ℚ ⊗[ℤ] ↥(Primitives F (globalValues F) i)) =
      if Even (i+2) then InfinitePlace.nrComplexPlaces F
      else InfinitePlace.nrRealPlaces F + InfinitePlace.nrComplexPlaces F := by
  rw [(R.primitiveEquiv F i earlier).finrank_eq, finrank_eq_card_basis R.k, card_places]

end Zagier
#print axioms Zagier.rationalEquiv
#print axioms Zagier.Diagram.imageEquiv
#print axioms Zagier.Diagram.primitiveEquiv
#print axioms Zagier.image_rank
#print axioms Zagier.primitive_additive_rank
