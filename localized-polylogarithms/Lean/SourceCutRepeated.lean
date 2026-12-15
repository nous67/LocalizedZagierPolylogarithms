import SourceCut
import GoncharovFullSymbol

/-!
# Repeated words and the source signs

The distinct-vertex formula determines the source map. With the
correlator comparison in every length, injectivity now gives that same
formula for repeated vertices. In particular the classical words with
repeated zeros need no extra source formula. The weight-two identity
here is for the full antisymmetric tensor, before any projection to
the Bloch complex.
-/
noncomputable section
open NumberField
open scoped Classical TensorProduct
open GoncharovCut.Presentation GoncharovCut.Presentation.Spec

namespace SourceCut
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000

variable (F : Type) [Field F] [NumberField F]
    {C : Type} [AddCommGroup C] [Module ℚ C]
    (s : ℚ) (hs : s ≠ 0) (c : List F → C)
    (ρ : C ≃ₗ[ℚ] Full.V (W F)) (δ : C →ₗ[ℚ] C ⊗[ℚ] C)
    (hr : ∀ L, 2 ≤ L.length → ρ (c L) = Full.fullCor (W F) L)
    (hspan : Submodule.span ℚ {x : C | ∃ L : List F, 2 ≤ L.length ∧ L.Nodup ∧ c L = x} = ⊤)
    (hd : ∀ L, 2 ≤ L.length → L.Nodup → δ (c L) = normalized s c L)

include hs hr hspan hd

theorem map_source (L : List F) (hL : 2 ≤ L.length) :
    TensorProduct.congr ρ ρ (δ (c L)) = s • Full.cut (W F) L := by
  have h := transport_distinct F s hs c ρ δ hr hspan hd (c L)
  rw [hr L hL,Full.fullCor,fullCut,Full.descend_cor] at h
  rw [h,smul_inv_smul₀ hs]

theorem extend_distinct (L : List F) (hL : 2 ≤ L.length) :
    δ (c L) = normalized s c L := by
  apply (TensorProduct.congr ρ ρ).injective
  rw [map_source F s hs c ρ δ hr hspan hd L hL,map_normalized F s c ρ hr]

omit hs hr [Field F] [NumberField F] in
theorem source_skew (x : C) :
    TensorProduct.comm ℚ C C (δ x) = -δ x := by
  have h : (TensorProduct.comm ℚ C C).toLinearMap.comp δ = -δ := by
    apply LinearMap.ext_on hspan
    rintro _ ⟨L,hL,hn,rfl⟩
    change TensorProduct.comm ℚ C C (δ (c L)) = -δ (c L)
    rw [hd L hL hn,normalized_skew]
  exact LinearMap.congr_fun h x

theorem weight_one (x y : F) : δ (c [x,y]) = 0 := by
  rw [extend_distinct F s hs c ρ δ hr hspan hd _ (by simp),normalized_low _ _ _ (by simp)]

/-- The source form of KRS Example 7.13. The sign of the classical
symbol gives the order x, 1−x. -/
theorem weight_two (x : F) :
    δ (-c [1,0,x]) = s • Full.wedge (c [0,x]) (c [0,1-x]) := by
  apply (TensorProduct.congr ρ ρ).injective
  rw [map_neg,map_neg,map_source F s hs c ρ δ hr hspan hd _ (by simp),
    Full.cut_two _ (Arel_le_W F),map_smul]
  rw [Full.wedge,Full.wedge,map_sub,TensorProduct.congr_tmul,TensorProduct.congr_tmul,
    hr [0,x] (by simp),hr [0,1-x] (by simp),Full.fullCor_pair _ (Arel_le_W F),
    Full.fullCor_pair _ (Arel_le_W F),sub_zero,sub_zero]
  module

/-- For every weight at least three the two minus signs cancel when
the leading tensor factor is written as the lower classical symbol. -/
theorem classical_step (m : ℕ) (x : Fˣ) :
    δ (-c (1 :: (List.replicate (m+2) 0 ++ [(x:F)]))) =
      s • Full.wedge (-c (1 :: (List.replicate (m+1) 0 ++ [(x:F)]))) (c [0,(x:F)]) := by
  let L := (1 :: (List.replicate (m+1) 0 ++ [(x:F)]))
  have hL : 3 ≤ L.length := by simp [L]
  have hc : ρ (c L) = (cor (W F) L,0) := by
    rw [hr _ (by omega),Full.fullCor,Full.line_ne _ (by omega)]
  apply (TensorProduct.congr ρ ρ).injective
  rw [map_neg,map_neg,map_source F s hs c ρ δ hr hspan hd _ (by simp),
    Full.cut_step _ (Arel_le_W F),map_smul]
  change -(s • Full.wedge (cor (W F) L,0) (0,Full.log (x:F))) =
    s • TensorProduct.congr ρ ρ (Full.wedge (-c L) (c [0,(x:F)]))
  rw [Full.wedge,Full.wedge,map_sub,TensorProduct.congr_tmul,TensorProduct.congr_tmul,
    map_neg,hc,hr [0,(x:F)] (by simp),Full.fullCor_pair _ (Arel_le_W F),sub_zero,
    TensorProduct.neg_tmul,TensorProduct.tmul_neg]
  module

end SourceCut

#print axioms SourceCut.map_source
#print axioms SourceCut.extend_distinct
#print axioms SourceCut.source_skew
#print axioms SourceCut.weight_one
#print axioms SourceCut.weight_two
#print axioms SourceCut.classical_step
