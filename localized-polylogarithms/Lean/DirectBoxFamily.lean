import DirectBox
import PairWeakFamily

/-!
# Compact Lipschitz laws for a common exponential cube
-/
noncomputable section
open NumberField WeightFive.FourierCount GlobalSieve
open scoped Classical
namespace DirectBox
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 130000

theorem family (F : Type) [Field F] [NumberField F] (C : Type) [Fintype C] :
    ∃ P : Family (Axis F) C, P.Z = (fun _ => box F) ∧
      (∀ i, P.Z i ⊆ (P.μ i).support) ∧
      (∀ i, ∀ x ∈ interior (P.Z i), 0 < P.ρ i x) ∧
      (∀ i, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0) := by
  obtain ⟨P,he,hs,hp⟩ := PairWeak.family (fun _ : C => box F)
    (fun _ => compact F) (fun _ => regular F) (fun _ => nonempty F)
  refine ⟨P,he,hs,hp,?_⟩
  rw [he]
  exact fun _ => unit F

end DirectBox
#print axioms DirectBox.family
