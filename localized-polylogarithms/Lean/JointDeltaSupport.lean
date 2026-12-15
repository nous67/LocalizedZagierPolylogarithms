import JointDeltaKernel
import Mathlib.Topology.TietzeExtension

/-!
# Continuity only on the actual support of the free variables

The vanishing of the last density discards all values of the test outside
its domain of continuity.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount
open NumberField.mixedEmbedding (mixedSpace normAtPlace)
open scoped Classical Topology
namespace JointDelta
open GlobalSieve MainData CenterFamily HeadGeometry PairedOne JointPhysical
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 250000

variable {F : Type} [Field F] [NumberField F] {C : Type*}
  (P : Family (Axis F) C) {k l m : ℕ}


variable (q : Data F) (d : Coeff F) (x : Labels C k) (y : Labels C l) (z : Labels C m)

theorem support_closed : IsClosed (JointPullback.support P x y z) := by
  let S {n : ℕ} (a : Labels C n) := Set.univ.pi fun i => P.Z (BlockIntegral.label a.head a.tail i)
  have hs {n : ℕ} (a : Labels C n) : IsCompact (S a) := isCompact_univ_pi fun _ => P.compact _
  have he : JointPullback.support P x y z = S x ×ˢ S y ×ˢ S z := by
    ext p
    simp only [JointPullback.support, S, Set.mem_setOf_eq, Set.mem_prod, Set.mem_univ_pi]
  rw [he]
  exact ((hs x).prod ((hs y).prod (hs z))).isClosed

theorem tuple_mem (p : Point F k l m) (t : Vec F) (hp : p ∈ domain P x y z)
    (ht : t ∈ P.Z z.head) : tuple p t ∈ JointPullback.support P x y z := by
  refine ⟨?_,?_,?_⟩
  · rintro (_|i)
    · exact hp.2.2.2.1
    · exact Set.mem_univ_pi.mp hp.1 i
  · rintro (_|i)
    · exact hp.2.2.2.2
    · exact Set.mem_univ_pi.mp hp.2.1 i
  · rintro (_|i)
    · exact ht
    · exact Set.mem_univ_pi.mp hp.2.2.1 i

theorem density_cont_on (f : JointPullback.Space (Axis F) k l m → ℝ)
    (h : Valid P q z) (hf : ContinuousOn f (JointPullback.support P x y z)) :
    ContinuousOn (Function.uncurry (density P q d z f)) (Set.univ ×ˢ domain P x y z) := by
  let S := JointPullback.support P x y z
  let G : C(S,ℝ) := ⟨fun p => f p,continuousOn_iff_continuous_restrict.mp hf⟩
  obtain ⟨g,_,he⟩ := G.exists_restrict_eq_forall_mem_of_closed
    (fun _ => Set.mem_univ _) Set.univ_nonempty (support_closed P x y z)
  have he' : ∀ a ∈ S, f a = g a := fun a ha => (DFunLike.congr_fun he ⟨a,ha⟩).symm
  refine (density_cont P q x y z h d g g.continuous).congr ?_
  rintro ⟨v,p⟩ hp
  simp only [Function.uncurry, density]
  by_cases ht : root q v p ∈ P.Z z.head
  · rw [he' _ (tuple_mem P x y z p _ hp.2 ht)]
  · simp only [P.off _ _ ht, Complex.ofReal_zero,zero_mul]

end JointDelta
#print axioms JointDelta.support_closed
#print axioms JointDelta.density_cont_on
