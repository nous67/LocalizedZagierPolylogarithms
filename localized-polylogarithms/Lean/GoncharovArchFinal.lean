import GoncharovArchRigidity
import GoncharovArchIncrement

/-!
# The localized weight-two theorem for every number field

Propagation of increments and then of the five-term defect transports
vanishing from any prescribed window to the archimedean domain.
The real sign argument extends vanishing to all arguments. Applying
this to a rational quotient gives simultaneous generation at N = 2
and hence the full weight-two claim including the cut at every depth.
-/

open Filter NumberField GoncharovDilogr
open scoped Topology
namespace GoncharovArch
set_option maxHeartbeats 2800000
variable (F : Type) [Field F] [NumberField F] {V : Type} [AddCommGroup V] (f : F → V)
    (η : ℝ) (hη : 0 < η) (h : FiveRelation f)
    (hz : ∀ x, PeriodCriterion.region F η x → f x = 0)

include hη h hz
theorem increments : Increments F f := by
  intro J l v t a b p q hp hq hv ht ha hb
  let g : J → F → V := fun i x => inc F f (v i) (t i) x
  have hloc : ∀ r ∈ Ω F, ∀ L : Filter (J × F × F), Tendsto Prod.fst L l →
      Tendsto (fun z => emb F z.2.1) L (𝓝 r) → Tendsto (fun z => emb F z.2.2) L (𝓝 r) →
      ∀ᶠ z in L, g z.1 z.2.1 = g z.1 z.2.2 := by
    intro r hr L hL hx hy
    exact same_increment F f η hη h hz L (fun z => v z.1) (fun z => t z.1)
      (fun z => z.2.1) (fun z => z.2.2) r (fun σ => (omega_ne F r hr σ).1)
      (hv.comp hL) (ht.comp hL) hx hy
  have hc := switch (emb F) (Ω F) (omega_connected F) (omega_dense F)
    (1/2) (omega_mid F) l g hloc
  filter_upwards [hc a p hp ha,hc b q hq hb] with i h₁ h₂
  exact h₁.trans h₂.symm

theorem vanish (h₁ : f 1 = 0) (x : F) (hx : emb F x ∈ Ω F) : f x = 0 :=
  zero_domain F f η hη h h₁ hz (increments F f η hη h hz) x hx

theorem rigidity [Module ℚ V] (h₀ : f 0 = 0) (h₁ : f 1 = 0) : f = 0 :=
  funext (global_zero F h h₀ h₁ (vanish F f η hη h hz h₁))

end GoncharovArch

namespace GoncharovCut.Presentation.Spec

theorem weight_two_number_field (F : Type) [Field F] [NumberField F] (η : ℝ)
    (hη : 0 < η) : Claim F 0 η :=
  weight_two_claim_of_arch F η hη
    (fun _ _ _ f h _ h₁ hz => GoncharovArch.vanish F f η hη h hz h₁)

end GoncharovCut.Presentation.Spec
#print axioms GoncharovArch.increments
#print axioms GoncharovArch.vanish
#print axioms GoncharovArch.rigidity
#print axioms GoncharovCut.Presentation.Spec.weight_two_number_field
