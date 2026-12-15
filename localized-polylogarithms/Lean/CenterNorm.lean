import TorusSum

/-!
# Absolute sums at displaced exact centers

Moving the norms inside the sums retains a bound on contributions
from arbitrary subfamilies of centers, with no cancellation assumed.
-/
noncomputable section
open NumberField WeightFive.FourierCount Finset TorusSum ArcTest
open scoped Classical
namespace CenterNorm

variable {F : Type} [Field F] [NumberField F] {C : Type*} [Fintype C]
    {S : C → Finset (𝓞 F)} {k l m : ℕ}
    (w : C → 𝓞 F → ℝ) (x : Block S k) (y : Block S l) (z : Block S m)

theorem single {q : Ideal (𝓞 F)} (hq : q ≠ ⊥) (a b c : 𝓞 F) (τ : UnitAddTorus (Axis F)) :
    (∑ χ ∈ ArcCompare.exactSet q,
      ‖ArcCompare.value w (shift x a τ) (shift y b τ) (shift z c τ) q a b c χ‖) =
    ∑ θ ∈ finiteCenters hq,
      ‖polynomial x w a (θ+τ) * polynomial y w b (θ+τ) * polynomial z w c (θ+τ)‖ := by
  rw [finiteCenters, sum_image (TorusCharacter.center_injective hq).injOn]
  exact sum_congr rfl fun χ _ => by
    rw [ArcCompare.value,wave_shift x w hq,wave_shift y w hq,wave_shift z w hq]

theorem sum {V : Finset (Ideal (𝓞 F))} (hV : ∀ q ∈ V, q ≠ ⊥) (a b c : 𝓞 F)
    (τ : UnitAddTorus (Axis F)) :
    (∑ q ∈ V, ∑ χ ∈ ArcCompare.exactSet q,
      ‖ArcCompare.value w (shift x a τ) (shift y b τ) (shift z c τ) q a b c χ‖) =
    ∑ q : ↥V, ∑ θ ∈ finiteCenters (hV q.val q.property),
      ‖polynomial x w a (θ+τ) * polynomial y w b (θ+τ) * polynomial z w c (θ+τ)‖ := by
  rw [← sum_coe_sort V]
  exact sum_congr rfl fun q _ => single w x y z (hV q.val q.property) a b c τ

end CenterNorm
#print axioms CenterNorm.single
#print axioms CenterNorm.sum
