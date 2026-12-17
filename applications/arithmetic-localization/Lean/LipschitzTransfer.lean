import NormalizeOnce
import MeshScale
import SpatialMesh

/-! Uniform transfer to varying Lipschitz tests. The maps into the
normalized half-open cube may change with the cutoff. The same
assignment works for any prescribed fixed powers E and A. -/

noncomputable section
open Finset Real Function Filter NumberField SingularProduct
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
namespace ArithmeticLocalization.Assignment
open ArithmeticLocalization.Frequency ColorVariance
variable {F C : Type} [Field F] [NumberField F] [Fintype C] [Nonempty C] [DecidableEq C]
    {X T b : ℝ} {S : Finset (𝓞 F)} {w : S → ℝ}
open WeightFive.FourierCount
variable {m : ℕ} {g : S → Axis F → ℝ} {c : Palette F X → C} {a : ℝ}


theorem lipschitz (F C : Type) [Field F] [NumberField F] [Fintype C] [Nonempty C] [DecidableEq C]
    (E A : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ {a b T : ℝ} {m : ℕ} {S : Finset (𝓞 F)} {w : S → ℝ}
      {g : S → Axis F → ℝ} {c : Palette F X → C}, Prepared a b T X m S w g c →
      (∀ x i, g x i ∈ Set.Ico (0:ℝ) 1) →
      ∀ (i : C) (χ : Character F (X^m)) (f : S → ℂ), (∀ x, ‖f x‖ ≤ 1) →
      (∀ x y, ‖f x - f y‖ ≤ (log X)^E * ‖g x - g y‖) →
      ‖eval (law (corrected w c i)) (fun x => twisted χ f x.val) - eval w (twisted χ f)‖ ≤
        |(∑ x, w x)-1| + 5/(log X)^A := by
  filter_upwards [tendsto_log_atTop.eventually (mesh_budget (Fintype.card (Axis F)) E A),
    tendsto_log_atTop.eventually (eventually_gt_atTop 0)]
    with X ht hl a b T m S w g c h hg i χ f hf hf'
  obtain ⟨N,hn,hN⟩ := ht
  obtain ⟨u,hu,hs⟩ := mesh hg hn (by positivity : 0 ≤ (log X)^E) hf hf'
  refine (h.transfer i χ (bin hg hn) u (box_bins hg hn) hu (by positivity) hf hs).trans ?_
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,add_assoc]
  exact add_le_add le_rfl hN

end ArithmeticLocalization.Assignment
#print axioms ArithmeticLocalization.Assignment.lipschitz
