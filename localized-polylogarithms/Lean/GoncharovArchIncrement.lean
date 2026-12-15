import GoncharovArchLimit
import GoncharovArchOps
import PeriodCriterion

/-!
# Equal increments at a common nonzero archimedean limit

Two factors tending to the same nonzero coordinates give two arguments
of the five-term equation tending to the midpoint at every place. The
other terms compare the sum and the product of the two factors. Applying
the identity on either side of a product of three factors compares their
increments.
-/

open Filter NumberField GoncharovDilogr
open scoped Topology
namespace GoncharovArch
set_option maxHeartbeats 2400000

variable (F : Type) [Field F] [NumberField F] {V : Type} [AddCommGroup V] (f : F → V)
    (η : ℝ) (hη : 0 < η) (h : FiveRelation f)
    (hz : ∀ x, PeriodCriterion.region F η x → f x = 0)

include hη hz in
private theorem zero_at_midpoint {J : Type} {l : Filter J} {x : J → F}
    (hx : Tendsto (fun i => emb F (x i)) l (𝓝 (fun _ => (1:ℂ)/2))) :
    ∀ᶠ i in l, f (x i) = 0 := by
  suffices ∀ᶠ i in l, PeriodCriterion.region F η (x i) from
    this.mono fun i hi => hz _ hi
  apply eventually_all.mpr
  intro σ
  have e := (tendsto_pi_nhds.mp hx σ).eventually
    (Metric.ball_mem_nhds _ (lt_min hη (by norm_num : (0:ℝ) < 1/4)))
  simpa only [Metric.mem_ball,dist_eq_norm,emb] using e

include hη hz in
theorem eventual_good {J : Type} (l : Filter J) (v a b : J → F)
    (p : Ambient F) (hp : ∀ σ, p σ ≠ 0)
    (hv : Tendsto (fun i => emb F (v i)) l (𝓝 0))
    (ha : Tendsto (fun i => emb F (a i)) l (𝓝 p))
    (hb : Tendsto (fun i => emb F (b i)) l (𝓝 p)) :
    ∀ᶠ i in l, Box.Good f (v i) (a i) (b i) := by
  have hp' : ∀ σ, (p+p) σ ≠ 0 := by
    intro σ
    rw [Pi.add_apply,← two_mul]
    exact mul_ne_zero (by norm_num) (hp σ)
  have h₁ : ∀ σ, (1 : Ambient F) σ ≠ 0 := fun _ => one_ne_zero
  have hu := one_add_mul F hv ha
  have hw := one_add_mul F hv hb
  have hd : Tendsto (fun i => emb F (a i+b i+v i*a i*b i)) l (𝓝 (p+p)) := by
    simpa only [zero_mul,add_zero] using add F (add F ha hb) (mul F (mul F hv ha) hb)
  have he : p / (p+p) = fun _ => (1:ℂ)/2 := by
    funext σ
    rw [Pi.div_apply,Pi.add_apply,← two_mul]
    field_simp [hp σ]
  have hr := div F hb hd hp'
  rw [he] at hr
  have hr' := mul F hu hr
  rw [one_mul] at hr'
  filter_upwards [eventually_ne_zero F hp ha,eventually_ne_zero F hp hb,
    eventually_ne_zero F h₁ hu,eventually_ne_zero F h₁ hw,eventually_ne_zero F hp' hd,
    zero_at_midpoint F f η hη hz hr,zero_at_midpoint F f η hη hz hr'] with
    i h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩

include hη h hz in
theorem same_increment {J : Type} (l : Filter J) (v t a b : J → F) (p : Ambient F)
    (hp : ∀ σ, p σ ≠ 0)
    (hv : Tendsto (fun i => emb F (v i)) l (𝓝 0))
    (ht : Tendsto (fun i => emb F (t i)) l (𝓝 0))
    (ha : Tendsto (fun i => emb F (a i)) l (𝓝 p))
    (hb : Tendsto (fun i => emb F (b i)) l (𝓝 p)) :
    ∀ᶠ i in l, inc F f (v i) (t i) (a i) = inc F f (v i) (t i) (b i) := by
  have shift {x : J → F} (hx : Tendsto (fun i => emb F (x i)) l (𝓝 p)) :
      Tendsto (fun i => emb F (x i+t i+v i*x i*t i)) l (𝓝 p) := by
    simpa only [zero_mul,add_zero] using add F (add F hx ht) (mul F (mul F hv hx) ht)
  filter_upwards [eventual_good F f η hη hz l v _ b p hp hv (shift ha) hb,
    eventual_good F f η hη hz l v a _ p hp hv ha (shift hb)] with i h₁ h₂
  by_cases hv₀ : v i = 0
  · simp [inc,hv₀]
  have u := Box.add_of_good h hv₀ h₁
  have w := Box.add_of_good h hv₀ h₂
  have e : (1+v i*(a i+t i+v i*a i*t i)) * (1+v i*b i) =
      (1+v i*a i) * (1+v i*(b i+t i+v i*b i*t i)) := by ring
  unfold inc
  apply sub_eq_zero.mp
  calc
    _ = (f (1+v i*(a i+t i+v i*a i*t i)) + f (1+v i*b i)) -
        (f (1+v i*a i) + f (1+v i*(b i+t i+v i*b i*t i))) := by abel
    _ = 0 := by rw [u,w,e,sub_self]

end GoncharovArch
#print axioms GoncharovArch.eventual_good
#print axioms GoncharovArch.same_increment
