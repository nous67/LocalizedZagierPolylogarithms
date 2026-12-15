import GoncharovArchOps
import GoncharovArchDomain
import GoncharovArchLimit

/-!
# Equal defects from equal increments

Compare the increment based at x with the one based at the reflected
argument (1−y)/(1+vy). Both use the step (y−x)/(1+vx), which tends to
zero on the diagonal. This does not require continuity of f.
-/
namespace GoncharovArch
open Filter
open scoped Topology
set_option maxHeartbeats 1600000

variable (F : Type) [Field F] [NumberField F] {V : Type} [AddCommGroup V] (f : F → V)

def Increments : Prop :=
  ∀ {J : Type} (l : Filter J) (v t a b : J → F) (p q : Ambient F),
    p ∈ Ω F → q ∈ Ω F →
    Tendsto (fun i => emb F (v i)) l (𝓝 0) →
    Tendsto (fun i => emb F (t i)) l (𝓝 0) →
    Tendsto (fun i => emb F (a i)) l (𝓝 p) →
    Tendsto (fun i => emb F (b i)) l (𝓝 q) →
    ∀ᶠ i in l, inc F f (v i) (t i) (a i) = inc F f (v i) (t i) (b i)

omit [NumberField F] in
theorem defect_of_increment (v x y : F) (hx : 1+v*x ≠ 0) (hy : 1+v*y ≠ 0)
    (h : inc F f v ((y-x)/(1+v*x)) x =
      inc F f v ((y-x)/(1+v*x)) ((1-y)/(1+v*y))) :
    defect F f v x = defect F f v y := by
  let t := (y-x)/(1+v*x)
  let b := (1-y)/(1+v*y)
  have ha : x+t+v*x*t = y := by
    rw [show x+t+v*x*t = x+(1+v*x)*t by ring]
    unfold t
    rw [mul_div_cancel₀ _ hx,add_sub_cancel]
  have hb : 1+v*b = (1+v)/(1+v*y) := by
    unfold b
    field_simp
    ring
  have hc : 1+v*(b+t+v*b*t) = (1+v)/(1+v*x) := by
    rw [show 1+v*(b+t+v*b*t) = (1+v*b)*(1+v*t) by ring,hb]
    unfold t
    field_simp
    ring
  change inc F f v t x = inc F f v t b at h
  rw [inc,inc,ha,hc,hb] at h
  unfold defect
  apply sub_left_inj.mpr
  exact (add_comm _ _).trans (sub_eq_sub_iff_add_eq_add.mp h).symm

theorem same_defect (hi : Increments F f) {J : Type} (l : Filter J) (v x y : J → F)
    (p : Ambient F) (hp : p ∈ Ω F)
    (hv : Tendsto (fun i => emb F (v i)) l (𝓝 0))
    (hx : Tendsto (fun i => emb F (x i)) l (𝓝 p))
    (hy : Tendsto (fun i => emb F (y i)) l (𝓝 p)) :
    ∀ᶠ i in l, defect F f (v i) (x i) = defect F f (v i) (y i) := by
  let t := fun i => (y i-x i)/(1+v i*x i)
  let b := fun i => (1-y i)/(1+v i*y i)
  have h₁ : ∀ σ, (1 : Ambient F) σ ≠ 0 := fun _ => one_ne_zero
  have hX := one_add_mul F hv hx
  have hY := one_add_mul F hv hy
  have ht : Tendsto (fun i => emb F (t i)) l (𝓝 0) := by
    simpa only [t,sub_self,div_one] using div F (sub F hy hx) hX h₁
  have hb : Tendsto (fun i => emb F (b i)) l (𝓝 (1-p)) := by
    simpa only [b,div_one] using div F (sub F (one F) hy) hY h₁
  have h := hi l v t x b p (1-p) hp (omega_flip F p hp) hv ht hx hb
  filter_upwards [eventually_ne_zero F h₁ hX,eventually_ne_zero F h₁ hY,h] with i hiX hiY he
  exact defect_of_increment F f (v i) (x i) (y i) hiX hiY he

end GoncharovArch
#print axioms GoncharovArch.defect_of_increment
#print axioms GoncharovArch.same_defect
