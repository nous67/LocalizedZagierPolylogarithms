import GoncharovArchSwitch
import GoncharovArchDensity
import GoncharovArchDefect
import GoncharovArchMidpoint
import GoncharovArchGlobal

/-!
# Propagating the defect over the archimedean domain

The increment comparison is used twice. First it implies local
constancy of the defect with a moving argument and parameter. The
connected domain transports the zero defect at the midpoint. Applying
the five-term equation again shows that the original function is
locally constant along field points. There is no continuity assumption
on the function or topological assumption on the value group.
-/
open Filter NumberField GoncharovDilogr
open scoped Topology
namespace GoncharovArch
set_option maxHeartbeats 3200000

variable (F : Type) [Field F] [NumberField F] {V : Type} [AddCommGroup V] (f : F → V)
    (η : ℝ) (hη : 0 < η) (h : FiveRelation f) (h₁ : f 1 = 0)
    (hz : ∀ x, PeriodCriterion.region F η x → f x = 0)

theorem omega_dense : Ω F ⊆ closure (Set.range (emb F)) :=
  fun p hp => dense F p (omega_im F p hp)

include hη h h₁ hz
variable (hi : Increments F f)
include hi

theorem defect_vanishes {J : Type} (l : Filter J) (v x : J → F)
    (p : Ambient F) (hp : p ∈ Ω F)
    (hv : Tendsto (fun i => emb F (v i)) l (𝓝 0))
    (hx : Tendsto (fun i => emb F (x i)) l (𝓝 p)) :
    ∀ᶠ i in l, defect F f (v i) (x i) = 0 := by
  let g : J → F → V := fun i a => defect F f (v i) a
  have he := switch (emb F) (Ω F) (omega_connected F) (omega_dense F)
    (1/2) (omega_mid F) l g (fun q hq L hL ha hb =>
      same_defect F f hi L (fun z => v z.1) (fun z => z.2.1) (fun z => z.2.2)
        q hq (hv.comp hL) ha hb) x p hp hx
  filter_upwards [he,midpoint_defect F f η hη h h₁ hz l v hv] with i hi₁ hi₂
  exact hi₁.trans hi₂

theorem local_constant (p : Ambient F) (hp : p ∈ Ω F) :
    ∃ U ∈ 𝓝 p, ∀ x y, emb F x ∈ U → emb F y ∈ U → f x = f y := by
  apply near_pair (emb F) (fun x y => f x = f y) p
  intro l hx hy
  have hp₀ : ∀ σ, p σ ≠ 0 := fun σ => (omega_ne F p hp σ).1
  have hp₁ : ∀ σ, (1 - p) σ ≠ 0 := fun σ =>
    sub_ne_zero.mpr (omega_ne F p hp σ).2.symm
  have hn : ∀ σ, (p * (1-p)) σ ≠ 0 := fun σ => mul_ne_zero (hp₀ σ) (hp₁ σ)
  let v := fun z : F × F => (z.2-z.1)/(z.1*(1-z.2))
  have hv : Tendsto (fun z => emb F (v z)) l (𝓝 0) := by
    have he : (0 : Ambient F) / (p*(1-p)) = 0 := by ext; simp
    simpa only [sub_self,he] using
      div F (sub F hy hx) (mul F hx (sub F (one F) hy)) hn
  have hv0 := defect_vanishes F f η hη h h₁ hz hi l v Prod.fst p hp hv hx
  filter_upwards [hv0,eventually_ne_zero F hp₀ hx,eventually_ne_zero F hp₀ hy,
    eventually_ne_zero F hp₁ (sub F (one F) hx),
    eventually_ne_zero F hp₁ (sub F (one F) hy)] with z hv' hx₀ hy₀ hx₁ hy₁
  by_cases he : z.1 = z.2
  · exact congrArg f he
  exact (sub_eq_zero.mp ((defect_diff F f h z.1 z.2 hx₀
    (sub_ne_zero.mp hx₁).symm hy₀ (sub_ne_zero.mp hy₁).symm he).symm.trans hv')).symm

theorem zero_domain (x : F) (hx : emb F x ∈ Ω F) : f x = 0 := by
  have he : f (1/2) = 0 := by
    apply hz
    intro σ
    rw [map_div₀,map_one,map_ofNat,sub_self,norm_zero]
    exact lt_min hη (by norm_num)
  refine propagate (emb F) (Ω F) (omega_connected F) (omega_dense F) (fun a => f a = 0)
    ?_ (1/2) x (omega_mid F) hx he
  intro p hp
  obtain ⟨U,hU,hc⟩ := local_constant F f η hη h h₁ hz hi p hp
  exact ⟨U,hU,fun a b ha hb => by change f a = 0 ↔ f b = 0; rw [hc a b ha hb]⟩

end GoncharovArch
#print axioms GoncharovArch.omega_dense
#print axioms GoncharovArch.defect_vanishes
#print axioms GoncharovArch.local_constant
#print axioms GoncharovArch.zero_domain
