import GoncharovArchBasic

/-! # Limits of field operations in the product of archimedean coordinates -/

open Filter NumberField
open scoped Topology
namespace GoncharovArch

variable (F : Type) [Field F] {J : Type} {l : Filter J}
    {x y v : J → F} {p q : Ambient F}

theorem one : Tendsto (fun _ : J => emb F 1) l (𝓝 1) := by
  apply tendsto_pi_nhds.mpr
  intro σ
  simpa only [emb,map_one,Pi.one_apply] using
    (tendsto_const_nhds : Tendsto (fun _ : J => (1:ℂ)) l (𝓝 1))

theorem add (hx : Tendsto (fun i => emb F (x i)) l (𝓝 p))
    (hy : Tendsto (fun i => emb F (y i)) l (𝓝 q)) :
    Tendsto (fun i => emb F (x i + y i)) l (𝓝 (p + q)) := by
  apply tendsto_pi_nhds.mpr
  intro σ
  simpa only [emb,map_add,Pi.add_apply] using
    (tendsto_pi_nhds.mp hx σ).add (tendsto_pi_nhds.mp hy σ)

theorem sub (hx : Tendsto (fun i => emb F (x i)) l (𝓝 p))
    (hy : Tendsto (fun i => emb F (y i)) l (𝓝 q)) :
    Tendsto (fun i => emb F (x i - y i)) l (𝓝 (p - q)) := by
  apply tendsto_pi_nhds.mpr
  intro σ
  simpa only [emb,map_sub,Pi.sub_apply] using
    (tendsto_pi_nhds.mp hx σ).sub (tendsto_pi_nhds.mp hy σ)

theorem mul (hx : Tendsto (fun i => emb F (x i)) l (𝓝 p))
    (hy : Tendsto (fun i => emb F (y i)) l (𝓝 q)) :
    Tendsto (fun i => emb F (x i * y i)) l (𝓝 (p * q)) := by
  apply tendsto_pi_nhds.mpr
  intro σ
  simpa only [emb,map_mul,Pi.mul_apply] using
    (tendsto_pi_nhds.mp hx σ).mul (tendsto_pi_nhds.mp hy σ)

theorem div (hx : Tendsto (fun i => emb F (x i)) l (𝓝 p))
    (hy : Tendsto (fun i => emb F (y i)) l (𝓝 q)) (hq : ∀ σ, q σ ≠ 0) :
    Tendsto (fun i => emb F (x i / y i)) l (𝓝 (p / q)) := by
  apply tendsto_pi_nhds.mpr
  intro σ
  simpa only [emb,map_div₀,Pi.div_apply] using
    (tendsto_pi_nhds.mp hx σ).div (tendsto_pi_nhds.mp hy σ) (hq σ)

theorem one_add_mul (hv : Tendsto (fun i => emb F (v i)) l (𝓝 0))
    (hx : Tendsto (fun i => emb F (x i)) l (𝓝 p)) :
    Tendsto (fun i => emb F (1+v i*x i)) l (𝓝 1) := by
  simpa only [zero_mul,add_zero] using add F (one F) (mul F hv hx)

variable [NumberField F]

theorem eventually_ne_zero (hp : ∀ σ, p σ ≠ 0)
    (hx : Tendsto (fun i => emb F (x i)) l (𝓝 p)) :
    ∀ᶠ i in l, x i ≠ 0 := by
  obtain ⟨σ⟩ := (inferInstance : Nonempty (InfinitePlace F))
  filter_upwards [(tendsto_pi_nhds.mp hx σ).eventually_ne (hp σ)] with i hi
  intro e
  exact hi (by simp [emb,e])

end GoncharovArch
#print axioms GoncharovArch.div
#print axioms GoncharovArch.eventually_ne_zero
