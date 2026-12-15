import GoncharovActual

/-!
# Polynomial extension from the scaled, shifted equation

Keep the chart's totals in physical log coordinates so that the ordinary
local period theorem applies at its original midpoint. The shift and
rescaling appear only in the affine map into the normalized label cube.
-/
noncomputable section
open NumberField DirectBox DirectLabels Filter MvPolynomial
open SlicePeriods SupportGeometry GoncharovBox
open SliceTop (Face)
open PeriodCriterion (archTest Index)
open scoped Classical Topology
namespace GoncharovFiber
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 4200

variable (F : Type) [Field F] [NumberField F] {C σ : Type} [Fintype C] {N : ℕ}
    (G : Groups C (4*N+2)) (R : ℝ) (hr : 0 < R) (d : MainData.Coeff F)
    (hd : d.TotallyPositive) (i : ℕ) {η : ℝ} (hη : 0 < η)
    (φ : (C → Coord F) →ₗ[ℝ] (σ → ℝ)) (P : Index F i → MvPolynomial σ ℝ)

def scaled (x : C → Coord F) := fun l => scale F R hr (x l)

theorem scaled_sum (x : C → Coord F) (f : Face) :
    H G (scaled F R hr x) f = scale F R hr (H G x f) := by
  cases f <;> simp only [H_a,H_b,H_c,scaled,map_sum]

include hd in
theorem chart_extension (c v : C → Coord F) (L : (Face → Coord F) →ₗ[ℝ] (C → Coord F))
    (htot : ∀ (s : ℝ) (h : Face → Coord F) f,
      scale F R hr (H G (c + s • v + L h) f) = d.targets f + h f)
    (hid : ∀ᶠ p : ℝ × (Face → Coord F) in 𝓝 0,
      let x := c + p.1 • v + L p.2
      G.fullEquation d (expAll F (scaled F R hr x)) = 0 →
      (∑ j, archTest hη F i j (G.coeffRatio d (expAll F (scaled F R hr x))) * eval (φ x) (P j)) = 0)
    (h : Face → Coord F) (j : Index F i) :
    eval (φ (c + (1:ℝ) • v + L h)) (P j) = 0 := by
  apply SupportPolynomial.line_zero φ (P j) c v L h
  rw [show (0 : ℝ × (Face → Coord F)) = (0,0) from rfl,nhds_prod_eq] at hid
  filter_upwards [hid.curry] with s hs
  let L' := L.comp (unpackTotals F)
  let Q := fun j => SupportPolynomial.chart φ (P j) c v L' s
  have hz : ∀ j, Q j = 0 := by
    apply independent_real F i hη 0 0 Q
    have hh := (tendsto_faceCoord F).eventually hs
    rw [SlicePeriods.center,nhds_prod_eq] at hh
    filter_upwards [hh.curry] with t ht
    filter_upwards [ht,SliceTop.admissible_eventually] with y hxy hy
    let x := c + s • v + L (faceCoord F t y)
    have hx (f) : H G (scaled F R hr x) f = d.targets f + faceCoord F t y f :=
      (scaled_sum F G R hr x f).trans (htot s _ f)
    have he : (∑ k, archTest hη F i k (G.coeffRatio d (expAll F (scaled F R hr x))) *
        eval (φ x) (P k)) = 0 :=
      hxy (GoncharovFiber.actual_equation F d hd G t y hy _ hx)
    rw [GoncharovFiber.actual_ratio F d hd G t y hy _ hx] at he
    simpa only [Q,SupportPolynomial.eval_chart,L',LinearMap.comp_apply,unpack_totals] using he
  have he := congrArg (eval (packTotals F h)) (hz j)
  simpa only [Q,SupportPolynomial.eval_chart,L',LinearMap.comp_apply,unpack_pack,map_zero] using he

theorem shifted_chart (hroom : Room F G R hr d) (T : Finset C) (ht : T.card ≤ N)
    (u : C → Coord F) (hu : ∀ l ∈ T, ‖u l‖ ≤ 1)
    (z : C → Coord F) (hz : ∀ l ∈ T, z l = u l) :
    ∃ (c v : C → Coord F) (M : (Face → Coord F) →ₗ[ℝ] (C → Coord F)) (k : Face → Coord F),
      (∀ (s : ℝ) (h : Face → Coord F), ∀ l ∈ T, (c + s • v + M h) l = u l) ∧
      (∀ (s : ℝ) (h : Face → Coord F) f, scale F R hr (H G (c + s • v + M h) f) =
        d.targets f + h f) ∧
      (∀ᶠ p : ℝ × (Face → Coord F) in 𝓝 0, ∀ l ∉ T, ‖(c + p.1 • v + M p.2) l‖ < 1/2) ∧
      c + (1:ℝ) • v + M k = z := by
  obtain ⟨c,L,hL,hc,hfix,_,htot⟩ := hroom T ht u hu
  let D := scale F R hr
  let U : (Face → Coord F) →ₗ[ℝ] (Face → Coord F) :=
    { toFun h := fun f => D.symm (h f)
      map_add' a b := funext fun f => map_add D.symm (a f) (b f)
      map_smul' a b := funext fun f => map_smul D.symm a (b f) }
  let M := L.comp U
  let k := fun f => D (H G z f) - d.targets f
  let v := z - (c + M k)
  have he (h : Face → Coord F) (f) : D (H G (c + M h) f) = d.targets f + h f :=
    (htot (U h) f).trans (congrArg (d.targets f + ·) (D.apply_symm_apply (h f)))
  have hv : H G v = 0 := by
    funext f
    apply D.injective
    rw [show v = z - (c + M k) from rfl,map_sub,Pi.sub_apply,map_sub,he,Pi.zero_apply,map_zero]
    unfold k
    abel
  refine ⟨c,v,M,k,?_,?_,?_,?_⟩
  · intro s h l hl
    have hv' : v l = 0 := by
      rw [show v = z - (c + M k) from rfl,Pi.sub_apply,hz l hl,show (c + M k) l = u l from hfix _ l hl,sub_self]
    rw [add_right_comm,Pi.add_apply,show (c + M h) l = u l from hfix _ l hl]
    simp [hv']
  · intro s h f
    rw [add_right_comm,map_add,map_smul,hv,smul_zero,add_zero]
    exact he h f
  · have hm : Continuous M := hL.comp (continuous_pi fun f => D.symm.continuous.comp (continuous_apply f))
    apply eventually_all.mpr
    intro l
    by_cases hl : l ∈ T
    · simp [hl]
    have hcont : Continuous (fun p : ℝ × (Face → Coord F) => ‖(c + p.1 • v + M p.2) l‖) := by
      fun_prop
    have hsmall := hcont.continuousAt (x:=0) |>.eventually_lt
      (continuousAt_const (y:=(1:ℝ)/2)) (by simpa using hc l hl)
    exact hsmall.mono (fun _ h _ => h)
  · rw [one_smul,show v = z - (c + M k) from rfl]
    abel

include hd in
theorem polynomial_extension (hroom : Room F G R hr d) (T : Finset C) (ht : T.card ≤ N)
    (u : C → Coord F) (hu : ∀ l ∈ T, ‖u l‖ ≤ 1)
    (h : ∀ x : C → Coord F, (∀ l ∈ T, x l = u l) → (∀ l ∉ T, ‖x l‖ < 1/2) →
      G.fullEquation d (expAll F (scaled F R hr x)) = 0 →
      (∑ j, archTest hη F i j (G.coeffRatio d (expAll F (scaled F R hr x))) * eval (φ x) (P j)) = 0)
    (z : C → Coord F) (hz : ∀ l ∈ T, z l = u l) (j : Index F i) :
    eval (φ z) (P j) = 0 := by
  obtain ⟨c,v,M,k,hfix,htot,hn,he⟩ := shifted_chart F G R hr d hroom T ht u hu z hz
  rw [← he]
  apply GoncharovFiber.chart_extension F G R hr d hd i hη φ P c v M htot
  filter_upwards [hn] with p hp
  exact h _ (hfix p.1 p.2) hp

end GoncharovFiber
#print axioms GoncharovFiber.scaled_sum
#print axioms GoncharovFiber.chart_extension
#print axioms GoncharovFiber.shifted_chart
#print axioms GoncharovFiber.polynomial_extension
