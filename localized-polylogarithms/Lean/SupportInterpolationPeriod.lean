import SupportInterpolationFlatten
import SupportPolynomialChartLine
import SliceAnalyticChainFixed

/-!
# Polynomial extension from a local equation chart

Fix a line parameter near zero, and view each coefficient polynomial in
the flattened group totals. Local independence of the archimedean tests
annihilates that polynomial, hence it vanishes at any prescribed totals.
A one-variable polynomial identity then removes the size restriction on
the line parameter as well.
-/
noncomputable section
open NumberField DirectBox DirectLabels Filter PeriodCriterion MvPolynomial
open SliceTop (Face midpoint)
open scoped Classical Topology
namespace SlicePeriods
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 260000
set_option maxRecDepth 3600

variable (F : Type) [Field F] [NumberField F]

def unpackTotals : (Axis F × Face → ℝ) →ₗ[ℝ] (Face → Coord F) where
  toFun h k := (flatten F).symm (fun j => h (j,k))
  map_add' h g := by
    funext k
    exact map_add (flatten F).symm (fun j => h (j,k)) (fun j => g (j,k))
  map_smul' c h := by
    funext k
    exact map_smul (flatten F).symm c (fun j => h (j,k))

def packTotals (h : Face → Coord F) (j : Axis F × Face) : ℝ :=
  flatten F (h j.2) j.1

theorem unpack_pack (h : Face → Coord F) : unpackTotals F (packTotals F h) = h :=
  funext fun k => (flatten F).symm_apply_apply (h k)

theorem unpack_totals (t y : Axis F → ℝ) :
    unpackTotals F (totals F 0 0 t y) = faceCoord F t y := rfl

theorem tendsto_faceCoord :
    Tendsto (fun p : Params F => faceCoord F p.1 p.2) (𝓝 (center F)) (𝓝 0) := by
  have hc : ContinuousAt (fun p : Params F => faceCoord F p.1 p.2) (center F) :=
    continuousAt_pi.mpr fun k => face_cont F k
  have he : faceCoord F (center F).1 (center F).2 = 0 := funext (face_zero F)
  exact he ▸ hc.tendsto

variable [Fintype Face] {C σ : Type} [Fintype C] {r : ℕ} (G : Groups C r)
    (i : ℕ) {η : ℝ} (hη : 0 < η)
    (φ : (C → Coord F) →ₗ[ℝ] (σ → ℝ))
    (P : Index F i → MvPolynomial σ ℝ)
    (c v : C → Coord F) (L : (Face → Coord F) →ₗ[ℝ] (C → Coord F))

/-- A local identity on the affine chart suffices even though the final
point at parameter one need not lie inside the box or on the equation. -/
theorem chart_extension
    (htot : ∀ (s : ℝ) (h : Face → Coord F),
      (∑ l ∈ G.a, (c + s • v + L h) l) = h .a ∧
      (∑ l ∈ G.b, (c + s • v + L h) l) = h .b ∧
      (∑ l ∈ G.c, (c + s • v + L h) l) = h .c)
    (hid : ∀ᶠ p : ℝ × (Face → Coord F) in 𝓝 0,
      let x := c + p.1 • v + L p.2
      G.fullEquation (Midpoint.coeff F) (expAll F x) = 0 →
      (∑ j, archTest hη F i j (G.ratio F (expAll F x)) * eval (φ x) (P j)) = 0)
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
    rw [center,nhds_prod_eq] at hh
    filter_upwards [hh.curry] with t ht
    filter_upwards [ht,SliceTop.admissible_eventually] with y hxy hy
    let x := c + s • v + L (faceCoord F t y)
    obtain ⟨ha,hb,hc⟩ := htot s (faceCoord F t y)
    have he : (∑ k, archTest hη F i k (G.ratio F (expAll F x)) * eval (φ x) (P k)) = 0 :=
      hxy (actual_equation F t y hy G x ha hb hc)
    rw [actual_ratio F t y hy G x ha hc] at he
    simpa only [Q, SupportPolynomial.eval_chart,L',LinearMap.comp_apply,unpack_totals] using he
  have he := congrArg (eval (packTotals F h)) (hz j)
  simpa only [Q,SupportPolynomial.eval_chart,L',LinearMap.comp_apply,unpack_pack,map_zero] using he

end SlicePeriods
#print axioms SlicePeriods.chart_extension
