import SliceAnalyticChainRatio

/-!
# Realization of the analytic parameters with prescribed labels

Each face total is close to zero near the midpoint. The balancing lemma
realizes all three totals simultaneously, with every unprescribed
coordinate in the half cube. No support or positivity hypotheses are
needed for this geometric realization.
-/
noncomputable section
open NumberField DirectBox DirectLabels SliceShift Filter Metric
open SliceTop (Face faceValues splitTotal twiceLog components)
open scoped Classical Topology
namespace SlicePeriods
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 3400

variable (F : Type) [Field F] [NumberField F]
abbrev Params := (Axis F → ℝ) × (Axis F → ℝ)
def center : Params F := (0,SliceTop.midpoint)

theorem face_zero (s : Face) : faceCoord F 0 SliceTop.midpoint s = 0 := by
  have h : faceValues (0 : Axis F → ℝ) 0 0 SliceTop.midpoint s = 0 := by
    funext j
    cases s <;> rcases j with j|⟨j,_|_⟩ <;>
      simp [faceValues,twiceLog,components,SliceTop.split_midpoint,
        show (2:ℂ)*(1-2⁻¹) = 1 by norm_num]
  rw [faceCoord,h,map_zero]

omit [NumberField F] in
theorem twice_cont (g : Params F → Axis F → ℂ) (hg : Continuous g)
    (he : ∀ j, g (center F) j = 1/2) :
    ContinuousAt (fun x => twiceLog (g x)) (center F) := by
  have hh (j : Axis F) : ContinuousAt (fun x => Complex.log (2 * g x j)) (center F) := by
    refine (continuousAt_const.mul (((continuous_apply j).comp hg).continuousAt)).clog ?_
    change (2:ℂ) * g (center F) j ∈ Complex.slitPlane
    rw [he,Complex.mem_slitPlane_iff]
    left
    norm_num
  apply continuousAt_pi.mpr
  intro i
  rcases i with j|⟨j,_|_⟩
  · exact Complex.continuous_re.continuousAt.comp (hh (.inl j))
  · exact Complex.continuous_re.continuousAt.comp (hh (.inr (j,false)))
  · exact Complex.continuous_im.continuousAt.comp (hh (.inr (j,false)))

theorem face_cont (s : Face) :
    ContinuousAt (fun x : Params F => faceCoord F x.1 x.2 s) (center F) := by
  have hc : Continuous (fun x : Params F => splitTotal x.2) :=
    SliceTop.split_continuous.comp continuous_snd
  apply (flatten F).symm.continuous.continuousAt.comp
  cases s
  · exact (continuousAt_fst.add continuousAt_const).add
      (twice_cont F _ hc SliceTop.split_midpoint)
  · have h : Continuous (fun x : Params F => fun j => 1 - splitTotal x.2 j) :=
      continuous_pi fun j => continuous_const.sub ((continuous_apply j).comp hc)
    refine (continuousAt_fst.add continuousAt_const).add (twice_cont F _ h ?_)
    intro j
    change 1 - splitTotal SliceTop.midpoint j = (1:ℂ)/2
    rw [SliceTop.split_midpoint]
    norm_num
  · exact continuousAt_fst

theorem face_cube (s : Face) :
    ∀ᶠ t in 𝓝 0, ∀ᶠ y in 𝓝 SliceTop.midpoint, faceCoord F t y s ∈ cube F := by
  have hn : ∀ᶠ x : Params F in 𝓝 (center F), faceCoord F x.1 x.2 s ∈ cube F := by
    apply (face_cont F s).eventually
    change cube F ∈ 𝓝 (faceCoord F 0 SliceTop.midpoint s)
    rw [face_zero]
    exact closedBall_mem_nhds _ zero_lt_one
  rw [center,nhds_prod_eq] at hn
  exact hn.curry

variable {C : Type} [Fintype C] {N : ℕ} (G : Groups C (4*N+2))
    (T : Finset C) (hT : T.card ≤ N) (u : C → Coord F)
    (hu : ∀ i ∈ T, u i ∈ cube F)

include hT hu in
theorem realize :
    ∀ᶠ t in 𝓝 0, ∀ᶠ y in 𝓝 SliceTop.midpoint,
      ∃ x : C → Coord F, (∀ i ∈ T, x i = u i) ∧ (∀ i ∉ T, ‖x i‖ ≤ 1/2) ∧
        (∑ i ∈ G.a, x i = faceCoord F t y .a) ∧ (∑ i ∈ G.b, x i = faceCoord F t y .b) ∧
        (∑ i ∈ G.c, x i = faceCoord F t y .c) ∧
        G.fullEquation (Midpoint.coeff F) (expAll F x) = 0 ∧ G.ratio F (expAll F x) = args F y := by
  filter_upwards [face_cube F .a,face_cube F .b,face_cube F .c] with t ha hb hc
  filter_upwards [ha,hb,hc,SliceTop.admissible_eventually] with y h₁ h₂ h₃ hy
  obtain ⟨x,hx,hn,hea,heb,hec⟩ := DirectBox.totals F T G hT u hu _ _ _ h₁ h₂ h₃
  exact ⟨x,hx,hn,hea,heb,hec,actual_equation F t y hy G x hea heb hec,
    actual_ratio F t y hy G x hea hec⟩

def labelTotals (x : C → Coord F) (j : Axis F × Face) : ℝ :=
  match j.2 with
  | .a => flatten F (∑ l ∈ G.a, x l) j.1
  | .b => flatten F (∑ l ∈ G.b, x l) j.1
  | .c => flatten F (∑ l ∈ G.c, x l) j.1

include hT hu in
theorem fixed_independent {η : ℝ} (hη : 0 < η) (i : ℕ)
    (P : PeriodCriterion.Index F i → SliceTop.Totals (Axis F) ℝ)
    (h : ∀ x : C → Coord F, (∀ l ∈ T, x l = u l) → (∀ l ∉ T, ‖x l‖ ≤ 1/2) →
      G.fullEquation (Midpoint.coeff F) (expAll F x) = 0 →
      (∑ j, PeriodCriterion.archTest hη F i j (G.ratio F (expAll F x)) *
        MvPolynomial.eval (labelTotals F G x) (P j)) = 0) : ∀ j, P j = 0 := by
  apply independent_real F i hη 0 0 P
  filter_upwards [realize F G T hT u hu] with t ht
  filter_upwards [ht] with y hy
  obtain ⟨x,hx,hn,ha,hb,hc,he,hr⟩ := hy
  have hv : labelTotals F G x = SlicePeriods.totals F 0 0 t y := by
    funext j
    rcases j with ⟨k,_|_|_⟩ <;>
      simp only [labelTotals,ha,hb,hc,faceCoord,ContinuousLinearEquiv.apply_symm_apply,
        SlicePeriods.totals]
  have hh := h x hx hn he
  rwa [hr,hv] at hh

end SlicePeriods
#print axioms SlicePeriods.face_cube
#print axioms SlicePeriods.realize
#print axioms SlicePeriods.fixed_independent
