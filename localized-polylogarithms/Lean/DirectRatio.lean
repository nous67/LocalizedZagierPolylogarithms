import DirectMarginal

/-!
# The midpoint argument in every archimedean embedding

The field element is a quotient of the actual products of algebraic
integers. Scaling each input by the same height cancels because the
first and third groups have equal length. On compact product supports
away from zero the simultaneous archimedean argument is Lipschitz.
-/
noncomputable section
open Finset Filter NumberField WeightFive.FourierCount GlobalSieve TileScales
open NumberField.mixedEmbedding (mixedSpace normAtPlace)
open NumberField.InfinitePlace
open scoped Classical Topology NNReal

namespace DirectLabels.Groups
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 230000

/-- A bound on the compact square of pairs of points. Near its
diagonal use local differentiability. Off the diagonal use continuity. -/
theorem lipschitz_of_smooth {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set E}
    (hk : IsCompact K) (f : E → V) (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) :
    ∃ L : ℝ≥0, LipschitzOnWith L f K := by
  have hx (x : E) (h : x ∈ K) (y : E) (h' : y ∈ K) :
      ∃ M : ℝ, ∀ᶠ z : E × E in 𝓝 (x,y), dist (f z.1) (f z.2) ≤ M * dist z.1 z.2 := by
    by_cases hxy : x = y
    · subst y
      obtain ⟨M,t,ht,hM⟩ := (hf x h).exists_lipschitzOnWith
      refine ⟨M,?_⟩
      rw [nhds_prod_eq]
      exact Filter.mem_of_superset (prod_mem_prod ht ht) fun z hz => hM.dist_le_mul _ hz.1 _ hz.2
    · have hpos := dist_pos.mpr hxy
      let M := dist (f x) (f y) / dist x y + 1
      have hc : ContinuousAt (fun z : E × E => dist (f z.1) (f z.2)) (x,y) :=
        ((hf x h).continuousAt.comp continuousAt_fst).dist
          ((hf y h').continuousAt.comp continuousAt_snd)
      have hc' : ContinuousAt (fun z : E × E => M * dist z.1 z.2) (x,y) := by fun_prop
      have he : dist (f x) (f y) < M * dist x y := by
        rw [show M = _ from rfl,add_mul,div_mul_cancel₀ _ hpos.ne',one_mul]
        exact lt_add_of_pos_right _ hpos
      exact ⟨M,(hc.eventually_lt hc' he).mono fun _ hl => hl.le⟩
  have hb : ∀ᶠ z : ℝ × E × E in (atTop : Filter ℝ) ×ˢ 𝓝ˢ (K ×ˢ K),
      dist (f z.2.1) (f z.2.2) ≤ z.1 * dist z.2.1 z.2.2 := by
    apply (hk.prod hk).mem_prod_nhdsSet_of_forall
    rintro ⟨x,y⟩ ⟨h,h'⟩
    obtain ⟨M,hm⟩ := hx x h y h'
    exact ((eventually_ge_atTop M).prod_mk hm).mono fun z hz =>
      hz.2.trans (mul_le_mul_of_nonneg_right hz.1 dist_nonneg)
  obtain ⟨L,hL⟩ := hb.curry.exists
  refine ⟨L.toNNReal,LipschitzOnWith.of_dist_le_mul fun x hx' y hy' => ?_⟩
  exact (hL.self_of_nhdsSet (x,y) ⟨hx',hy'⟩).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) dist_nonneg)

variable {C : Type} [Fintype C] {r : ℕ} (G : Groups C r)
    (F : Type) [Field F] [NumberField F]

/-- Read a real or complex component of the mixed space as a complex number. -/
def placeValue (v : InfinitePlace F) (z : mixedSpace F) : ℂ :=
  if h : v.IsReal then (z.1 ⟨v,h⟩ : ℂ) else z.2 ⟨v,not_isReal_iff_isComplex.mp h⟩

omit [NumberField F] in
theorem placeValue_norm (v : InfinitePlace F) (z : mixedSpace F) :
    ‖placeValue F v z‖ = normAtPlace v z := by
  unfold placeValue
  split_ifs with h
  · rw [Complex.norm_real,mixedEmbedding.normAtPlace_apply_of_isReal h]
  · rw [mixedEmbedding.normAtPlace_apply_of_isComplex (not_isReal_iff_isComplex.mp h)]

theorem placeValue_scaled (v : InfinitePlace F) (H : ℝ) (x : 𝓞 F) :
    placeValue F v (TileApprox.chart F (AmbientTile.scaled (RingOfIntegers.basis F) H x)) =
      (H : ℂ)⁻¹ * v.embedding (x : F) := by
  rw [TileApprox.chart_scaled,RingOfIntegers.coe_eq_algebraMap]
  unfold placeValue
  split_ifs with h
  · simp only [Prod.smul_fst,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_inv,
      mixedEmbedding.mixedEmbedding_apply_isReal,embedding_of_isReal_apply]
  · simp only [Prod.smul_snd,Pi.smul_apply,Complex.real_smul,Complex.ofReal_inv,
      mixedEmbedding.mixedEmbedding_apply_isComplex]

def ratio (x : C → Axis F → ℝ) (v : InfinitePlace F) : ℂ :=
  (∏ i ∈ G.a, placeValue F v (TileApprox.chart F (x i))) /
    (2 * ∏ i ∈ G.c, placeValue F v (TileApprox.chart F (x i)))

variable {F} (S : C → Finset (𝓞 F))

def argument (u : Row S) : F :=
  (∏ i ∈ G.a, ((u i).val : F)) / (2 * ∏ i ∈ G.c, ((u i).val : F))

theorem ratio_scaled (t : ℕ) (u : Row S) (v : InfinitePlace F) :
    G.ratio F (scaled S (height t) u) v = v.embedding (G.argument S u) := by
  have hn : (height t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  simp only [ratio,argument,scaled,placeValue_scaled,prod_mul_distrib,prod_const,G.ca,G.cc,
    map_div₀,map_mul,map_prod,map_ofNat]
  rw [mul_left_comm (2 : ℂ) ((height t : ℂ)⁻¹ ^ r),mul_div_mul_left _ _ (pow_ne_zero _ (inv_ne_zero hn))]

theorem smooth_ratio (x : C → Axis F → ℝ)
    (h : ∀ i ∈ G.c, ∀ v, normAtPlace v (TileApprox.chart F (x i)) ≠ 0) :
    ContDiffAt ℝ 1 (G.ratio F) x := by
  refine contDiffAt_pi.mpr fun v => ?_
  have hh (i : C) :
      ContDiffAt ℝ 1 (fun y : C → Axis F → ℝ => placeValue F v (TileApprox.chart F (y i))) x := by
    by_cases hv : v.IsReal
    · simp only [placeValue,dif_pos hv,← Complex.ofRealCLM_apply]
      fun_prop
    · simp only [placeValue,dif_neg hv]
      fun_prop
  have hp (U : Finset C) : ContDiffAt ℝ 1 (fun y : C → Axis F → ℝ =>
      ∏ i ∈ U, placeValue F v (TileApprox.chart F (y i))) x :=
    contDiffAt_prod (f := fun i (y : C → Axis F → ℝ) =>
      placeValue F v (TileApprox.chart F (y i))) fun i _ => hh i
  simp only [ratio,div_eq_mul_inv]
  refine (hp G.a).mul ((contDiffAt_const.mul (hp G.c)).inv ?_)
  exact mul_ne_zero (by norm_num) (prod_ne_zero_iff.mpr fun i hi =>
    norm_ne_zero_iff.mp (by rw [placeValue_norm]; exact h i hi v))

theorem ratio_lipschitz (P : Family (Axis F) C)
    (h : ∀ i, ∀ x ∈ P.Z i, ∀ v, normAtPlace v (TileApprox.chart F x) ≠ 0) :
    ∃ K : ℝ≥0, LipschitzOnWith K (G.ratio F) (Set.univ.pi P.Z) :=
  lipschitz_of_smooth (isCompact_univ_pi P.compact) _ fun x hx =>
    G.smooth_ratio x fun i _ => h i _ (Set.mem_univ_pi.mp hx i)

end DirectLabels.Groups
#print axioms DirectLabels.Groups.lipschitz_of_smooth
#print axioms DirectLabels.Groups.placeValue_scaled
#print axioms DirectLabels.Groups.ratio_scaled
#print axioms DirectLabels.Groups.smooth_ratio
#print axioms DirectLabels.Groups.ratio_lipschitz
