import Mathlib

/-!
# Exact splitting of source laws for discrete transport

The first part adapts the earlier WeightFive.SplitCells construction.
The second derives the slicing coordinate for every atomless standard Borel
probability, corrects arbitrary finite weights by their cell totals, and
constructs a measurable map for each coordinate and the whole product.

A bounded, measurable real coordinate with null level sets allows one to
slice every measurable set at any prescribed mass. This implies the
finite splitting step in a cell transport construction. The pieces cover
the entire source, including exceptional null points.
-/

noncomputable section
namespace CellTransport
open MeasureTheory Filter Topology
section Slicing

variable {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    (t : Z → ℝ) (ht : Measurable t) (bounds : ∀ z, 0 ≤ t z ∧ t z ≤ 1)
    (atom : ∀ c, μ {z | t z = c} = 0)
    {A : Set Z}

include ht atom in
/-- For each fixed threshold the indicator is locally constant in
that threshold at almost every source point. -/
theorem slice_continuous (hA : MeasurableSet A) :
    Continuous fun x : ℝ => μ.real (A ∩ {z | t z ≤ x}) := by
  let S (x : ℝ) := A ∩ {z | t z ≤ x}
  let f (x : ℝ) : Z → ℝ := (S x).indicator 1
  have meas (x : ℝ) : MeasurableSet (S x) := hA.inter (measurableSet_le ht measurable_const)
  have eq : (fun x : ℝ => μ.real (A ∩ {z | t z ≤ x})) = fun x => ∫ z, f x z ∂μ := by
    funext x
    exact (integral_indicator_one (μ := μ) (meas x)).symm
  rw [eq, continuous_iff_continuousAt]
  intro c
  refine continuousAt_of_dominated (F := f) (bound := fun _ => 1) ?_ ?_
    (integrable_const _) ?_
  · exact Eventually.of_forall fun x =>
      (Measurable.indicator (measurable_const (a := (1 : ℝ))) (meas x)).aestronglyMeasurable
  · refine Eventually.of_forall fun x => Eventually.of_forall fun z => ?_
    by_cases hz : z ∈ S x <;> simp [f, hz]
  · have ha : ∀ᵐ z ∂μ, t z ≠ c := by
      rw [ae_iff]
      simpa only [not_not] using atom c
    filter_upwards [ha] with z hz
    refine (continuousAt_const (y := f c z)).congr ?_
    rcases lt_or_gt_of_ne hz with h | h
    · filter_upwards [eventually_gt_nhds h] with x hx
      by_cases hA₀ : z ∈ A <;> simp [f, S, hA₀, h.le, hx.le]
    · filter_upwards [eventually_lt_nhds h] with x hx
      simp [f, S, not_le.mpr h, not_le.mpr hx]

include ht bounds atom

/-- Slice a measurable set by a threshold between −1 and 1. -/
theorem exists_part (hA : MeasurableSet A) {r : ℝ} (hr : 0 ≤ r) (hle : r ≤ μ.real A) :
    ∃ B ⊆ A, MeasurableSet B ∧ μ.real B = r := by
  have hc := slice_continuous μ t ht atom hA
  have low : A ∩ {z | t z ≤ -1} = ∅ := by
    exact Set.eq_empty_of_forall_notMem fun z hz =>
      (show ¬ t z ≤ -1 from not_le.mpr (lt_of_lt_of_le (by norm_num) (bounds z).1)) hz.2
  have high : A ∩ {z | t z ≤ 1} = A :=
    Set.inter_eq_self_of_subset_left fun z _ => (bounds z).2
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num)
    hc.continuousOn (show r ∈ Set.Icc (μ.real (A ∩ {z | t z ≤ -1}))
        (μ.real (A ∩ {z | t z ≤ 1})) by
      rw [low, high, measureReal_empty]; exact ⟨hr,hle⟩)
  exact ⟨_, Set.inter_subset_left, hA.inter (measurableSet_le ht measurable_const), hx⟩

variable {α C : Type*} [MeasurableSpace α]

/-- Within one source cell, successive cuts assign exactly the
requested atom masses. The last atom receives the whole remainder. -/
theorem split (w : α → ℝ) (hw : ∀ a, 0 < w a) (s : Finset α)
    (hs : s.Nonempty) (hA : MeasurableSet A) (mass : ∑ a ∈ s, w a = μ.real A) :
    ∃ T : Z → α, Measurable T ∧ (∀ z ∈ A, T z ∈ s) ∧
      ∀ a ∈ s, μ.real (A ∩ {z | T z = a}) = w a := by
  classical
  induction hs using Finset.Nonempty.cons_induction generalizing A with
  | singleton a =>
    refine ⟨fun _ => a, measurable_const, fun z _ => Finset.mem_singleton_self _, ?_⟩
    intro b hb
    obtain rfl := Finset.mem_singleton.mp hb
    simpa using mass.symm
  | cons a s ha _ ih =>
    rw [Finset.sum_cons] at mass
    have hle : w a ≤ μ.real A := by
      rw [← mass]
      exact le_add_of_nonneg_right (Finset.sum_nonneg (fun x _ => (hw x).le))
    obtain ⟨B, sub, hB, eq⟩ := exists_part μ t ht bounds atom hA (hw a).le hle
    have rest : ∑ b ∈ s, w b = μ.real (A \ B) := by
      rw [measureReal_diff sub hB, eq, ← mass, add_sub_cancel_left]
    obtain ⟨T, hT, mem, vals⟩ := ih (hA.diff hB) rest
    let U (z : Z) := if z ∈ B then a else T z
    refine ⟨U, Measurable.ite hB measurable_const hT, ?_, ?_⟩
    · intro z hz
      by_cases hb : z ∈ B
      · exact Finset.mem_cons.mpr (Or.inl (if_pos hb))
      · exact Finset.mem_cons.mpr (Or.inr (by simpa only [U, if_neg hb] using mem z ⟨hz,hb⟩))
    · intro b hb
      rcases Finset.mem_cons.mp hb with rfl | bs
      · have cut : A ∩ {z | U z = b} = B := by
          ext z
          constructor
          · rintro ⟨h₁,h₂⟩
            by_contra hn
            have hu : T z = b := (if_neg hn).symm.trans h₂
            exact ha (hu ▸ mem z ⟨h₁,hn⟩)
          · intro hz
            exact ⟨sub hz, if_pos hz⟩
        rwa [cut]
      · have hne : a ≠ b := by rintro rfl; exact ha bs
        have cut : A ∩ {z | U z = b} = (A \ B) ∩ {z | T z = b} := by
          ext z
          by_cases hz : z ∈ B <;> simp [U, hz, hne]
        rw [cut]
        exact vals b bs

variable [Fintype α] [MeasurableSingletonClass α] [DecidableEq C]

/-- A finite law with exactly the right cell totals is the pushforward
of the source along a measurable map respecting cell membership pointwise. -/
theorem transport (c : Z → C) (hc : ∀ j, MeasurableSet {z | c z = j})
    (b : α → C) (w : α → ℝ) (hw : ∀ a, 0 < w a)
    (mass : ∀ j, ∑ a ∈ Finset.univ.filter (fun a => b a = j), w a = μ.real {z | c z = j})
    (pos : ∀ j, 0 < μ.real {z | c z = j}) :
    ∃ T : Z → α, Measurable T ∧ (∀ a, μ.real {z | T z = a} = w a) ∧
      ∀ z, b (T z) = c z := by
  classical
  let s (j : C) := Finset.univ.filter (fun a => b a = j)
  have ne (j : C) : (s j).Nonempty := by
    by_contra hn
    have h0 : ∑ a ∈ s j, w a = 0 := by rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty]
    exact (pos j).ne' ((mass j).symm.trans h0)
  choose U hU mem vals using fun j => split μ t ht bounds atom w hw (s j) (ne j) (hc j) (mass j)
  let T (z : Z) := U (c z) z
  have cell (z : Z) : b (T z) = c z :=
    (Finset.mem_filter.mp (mem (c z) z rfl)).2
  have fiber (a : α) : {z | T z = a} = {z | c z = b a} ∩ {z | U (b a) z = a} := by
    ext z
    constructor
    · intro hz
      have h : c z = b a := (cell z).symm.trans (congrArg b hz)
      exact ⟨h, by rw [Set.mem_setOf, ← h]; exact hz⟩
    · rintro ⟨h, h'⟩
      change c z = b a at h
      change U (c z) z = a
      rw [h]
      exact h'
  refine ⟨T, measurable_to_countable ?_, ?_, cell⟩
  · intro z
    change MeasurableSet {y | T y = T z}
    rw [fiber]
    exact (hc _).inter (hU _ (measurableSet_singleton _))
  · intro a
    rw [fiber]
    exact vals _ a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)


end Slicing

section Corrected
open Finset

variable {Z α C : Type*} [MeasurableSpace Z] [StandardBorelSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] [NoAtoms μ]

omit [IsProbabilityMeasure μ] in
/-- A measurable coordinate in [0,1] with no atoms, even if no preferred
Euclidean coordinate is specified. -/
theorem slicing_coordinate :
    ∃ t : Z → ℝ, Measurable t ∧ (∀ z, 0 ≤ t z ∧ t z ≤ 1) ∧
      ∀ c, μ {z | t z = c} = 0 := by
  obtain ⟨f,hf⟩ := exists_measurableEmbedding_real Z
  let t := fun z => Real.arctan (f z) / Real.pi + 1/2
  have hp := Real.pi_pos
  have hin : Function.Injective t := by
    intro z u h
    apply hf.injective
    apply Real.arctan_injective
    exact (div_left_inj' hp.ne').mp (add_right_cancel h)
  refine ⟨t, ((Real.continuous_arctan.measurable.comp hf.measurable).div_const _).add_const _, ?_, ?_⟩
  · intro z
    have h1 : -(1/2 : ℝ) ≤ Real.arctan (f z) / Real.pi :=
      (le_div_iff₀ hp).mpr (by linarith [Real.neg_pi_div_two_lt_arctan (f z)])
    have h2 : Real.arctan (f z) / Real.pi ≤ 1/2 :=
      (div_le_iff₀ hp).mpr (by linarith [Real.arctan_lt_pi_div_two (f z)])
    dsimp [t]
    constructor <;> linarith
  · intro c
    by_cases h : ∃ z, t z = c
    · obtain ⟨z,rfl⟩ := h
      have hset : {u | t u = t z} = {z} := by ext u; exact hin.eq_iff
      rw [hset, measure_singleton]
    · rw [Set.eq_empty_of_forall_notMem (s := {z | t z = c}) (fun z hz => h ⟨z,hz⟩),
        measure_empty]

variable [Fintype α] [DecidableEq C]

def cellMass (b : α → C) (w : α → ℝ) (j : C) :=
  ∑ a ∈ univ.filter (fun a => b a = j), w a

def corrected (c : Z → C) (b : α → C) (w : α → ℝ) (a : α) :=
  w a * (μ.real {z | c z = b a} / cellMass b w (b a))

variable [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Correcting cell totals makes the target measure an exact pushforward. -/
theorem corrected_transport (c : Z → C) (hc : ∀ j, MeasurableSet {z | c z = j})
    (b : α → C) (w : α → ℝ) (hw : ∀ a, 0 < w a)
    (pos : ∀ j, 0 < μ.real {z | c z = j}) (mass : ∀ j, 0 < cellMass b w j) :
    ∃ T : Z → α, Measurable T ∧ (∀ z, b (T z) = c z) ∧
      (∀ a, (μ.map T).real {a} = corrected μ c b w a) ∧
      (∀ a, 0 < (μ.map T).real {a}) ∧
      ∀ a, w a / (μ.map T).real {a} = cellMass b w (b a) / μ.real {z | c z = b a} := by
  have hw' (a : α) : 0 < corrected μ c b w a :=
    mul_pos (hw a) (div_pos (pos _) (mass _))
  have eq (j : C) : ∑ a ∈ univ.filter (fun a => b a = j), corrected μ c b w a =
      μ.real {z | c z = j} := by
    calc
      _ = cellMass b w j * (μ.real {z | c z = j} / cellMass b w j) := by
        unfold cellMass
        rw [sum_mul]
        refine sum_congr rfl fun a ha => ?_
        unfold corrected cellMass
        rw [(mem_filter.mp ha).2]
      _ = _ := mul_div_cancel₀ _ (mass j).ne'
  obtain ⟨t,ht,hbounds,hatom⟩ := slicing_coordinate μ
  obtain ⟨T,hT,hfiber,hcell⟩ := transport μ t ht hbounds hatom c hc b
    (corrected μ c b w) hw' eq pos
  have hmap (a : α) : (μ.map T).real {a} = corrected μ c b w a := by
    rw [map_measureReal_apply hT (measurableSet_singleton _)]
    exact hfiber a
  refine ⟨T,hT,hcell,hmap,fun a => (hmap a).symm ▸ hw' a,?_⟩
  intro a
  rw [hmap, corrected]
  have h1 := hw a
  have h2 := mass (b a)
  have h3 := pos (b a)
  field_simp

end Corrected

section Product

open Finset

variable {I : Type*}

/-- A product estimate with no dependence on the sizes of individual atoms. -/
theorem product_error {δ : ℝ} (hδ : 0 ≤ δ) (f : I → ℝ) (h : ∀ i, |f i - 1| ≤ δ)
    (s : Finset I) : |(∏ i ∈ s, f i) - 1| ≤ (1+δ)^s.card - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi]
    have h1 : |f i| ≤ 1 + δ := by
      obtain ⟨h2,h3⟩ := abs_le.mp (h i)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    calc
      _ = |f i * ((∏ j ∈ s, f j) - 1) + (f i - 1)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ (1 + δ) * ((1 + δ) ^ s.card - 1) + δ := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul h1 ih (abs_nonneg _) (by linarith)) (h i)
      _ = _ := by rw [pow_succ]; ring

variable [Fintype I] [DecidableEq I] {Z α C : I → Type*}
    [∀ i, MeasurableSpace (Z i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)]
    (μ : ∀ i, Measure (Z i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- A tuple with some of its entries prescribed. -/
def cylinder (s : Finset I) (y : ∀ i, α i) : Set (∀ i, α i) :=
  Set.univ.pi (fun i => if i ∈ s then {y i} else Set.univ)

def joint (T : ∀ i, Z i → α i) : (∀ i, Z i) → (∀ i, α i) := fun z i => T i (z i)

omit [Fintype I] [DecidableEq I] [∀ i, MeasurableSingletonClass (α i)] in
theorem joint_measurable (T : ∀ i, Z i → α i) (hT : ∀ i, Measurable (T i)) :
    Measurable (joint T) :=
  measurable_pi_lambda _ fun i => (hT i).comp (measurable_pi_apply i)

omit [DecidableEq I] [∀ i, MeasurableSingletonClass (α i)] in
theorem joint_atom (T : ∀ i, Z i → α i) (hT : ∀ i, Measurable (T i)) (y : ∀ i, α i) :
    ((Measure.pi μ).map (joint T)).real {y} = ∏ i, ((μ i).map (T i)).real {y i} := by
  unfold joint
  rw [measureReal_def, Measure.pi_map_pi (f := T) (fun i => (hT i).aemeasurable),
    ← Set.univ_pi_singleton y, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

omit [∀ i, MeasurableSingletonClass (α i)] in
theorem joint_cylinder (T : ∀ i, Z i → α i) (hT : ∀ i, Measurable (T i))
    (s : Finset I) (y : ∀ i, α i) :
    ((Measure.pi μ).map (joint T)).real (cylinder s y) =
      ∏ i ∈ s, ((μ i).map (T i)).real {y i} := by
  haveI : ∀ i, IsProbabilityMeasure ((μ i).map (T i)) :=
    fun i => ⟨by rw [Measure.map_apply (hT i) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  unfold joint
  rw [measureReal_def, Measure.pi_map_pi (f := T) (fun i => (hT i).aemeasurable),
    cylinder, Measure.pi_pi, ENNReal.toReal_prod]
  apply Eq.trans (b := ∏ i, if i ∈ s then ((μ i).map (T i)).real {y i} else 1)
  · refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ s <;> simp [hi, measureReal_def]
  · rw [← Finset.prod_filter]
    simp

variable [∀ i, StandardBorelSpace (Z i)] [∀ i, PseudoMetricSpace (Z i)]
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (C i)] [∀ i, NoAtoms (μ i)]

/-- A coordinatewise map with uniform control on every nonempty or empty
marginal. Both the displacement and the mass identities hold pointwise. -/
theorem product_transport (c : ∀ i, Z i → C i) (hc : ∀ i j, MeasurableSet {z | c i z = j})
    (d : ∀ i, α i → Z i) (w : ∀ i, α i → ℝ) (hw : ∀ i a, 0 < w i a)
    {ρ δ : ℝ} (hδ : 0 ≤ δ) (diam : ∀ i z u, c i z = c i u → dist z u ≤ ρ)
    (pos : ∀ i j, 0 < (μ i).real {z | c i z = j})
    (mass : ∀ i j, 0 < cellMass (c i ∘ d i) (w i) j)
    (close : ∀ i j, |cellMass (c i ∘ d i) (w i) j / (μ i).real {z | c i z = j} - 1| ≤ δ) :
    ∃ T : ∀ i, Z i → α i, (∀ i, Measurable (T i)) ∧
      (∀ i z, dist (d i (T i z)) z ≤ ρ) ∧
      (∀ i a, ((μ i).map (T i)).real {a} = corrected (μ i) (c i) (c i ∘ d i) (w i) a) ∧
      Measurable (joint T) ∧ (∀ y, 0 < ((Measure.pi μ).map (joint T)).real {y}) ∧
      ∀ (s : Finset I) (y : ∀ i, α i),
        |(∏ i ∈ s, w i (y i)) / ((Measure.pi μ).map (joint T)).real (cylinder s y) - 1| ≤
          (1+δ)^(Fintype.card I) - 1 := by
  choose T hT hcell hval hpos hratio using fun i =>
    corrected_transport (μ i) (c i) (hc i) (c i ∘ d i) (w i) (hw i) (pos i) (mass i)
  refine ⟨T,hT,fun i z => diam i _ _ (hcell i z),hval,joint_measurable T hT,?_,?_⟩
  · intro y
    rw [joint_atom μ T hT]
    exact prod_pos fun i _ => hpos i _
  · intro s y
    rw [joint_cylinder μ T hT, ← prod_div_distrib]
    refine le_trans (product_error hδ _ ?_ s) ?_
    · intro i
      rw [hratio]
      exact close i _
    · exact sub_le_sub (pow_le_pow_right₀ (by linarith) (card_le_univ s)) le_rfl

end Product

section Weak

/-- Weak convergence makes all cell masses positive and their relative
errors uniformly small on a fixed finite partition with null boundaries. -/
theorem eventually_cells {Z C H : Type*} [MeasurableSpace Z] [PseudoMetricSpace Z]
    [OpensMeasurableSpace Z] [Finite C]
    (μ : ProbabilityMeasure Z) (ν : H → ProbabilityMeasure Z) {L : Filter H}
    (lim : Tendsto ν L (𝓝 μ)) (c : Z → C)
    (pos : ∀ j, 0 < (μ : Measure Z).real {z | c z = j})
    (bdry : ∀ j, (μ : Measure Z) (frontier {z | c z = j}) = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in L, ∀ j, 0 < (ν n : Measure Z).real {z | c z = j} ∧
      |(ν n : Measure Z).real {z | c z = j} / (μ : Measure Z).real {z | c z = j} - 1| ≤ δ := by
  rw [eventually_all]
  intro j
  let D := {z | c z = j}
  have ht : Tendsto (fun n => (ν n : Measure Z).real D) L (𝓝 ((μ : Measure Z).real D)) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' lim (bdry j))
  have hp : 0 < (μ : Measure Z).real D := pos j
  have hu := ((ht.div_const ((μ : Measure Z).real D)).sub (tendsto_const_nhds (x := 1))).abs
  rw [div_self hp.ne', sub_self, abs_zero] at hu
  filter_upwards [ht.eventually_const_lt hp, hu.eventually_lt_const hδ] with n hn he
  exact ⟨hn,he.le⟩

theorem small_product_error (m : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ (1 + δ)^m - 1 ≤ ε := by
  have ht : Tendsto (fun δ : ℝ => (1 + δ)^m - 1) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Continuous (fun δ : ℝ => (1 + δ)^m - 1) := by fun_prop
    simpa using (h.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have hp : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,h⟩ := (hp.and (ht.eventually_lt_const he)).exists
  exact ⟨δ,hδ,h.le⟩

open Finset

theorem cellMass_eq {Z α C : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [Fintype α] [DecidableEq C] (ν : Measure Z) [IsProbabilityMeasure ν] (c : Z → C)
    (d : α → Z) (inj : Function.Injective d) (supp : ∀ᵐ z ∂ν, z ∈ Set.range d) (j : C) :
    cellMass (c ∘ d) (fun a => ν.real {d a}) j = ν.real {z | c z = j} := by
  let s := univ.filter (fun a => c (d a) = j)
  have dis : (s : Set α).PairwiseDisjoint (fun a => ({d a} : Set Z)) := by
    intro x _ y _ hne
    exact Set.disjoint_singleton.mpr (inj.ne hne)
  change (∑ a ∈ s, ν.real {d a}) = _
  rw [← measureReal_biUnion_finset dis (fun _ _ => measurableSet_singleton _)]
  apply measureReal_congr
  filter_upwards [supp] with z hz
  obtain ⟨a,rfl⟩ := hz
  apply propext
  change (d a ∈ ⋃ b ∈ s, ({d b} : Set Z)) ↔ c (d a) = j
  simp [s,inj.eq_iff]

/-- The supports and their cardinalities may vary arbitrarily with the parameter.
The partition is fixed. No lower bound on any individual discrete atom is used. -/
theorem eventually_transport {I H : Type*} [Fintype I] [DecidableEq I]
    {Z : I → Type*} [∀ i, MeasurableSpace (Z i)] [∀ i, StandardBorelSpace (Z i)]
    [∀ i, PseudoMetricSpace (Z i)] [∀ i, OpensMeasurableSpace (Z i)]
    {C : I → Type*} [∀ i, Finite (C i)] [∀ i, DecidableEq (C i)]
    {α : H → I → Type*} [∀ n i, Fintype (α n i)] [∀ n i, MeasurableSpace (α n i)]
    [∀ n i, MeasurableSingletonClass (α n i)]
    {L : Filter H} (μ : ∀ i, ProbabilityMeasure (Z i))
    [∀ i, NoAtoms (μ i : Measure (Z i))]
    (ν : H → ∀ i, ProbabilityMeasure (Z i))
    (lim : ∀ i, Tendsto (fun n => ν n i) L (𝓝 (μ i)))
    (d : ∀ n i, α n i → Z i)
    (inj : ∀ n i, Function.Injective (d n i))
    (supp : ∀ n i, ∀ᵐ z ∂(ν n i : Measure (Z i)), z ∈ Set.range (d n i))
    (hw : ∀ n i a, 0 < (ν n i : Measure (Z i)).real {d n i a})
    (c : ∀ i, Z i → C i) (hc : ∀ i j, MeasurableSet {z | c i z = j})
    (pos : ∀ i j, 0 < (μ i : Measure (Z i)).real {z | c i z = j})
    (bdry : ∀ i j, (μ i : Measure (Z i)) (frontier {z | c i z = j}) = 0)
    {ρ ε : ℝ} (diam : ∀ i z u, c i z = c i u → dist z u ≤ ρ) (he : 0 < ε) :
    ∀ᶠ n in L, ∃ T : ∀ i, Z i → α n i, (∀ i, Measurable (T i)) ∧
      (∀ i z, dist (d n i (T i z)) z ≤ ρ) ∧
      Measurable (joint T) ∧
      (∀ y, 0 < ((Measure.pi fun i => (μ i : Measure (Z i))).map (joint T)).real {y}) ∧
      ∀ (s : Finset I) (y : ∀ i, α n i),
        |(∏ i ∈ s, (ν n i : Measure (Z i)).real {d n i (y i)}) /
          ((Measure.pi fun i => (μ i : Measure (Z i))).map (joint T)).real (cylinder s y) - 1| ≤ ε := by
  obtain ⟨δ,hδ,hsmall⟩ := small_product_error (Fintype.card I) he
  have good := eventually_all.mpr fun i =>
    eventually_cells (μ i) (fun n => ν n i) (lim i) (c i) (pos i) (bdry i) hδ
  filter_upwards [good] with n h
  let w := fun i a => (ν n i : Measure (Z i)).real {d n i a}
  have eq (i : I) (j : C i) : cellMass (c i ∘ d n i) (w i) j =
      (ν n i : Measure (Z i)).real {z | c i z = j} :=
    cellMass_eq _ (c i) (d n i) (inj n i) (supp n i) j
  obtain ⟨T,hT,hdisp,_,hmeas,hmass,hratio⟩ := product_transport
    (fun i => (μ i : Measure (Z i))) c hc (d n) w (hw n) hδ.le diam pos
    (fun i j => by rw [eq]; exact (h i j).1) (fun i j => by rw [eq]; exact (h i j).2)
  exact ⟨T,hT,hdisp,hmeas,hmass,fun s y => (hratio s y).trans hsmall⟩

end Weak

/-- The numerator may be signed. The uniform bound applies to the
original quotient, with no relative bound on the numerator. -/
theorem kernel_discrepancy {v m m' K K' ω e B ε : ℝ}
    (hm : 0 < m) (hr : |m / m' - 1| ≤ ε) (hb : |v / m| ≤ B)
    (hk : |K - K'| ≤ ω) (he : |K' - v / m| ≤ e) :
    |K - v / m'| ≤ ω + e + B * ε := by
  have h : v / m * (m / m') = v / m' := by
    rw [← mul_div_assoc, div_mul_cancel₀ _ hm.ne']
  calc
    _ = |(K - K' + (K' - v / m)) - (v / m * (m / m' - 1))| := by
      rw [mul_sub, h, mul_one]
      congr 1
      ring
    _ ≤ _ := abs_sub _ _
    _ ≤ ω + e + B * ε := by
      rw [abs_mul]
      exact add_le_add ((abs_add_le _ _).trans (add_le_add hk he))
        (mul_le_mul hb hr (abs_nonneg _) ((abs_nonneg _).trans hb))

end CellTransport

#print axioms CellTransport.corrected_transport
#print axioms CellTransport.product_transport
#print axioms CellTransport.eventually_transport
#print axioms CellTransport.kernel_discrepancy
