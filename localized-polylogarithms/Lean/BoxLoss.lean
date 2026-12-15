import Mathlib

/-!
# Uniform archimedean mass estimates for the tile construction

Zero extension of the density avoids any regularity assumption on the
boundary of the support. Rectangle tests admit an independent estimate
uniform in the endpoints and in the convention for including faces.
The coordinates use the supremum metric and ordinary product Lebesgue measure.
-/
noncomputable section
open MeasureTheory Set
open scoped NNReal Classical
namespace BoxLoss

section Loss
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {ρ : X → ℝ} {S K : Set X}

private theorem mass_le (hk : IsCompact K) (hs : S ⊆ K) (hm : MeasurableSet S)
    (hf : Continuous ρ) {c : ℝ} (hc : ∀ x ∈ S, ρ x ≤ c) :
    (∫ x in S, ρ x ∂μ) ≤ μ.real S * c := by
  have hfin : μ S ≠ ⊤ := ((measure_mono hs).trans_lt hk.measure_lt_top).ne
  have hi : IntegrableOn ρ S μ := (hf.continuousOn.integrableOn_compact hk).mono_set hs
  simpa only [setIntegral_const, smul_eq_mul] using
    setIntegral_mono_on hi (integrableOn_const hfin) hm hc

/-- Zero extension gives a mass estimate even if the boundary of Z has
positive volume. No normalization or smooth parametrization is needed. -/
theorem omitted {L : ℝ≥0} {h : ℝ} (hh : 0 ≤ h)
    (hk : IsCompact K) (hs : S ⊆ K) (hm : MeasurableSet S)
    (hf : LipschitzWith L ρ) {Z : Set X} (hz : ∀ y ∉ Z, ρ y = 0)
    (hbad : ∀ x ∈ S, ∃ y ∉ Z, dist x y ≤ h) :
    (∫ x in S, ρ x ∂μ) ≤ μ.real K * (L:ℝ) * h := by
  have hb (x : X) (hx : x ∈ S) : ρ x ≤ (L:ℝ) * h := by
    obtain ⟨y,hy,hd⟩ := hbad x hx
    have he := hf.dist_le_mul x y
    rw [Real.dist_eq, hz y hy, sub_zero] at he
    exact (le_abs_self _).trans (he.trans (mul_le_mul_of_nonneg_left hd L.coe_nonneg))
  rw [mul_assoc]
  exact (mass_le hk hs hm hf.continuous hb).trans (mul_le_mul_of_nonneg_right
    (measureReal_mono hs hk.measure_lt_top.ne) (by positivity))

/-- Any cover by small cells works. A cell is retained if its closure
lies in Z. Neither disjointness nor measurability of Z is needed. -/
theorem retained {L : ℝ≥0} {h : ℝ} (hh : 0 ≤ h)
    (hk : IsCompact K) (hs : S ⊆ K) (hm : MeasurableSet S)
    (hf : LipschitzWith L ρ) (hprob : (∫ x in K, ρ x ∂μ) = 1)
    {Z : Set X} (hz : ∀ y ∉ Z, ρ y = 0)
    {J : Type*} (cell : J → Set X) (cover : ∀ x ∈ Z, ∃ j, x ∈ cell j)
    (diam : ∀ j, ∀ x ∈ cell j, ∀ y ∈ cell j, dist x y ≤ h)
    (keep : ∀ j, closure (cell j) ⊆ Z → cell j ⊆ S) :
    1 - μ.real K * (L:ℝ) * h ≤ ∫ x in S, ρ x ∂μ := by
  have hb : ∀ x ∈ K \ S, ∃ y ∉ Z, dist x y ≤ h := by
    intro x hx
    by_cases hxZ : x ∈ Z
    · obtain ⟨j,hj⟩ := cover x hxZ
      obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp
        (show ¬closure (cell j) ⊆ Z from fun hc => hx.2 (keep j hc hj))
      refine ⟨y,hy',?_⟩
      have hin : cell j ⊆ {u | dist x u ≤ h} := fun u hu => diam j x hj u hu
      exact closure_minimal hin (isClosed_le (continuous_const.dist continuous_id') continuous_const) hy
    · exact ⟨x,hxZ,by simpa using hh⟩
  have hi : IntegrableOn ρ K μ := hf.continuous.continuousOn.integrableOn_compact hk
  have hu := setIntegral_union (disjoint_sdiff_left (s := S) (t := K)) hm
    (hi.mono_set diff_subset) (hi.mono_set hs)
  rw [diff_union_of_subset hs, hprob] at hu
  have hl := omitted (μ := μ) hh hk diff_subset (hk.measurableSet.diff hm) hf hz hb
  linarith

end Loss

variable {ι : Type*} [Fintype ι] {h R : ℝ}
    {ρ : (ι → ℝ) → ℝ} {S : Set (ι → ℝ)}

/-- A half-open cube in integral-basis coordinates. -/
def cube (a : ι → ℝ) (h : ℝ) := Set.univ.pi (fun i => Set.Ico (a i) (a i + h))

theorem cube_measurable (a : ι → ℝ) (h : ℝ) : MeasurableSet (cube a h) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem cube_volume (a : ι → ℝ) (hh : 0 ≤ h) :
    volume.real (cube a h) = h ^ Fintype.card ι := by
  rw [measureReal_def, cube, Real.volume_pi_Ico_toReal
    (show a ≤ fun i => a i + h from fun _ => le_add_of_nonneg_right hh)]
  simp

theorem diameter (a : ι → ℝ) (hh : 0 ≤ h) {x y : ι → ℝ}
    (hx : x ∈ cube a h) (hy : y ∈ cube a h) : dist x y ≤ h := by
  apply (dist_pi_le_iff hh).mpr
  intro i
  obtain ⟨h₁,h₂⟩ := (mem_univ_pi.mp hx i : x i ∈ Ico (a i) (a i + h))
  obtain ⟨h₃,h₄⟩ := (mem_univ_pi.mp hy i : y i ∈ Ico (a i) (a i + h))
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith

theorem cube_mass (a : ι → ℝ) (hh : 0 ≤ h) (hf : Continuous ρ)
    {B : ℝ} (hB : ∀ x ∈ cube a h, ρ x ≤ B) :
    (∫ x in cube a h, ρ x) ≤ B * h ^ Fintype.card ι := by
  have hs : cube a h ⊆ Icc a (fun i => a i + h) :=
    fun _ hx => ⟨fun i => (mem_univ_pi.mp hx i).1, fun i => (mem_univ_pi.mp hx i).2.le⟩
  have hu := mass_le (μ := volume) isCompact_Icc hs (cube_measurable _ _) hf hB
  rwa [cube_volume a hh,mul_comm] at hu


/-- A coordinate slab of thickness 2h within the other ambient intervals. -/
def slab (i : ι) (u R h : ℝ) : Set (ι → ℝ) :=
  Icc (fun j => if j = i then u-h else -R) (fun j => if j = i then u+h else R)

theorem slab_volume (i : ι) (u : ℝ) (hR : 0 ≤ R) (hh : 0 ≤ h) :
    volume.real (slab i u R h) = 2*h*(2*R)^(Fintype.card ι - 1) := by
  have hle : (fun j => if j = i then u-h else -R) ≤
      (fun j => if j = i then u+h else R) := by
    intro j
    dsimp
    split <;> linarith
  rw [measureReal_def, slab, Real.volume_Icc_pi_toReal hle,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hu : ∀ j ∈ Finset.univ.erase i,
      (if j = i then u+h else R) - (if j = i then u-h else -R) = 2*R := by
    intro j hj
    rw [if_neg (Finset.mem_erase.mp hj).1, if_neg (Finset.mem_erase.mp hj).1]
    ring
  rw [Finset.prod_eq_pow_card hu, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, if_pos rfl, if_pos rfl]
  ring

omit [Fintype ι] in
theorem mem_slab {x : ι → ℝ} (hx : ∀ i, |x i| ≤ R)
    {i : ι} {u : ℝ} (hu : |x i - u| ≤ h) : x ∈ slab i u R h := by
  rw [abs_le] at hu
  constructor
  · intro j
    dsimp
    split
    · next hji => subst j; linarith
    · exact (abs_le.mp (hx j)).1
  · intro j
    dsimp
    split
    · next hji => subst j; linarith
    · exact (abs_le.mp (hx j)).2

/-- Any subset of the closed rectangle containing its coordinatewise
open interior. This allows all face conventions, including degenerate boxes. -/
structure Rectangle (D : Set (ι → ℝ)) (a b : ι → ℝ) : Prop where
  inside : D ⊆ Icc a b
  inner : (Set.univ.pi fun i => Ioo (a i) (b i)) ⊆ D

def boundaryBoxes (a b : ι → ℝ) (R h : ℝ) : Set (ι → ℝ) :=
  ⋃ i, slab i (a i) R h ∪ slab i (b i) R h

theorem compact_boundary (a b : ι → ℝ) (R h : ℝ) : IsCompact (boundaryBoxes a b R h) :=
  isCompact_iUnion fun _ => isCompact_Icc.union isCompact_Icc

theorem boundary_volume (a b : ι → ℝ) (hR : 0 ≤ R) (hh : 0 ≤ h) :
    volume.real (boundaryBoxes a b R h) ≤
    4 * Fintype.card ι * (2*R)^(Fintype.card ι - 1) * h := by
  calc
    _ ≤ ∑ i, (volume.real (slab i (a i) R h) + volume.real (slab i (b i) R h)) :=
      (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun _ _ =>
        measureReal_union_le _ _)
    _ = _ := by
      simp only [slab_volume _ _ hR hh,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      ring

theorem Rectangle.near {D : Set (ι → ℝ)} {a b x y z : ι → ℝ} (hd : Rectangle D a b)
    (hx : ∀ i, |x i| ≤ R) (hy : y ∈ D) (hz : z ∉ D)
    (hxy : dist x y ≤ h) (hxz : dist x z ≤ h) : x ∈ boundaryBoxes a b R h := by
  have hbad : ¬∀ i, a i < z i ∧ z i < b i := fun hi => hz (hd.inner (mem_univ_pi.mpr hi))
  obtain ⟨i,hi⟩ := not_forall.mp hbad
  have hy₁ := (hd.inside hy).1 i
  have hy₂ := (hd.inside hy).2 i
  have h₁ := (dist_le_pi_dist x y i).trans hxy
  have h₂ := (dist_le_pi_dist x z i).trans hxz
  rw [Real.dist_eq, abs_le] at h₁ h₂
  refine mem_iUnion.mpr ⟨i, ?_⟩
  rcases not_and_or.mp hi with hi | hi
  · left
    apply mem_slab hx
    rw [abs_le]
    constructor <;> linarith
  · right
    apply mem_slab hx
    rw [abs_le]
    constructor <;> linarith

/-- The mass of any family of disjoint small cells crossing the rectangle
is bounded uniformly in both the rectangle and the number of cells. -/
theorem crossing {D : Set (ι → ℝ)} {a b : ι → ℝ} (hd : Rectangle D a b)
    (hR : 0 ≤ R) (hh : 0 ≤ h) (hf : Continuous ρ) {B : ℝ} (hb : 0 ≤ B)
    {J : Type*} (T : Finset J) (cell : J → Set (ι → ℝ))
    (hmeas : ∀ j ∈ T, MeasurableSet (cell j)) (hdis : Set.PairwiseDisjoint (↑T) cell)
    (hambient : ∀ j ∈ T, ∀ x ∈ cell j, ∀ i, |x i| ≤ R)
    (hbound : ∀ j ∈ T, ∀ x ∈ cell j, ρ x ≤ B)
    (hdiam : ∀ j ∈ T, ∀ x ∈ cell j, ∀ y ∈ cell j, dist x y ≤ h)
    (hcross : ∀ j ∈ T, (∃ y ∈ cell j, y ∈ D) ∧ (∃ z ∈ cell j, z ∉ D)) :
    (∑ j ∈ T, ∫ x in cell j, ρ x) ≤
    4 * Fintype.card ι * (2*R)^(Fintype.card ι - 1) * h * B := by
  have hK := compact_boundary a b R h
  have hsub (j : J) (hj : j ∈ T) : cell j ⊆ boundaryBoxes a b R h := by
    intro x hx
    obtain ⟨⟨y,hy,hy'⟩,⟨z,hz,hz'⟩⟩ := hcross j hj
    exact hd.near (hambient j hj x hx) hy' hz' (hdiam j hj x hx y hy) (hdiam j hj x hx z hz)
  have hi : IntegrableOn ρ (boundaryBoxes a b R h) volume :=
    hf.continuousOn.integrableOn_compact hK
  rw [← integral_biUnion_finset T hmeas hdis (fun j hj => hi.mono_set (hsub j hj))]
  have hu : (⋃ j ∈ T, cell j) ⊆ boundaryBoxes a b R h :=
    iUnion₂_subset hsub
  have hsmall : ∀ x ∈ (⋃ j ∈ T, cell j), ρ x ≤ B := by
    intro x hx
    obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hx
    exact hbound j hj x hxj
  refine (mass_le hK hu (T.measurableSet_biUnion hmeas) hf hsmall).trans ?_
  exact mul_le_mul_of_nonneg_right
    ((measureReal_mono hu hK.measure_lt_top.ne).trans (boundary_volume a b hR hh)) hb

/-- Any bounded-density measure on the ambient ball has uniform mass O(h)
on the set of points simultaneously close to W and its complement. -/
theorem strip {μ : Measure (ι → ℝ)} {D : ℝ} {W : Set (ι → ℝ)} {a b : ι → ℝ}
    (hd : Rectangle W a b) (hR : 0 ≤ R) (hh : 0 ≤ h) (hD : 0 ≤ D)
    (hvol : ∀ s, MeasurableSet s → s ⊆ Metric.closedBall 0 R → μ.real s ≤ D * volume.real s)
    (hm : MeasurableSet S) (hs : S ⊆ Metric.closedBall 0 R)
    (hcross : ∀ x ∈ S, (∃ y ∈ W, dist x y ≤ h) ∧ (∃ z ∉ W, dist x z ≤ h)) :
    μ.real S ≤ D * (4 * Fintype.card ι * (2*R)^(Fintype.card ι - 1)) * h := by
  have hu : S ⊆ boundaryBoxes a b R h := by
    intro x hx
    obtain ⟨⟨y,hy,hxy⟩,⟨z,hz,hxz⟩⟩ := hcross x hx
    refine hd.near ?_ hy hz hxy hxz
    intro i
    have hi := (dist_le_pi_dist x (0 : ι → ℝ) i).trans (Metric.mem_closedBall.mp (hs hx))
    simpa only [Real.dist_eq, Pi.zero_apply, sub_zero] using hi
  rw [mul_assoc D]
  exact (hvol S hm hs).trans (mul_le_mul_of_nonneg_left
    ((measureReal_mono hu (compact_boundary a b R h).measure_lt_top.ne).trans
      (boundary_volume a b hR hh)) hD)

end BoxLoss
#print axioms BoxLoss.omitted
#print axioms BoxLoss.retained
#print axioms BoxLoss.cube_volume
#print axioms BoxLoss.diameter
#print axioms BoxLoss.cube_mass
#print axioms BoxLoss.slab_volume
#print axioms BoxLoss.boundary_volume
#print axioms BoxLoss.Rectangle.near
#print axioms BoxLoss.crossing
#print axioms BoxLoss.strip
