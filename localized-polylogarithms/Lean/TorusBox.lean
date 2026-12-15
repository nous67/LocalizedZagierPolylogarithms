import FourierCount

/-!
# Translated coordinate boxes on the Fourier torus

We transport the exact probability measure used by the lattice count.
Each coordinate has period one, so restriction of Lebesgue measure to
one fundamental interval gives the normalized Haar measure. No additional
normalization is required for a translated box crossing the origin.
-/
noncomputable section
open MeasureTheory WeightFive.FourierCount Set
open scoped Pointwise

namespace TorusBox
variable {d : Type*} [Fintype d] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The product of the fundamental intervals `(-1/2,1/2]`. -/
def fundamental (d : Type*) : Set (d → ℝ) :=
  univ.pi (fun _ : d => Ioc (-(1/2:ℝ)) (-(1/2:ℝ)+1))

def translated (c : UnitAddTorus d) (x : d → ℝ) : UnitAddTorus d :=
  fun j => c j + (x j : UnitAddCircle)

variable (c : UnitAddTorus d)

omit [Fintype d] in
theorem continuous_translated : Continuous (translated c) :=
  continuous_pi fun j =>
    continuous_const.add ((AddCircle.continuous_mk' (1:ℝ)).comp (continuous_apply j))

omit [Fintype d] in
theorem injOn : InjOn (translated c) (fundamental d) := by
  intro x hx y hy h
  funext j
  let u : Ioc (-(1/2:ℝ)) (-(1/2:ℝ)+1) := ⟨x j,hx j (mem_univ j)⟩
  let v : Ioc (-(1/2:ℝ)) (-(1/2:ℝ)+1) := ⟨y j,hy j (mem_univ j)⟩
  have he : (x j : UnitAddCircle) = (y j : UnitAddCircle) :=
    add_left_cancel (congrFun h j : c j + _ = c j + _)
  have huv : u = v := (AddCircle.equivIoc (1:ℝ) (-(1/2:ℝ))).symm.injective he
  exact congrArg Subtype.val huv

private theorem circle (b : UnitAddCircle) :
    MeasurePreserving (fun x : ℝ => b + (x : UnitAddCircle))
      (volume.restrict (Ioc (-(1/2:ℝ)) (-(1/2:ℝ)+1))) AddCircle.haarAddCircle := by
  have he : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  rw [← he]
  exact (measurePreserving_add_left volume b).comp
    (AddCircle.measurePreserving_mk (1:ℝ) (-(1/2:ℝ)))

/-- The measure identity for an entire translated fundamental rectangle. -/
theorem preserving :
    MeasurePreserving (translated c) (volume.restrict (fundamental d)) (prob d) := by
  change MeasurePreserving (translated c)
    ((Measure.pi fun _ : d => (volume : Measure ℝ)).restrict (fundamental d))
    (Measure.pi fun _ : d => (AddCircle.haarAddCircle : Measure UnitAddCircle))
  unfold fundamental
  rw [Measure.restrict_pi_pi]
  exact measurePreserving_pi (α := fun _ : d => ℝ) (β := fun _ : d => UnitAddCircle)
    (fun _ => volume.restrict (Ioc (-(1/2:ℝ)) (-(1/2:ℝ)+1)))
    (fun _ => AddCircle.haarAddCircle)
    (f := fun j (x : ℝ) => c j + (x : UnitAddCircle))
    (fun j => circle (c j))

/-- Restricting to a measurable subset introduces no wrap-around multiplicity. -/
theorem preserving_on {s : Set (d → ℝ)} (hs : MeasurableSet s) (hb : s ⊆ fundamental d) :
    MeasurePreserving (translated c) (volume.restrict s) ((prob d).restrict (translated c '' s)) := by
  have hi := hs.image_of_continuousOn_injOn (continuous_translated c).continuousOn
    ((injOn c).mono hb)
  have h := (preserving c).restrict_preimage hi
  rw [Measure.restrict_restrict (hi.preimage (preserving c).measurable),
    (injOn c).preimage_image_inter hb] at h
  exact h

theorem integral {s : Set (d → ℝ)} (hs : MeasurableSet s) (hb : s ⊆ fundamental d)
    (f : UnitAddTorus d → E) (hf : Continuous f) :
    (∫ t in translated c '' s, f t ∂prob d) = ∫ x in s, f (translated c x) := by
  have hp := preserving_on c hs hb
  rw [← hp.map_eq]
  exact integral_map hp.aemeasurable hf.aestronglyMeasurable

/-- The translated coordinates at scale `Y`. -/
def scaled (Y : ℝ) (x : d → ℝ) : UnitAddTorus d :=
  fun j => c j + ((x j / Y : ℝ) : UnitAddCircle)

omit [Fintype d] in
theorem scaled_eq (Y : ℝ) :
    scaled c Y = translated c ∘ (fun x : d → ℝ => Y⁻¹ • x) := by
  funext x j
  simp only [scaled, Function.comp_apply, translated, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]

omit [Fintype d] in
theorem continuous_scaled (Y : ℝ) : Continuous (scaled c Y) := by
  rw [scaled_eq]
  exact (continuous_translated c).comp (continuous_const.smul continuous_id)

variable {Y : ℝ} {s : Set (d → ℝ)}

omit [Fintype d] in
theorem scaled_subset (hy : 0 < Y) (hb : ∀ x ∈ s, ∀ j, |x j| < Y/2) :
    Y⁻¹ • s ⊆ fundamental d := by
  intro u hu
  obtain ⟨x,hx,rfl⟩ := mem_smul_set.mp hu
  intro j _
  rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
  obtain ⟨hl,hr⟩ := abs_lt.mp (hb x hx j)
  exact ⟨(lt_div_iff₀ hy).mpr (by linarith), (div_le_iff₀ hy).mpr (by linarith)⟩

omit [Fintype d] in
theorem injOn_scaled (hy : 0 < Y) (hb : ∀ x ∈ s, ∀ j, |x j| < Y/2) :
    InjOn (scaled c Y) s := by
  rw [scaled_eq]
  intro x hx y hy' h
  apply MulAction.injective₀ (inv_ne_zero hy.ne')
  exact injOn c (scaled_subset hy hb (mem_smul_set.mpr ⟨x,hx,rfl⟩))
    (scaled_subset hy hb (mem_smul_set.mpr ⟨y,hy',rfl⟩)) h

theorem measurable_image (hy : 0 < Y) (hs : MeasurableSet s) (hb : ∀ x ∈ s, ∀ j, |x j| < Y/2) :
    MeasurableSet (scaled c Y '' s) :=
  hs.image_of_continuousOn_injOn (continuous_scaled c Y).continuousOn (injOn_scaled c hy hb)

/-- Exact transport at scale `Y` from the coordinate box to a major arc.
The left-hand measure is the Haar probability used in Fourier inversion. -/
theorem integral_scaled (hy : 0 < Y) (hs : MeasurableSet s) (hb : ∀ x ∈ s, ∀ j, |x j| < Y/2)
    (f : UnitAddTorus d → E) (hf : Continuous f) :
    (Y ^ Fintype.card d) • (∫ t in scaled c Y '' s, f t ∂prob d) =
      ∫ x in s, f (scaled c Y x) := by
  have hsm : MeasurableSet (Y⁻¹ • s) := by
    rw [← image_smul]
    exact hs.image_of_continuousOn_injOn (continuous_const.smul continuous_id).continuousOn
      (MulAction.injective₀ (inv_ne_zero hy.ne')).injOn
  rw [scaled_eq, Set.image_comp, image_smul, integral c hsm (scaled_subset hy hb) f hf]
  have h := Measure.setIntegral_comp_smul_of_pos volume (fun x => f (translated c x)) s (inv_pos.mpr hy)
  rw [Module.finrank_pi, inv_pow, inv_inv] at h
  exact h.symm

/-- In the sup norm, a closed ball is a coordinate cube. -/
theorem integral_cube (hy : 0 < Y) {R : ℝ} (hr : R < Y/2)
    (f : UnitAddTorus d → E) (hf : Continuous f) :
    (Y ^ Fintype.card d) • (∫ t in scaled c Y '' Metric.closedBall 0 R, f t ∂prob d) =
      ∫ x in Metric.closedBall 0 R, f (scaled c Y x) := by
  refine integral_scaled c hy measurableSet_closedBall ?_ f hf
  intro x hx j
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  rw [← Real.norm_eq_abs]
  exact lt_of_le_of_lt ((norm_le_pi_norm x j).trans hx) hr

end TorusBox
#print axioms TorusBox.continuous_translated
#print axioms TorusBox.injOn
#print axioms TorusBox.preserving
#print axioms TorusBox.preserving_on
#print axioms TorusBox.integral
#print axioms TorusBox.scaled_eq
#print axioms TorusBox.continuous_scaled
#print axioms TorusBox.scaled_subset
#print axioms TorusBox.injOn_scaled
#print axioms TorusBox.measurable_image
#print axioms TorusBox.integral_scaled
#print axioms TorusBox.integral_cube
