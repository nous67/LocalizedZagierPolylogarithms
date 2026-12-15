import ContinuumCentered

/-!
# Averaging in centered component spaces

Resample a coordinate by an independent draw of the same law. The product
law is unchanged. This handles all almost-everywhere assertions about
updating one or two coordinates. Averaging over the cells of one coordinate
preserves the means in every other coordinate by Fubini. In that coordinate
it preserves the total integral by cell cancellation.
-/
noncomputable section
open MeasureTheory Finset Filter MarginalControl CellCoercivity
open Function (update)
namespace Continuum
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000

section Integrals
variable {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z] {ν : Measure Y} {m : Measure Z}
    [IsProbabilityMeasure m] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
theorem sq_mean_le {f : Z → ℝ} (hf : Integrable f m) (hs : Integrable (fun z => f z ^ 2) m) :
    (∫ z, f z ∂m)^2 ≤ ∫ z, f z ^ 2 ∂m := by
  let c := ∫ z, f z ∂m
  have h : 0 ≤ ∫ z, (f z ^ 2 - 2 * c * f z) + c ^ 2 ∂m :=
    integral_nonneg fun z => by simp only [Pi.zero_apply]; nlinarith only [sq_nonneg (f z - c)]
  have hi : Integrable (fun z => f z ^ 2 - 2 * c * f z) m := hs.sub (hf.const_mul _)
  rw [integral_add hi (integrable_const _),
    integral_sub hs (hf.const_mul _), integral_const_mul, integral_const] at h
  simp only [measureReal_univ_eq_one, one_smul] at h
  unfold c at h
  nlinarith only [h]

theorem mean_memLp {f : Y × Z → ℝ} (hf : MemLp f 2 (ν.prod m)) :
    MemLp (fun y => ∫ r, f (y,r) ∂m) 2 ν := by
  have hi := hf.integrable (by norm_num)
  have hm := hi.integral_prod_left.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hm).mpr
  refine hf.integrable_sq.integral_prod_left.mono' (hm.pow 2) ?_
  filter_upwards [hi.prod_right_ae,hf.integrable_sq.prod_right_ae] with y hy hs
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact sq_mean_le hy hs

theorem cell_memLp {f : Y × Z → ℝ} (hf : MemLp f 2 (ν.prod m)) {D : Set Z}
    (hd : MeasurableSet D) :
    MemLp (fun y => (∫ r in D, f (y,r) ∂m) / m.real D) 2 ν := by
  have hi := mean_memLp (hf.indicator (measurable_snd hd))
  have he : (fun y => ∫ r, (Prod.snd ⁻¹' D).indicator f (y,r) ∂m) =
      (fun y => ∫ r in D, f (y,r) ∂m) := by
    funext y
    rw [← integral_indicator hd]
    congr 1
  rw [he] at hi
  simp only [div_eq_mul_inv]
  exact hi.mul_const _

omit [IsProbabilityMeasure ν] in
theorem mean_integral (c : Cells m) {f : Z → ℝ} (hf : Integrable f m) :
    (∫ r, mean m c.c f (c.c r) ∂m) = ∫ r, f r ∂m := by
  have h := cancel c.c (fun a => c.mc (measurableSet_singleton _)) c.pos f hf (fun _ => 1)
  simp only [one_mul] at h
  have hi : Integrable (fun r => mean m c.c f (c.c r)) m := by
    have hc : Measurable (mean m c.c f) := measurable_of_finite _
    obtain ⟨B,hB⟩ := (Set.finite_range (mean m c.c f)).isBounded.exists_norm_le
    exact (integrable_const B).mono' (hc.comp c.mc).aestronglyMeasurable
      (Eventually.of_forall fun r => hB _ (Set.mem_range_self _))
  rw [integral_sub hf hi,sub_eq_zero] at h
  exact h.symm
end Integrals

variable {n : ℕ} {X : Fin (n+1) → Type} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {I E : Type} [Fintype I] {live : I → Prop} {dep : Fin (n+1) → I → Prop}
    {v : (∀ j, X j) → I → ℝ} {g : E → (∀ j, X j) → I → ℝ}

theorem resample (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i : Fin (n+1)) : MeasurePreserving (fun p : (∀ j, X j) × X i => update p.1 i p.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
  have h : MeasurePreserving (fun z => i.removeNth z) (Measure.pi μ) (others μ i) :=
    measurePreserving_fst.comp (preserving μ i).symm
  have ht := (preserving μ i).comp (h.prod (MeasurePreserving.id (μ i)))
  convert ht using 1
  funext z
  exact (Fin.insertNth_removeNth i z.2 z.1).symm

theorem resample₂ (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (j i : Fin (n+1)) :
    MeasurePreserving (fun p : (∀ j, X j) × X j × X i => update (update p.1 j p.2.1) i p.2.2)
      ((Measure.pi μ).prod ((μ j).prod (μ i))) (Measure.pi μ) :=
  (resample μ i).comp (((resample μ j).prod (MeasurePreserving.id (μ i))).comp
    (measurePreserving_prodAssoc _ _ _).symm)

omit [Fintype I] [∀ i, IsProbabilityMeasure (μ i)] in
theorem average_eq (c : ∀ i, Cells (μ i)) (i : Fin (n+1)) (z : ∀ j, X j) (a : I) :
    average c i v z a = mean (μ i) (c i).c (fun t => v (update z i t) a) ((c i).c (z i)) := by
  simp only [average,Fin.insertNth_removeNth]

omit [Fintype I] in
theorem average_memLp (c : ∀ i, Cells (μ i)) (i : Fin (n+1)) (a : I)
    (hv : MemLp (fun z => v z a) 2 (Measure.pi μ)) :
    MemLp (fun z => average c i v z a) 2 (Measure.pi μ) := by
  let D := fun b => (c i).c ⁻¹' {b}
  let M := fun b (z : ∀ j, X j) => mean (μ i) (c i).c (fun r => v (update z i r) a) b
  have hm (b) : MemLp (M b) 2 (Measure.pi μ) :=
    cell_memLp (hv.comp_measurePreserving (resample μ i)) ((c i).mc (measurableSet_singleton b))
  have he : (fun z => average c i v z a) =
      (fun z => ∑ b, ((fun y : ∀ j, X j => y i) ⁻¹' D b).indicator (M b) z) := by
    funext z
    rw [sum_eq_single ((c i).c (z i))]
    · simp [D,M,average_eq]
    · intro b _ hb
      simp [D,Ne.symm hb]
    · simp
  rw [he]
  exact memLp_finset_sum _ fun b _ =>
    (hm b).indicator ((measurable_pi_apply i) ((c i).mc (measurableSet_singleton b)))

omit [Fintype I] in
theorem centered_away (c : ∀ i, Cells (μ i)) {i j : Fin (n+1)} (hij : i ≠ j) (a : I)
    (hv : MemLp (fun z => v z a) 2 (Measure.pi μ))
    (hc : ∀ᵐ z ∂Measure.pi μ, (∫ t, v (update z j t) a ∂μ j) = 0) :
    ∀ᵐ z ∂Measure.pi μ, (∫ t, average c i v (update z j t) a ∂μ j) = 0 := by
  have hp := Measure.ae_ae_of_ae_prod ((resample μ i).quasiMeasurePreserving.ae hc)
  have hq := ((hv.comp_measurePreserving (resample₂ μ j i)).integrable (by norm_num)).prod_right_ae
  filter_upwards [hp,hq] with z hz he
  let D := (c i).c ⁻¹' {(c i).c (z i)}
  have hi : Integrable (Function.uncurry (fun (t : X j) (r : X i) =>
      v (update (update z j t) i r) a)) ((μ j).prod ((μ i).restrict D)) := by
    rw [← Measure.restrict_univ (μ := μ j),Measure.prod_restrict]
    exact he.integrableOn
  simp only [average_eq, Function.update_of_ne hij, mean]
  rw [integral_div, integral_integral_swap hi]
  suffices h : (∫ r in D, ∫ t, v (update (update z j t) i r) a ∂μ j ∂μ i) = 0 by
    exact (congrArg (fun x => x / (μ i).real D) h).trans (zero_div _)
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_of_ae hz] with r hr
  simp only [Function.update_comm (Ne.symm hij)]
  exact hr

omit [Fintype I] in
theorem Centered.preserve (h : Centered μ live dep v) (c : ∀ i, Cells (μ i)) (i : Fin (n+1)) :
    Centered μ live dep (average c i v) where
  sq := fun a => average_memLp c i a (h.sq a)
  pad := by
    filter_upwards [Measure.ae_ae_of_ae_prod ((resample μ i).quasiMeasurePreserving.ae h.pad)]
      with z hz a ha
    rw [average_eq, mean]
    have hp : ∀ᵐ r ∂μ i, v (update z i r) a = 0 := hz.mono fun _ hr => hr a ha
    rw [integral_eq_zero_of_ae (ae_restrict_of_ae hp), zero_div]
  free := by
    intro j a hj z t
    by_cases hij : i = j
    · subst j
      have hh (z : ∀ j, X j) : average c i v z a = v z a := by
        simp only [average_eq, h.free i a hj z, mean, setIntegral_const, smul_eq_mul,
          mul_div_cancel_left₀ _ ((c i).pos _).ne']
      rw [hh,hh,h.free _ _ hj]
    · simp only [average_eq, Function.update_of_ne hij, Function.update_comm (Ne.symm hij),
        h.free j a hj]
  centered := by
    intro j a hj
    by_cases hij : i = j
    · subst j
      have ht := (((h.sq a).comp_measurePreserving (resample μ i)).integrable
        (by norm_num)).prod_right_ae
      filter_upwards [ht,h.centered i a hj] with z hz he
      simp only [average_eq, Function.update_self, Function.update_idem]
      exact (mean_integral (c i) hz).trans he
    · exact centered_away c hij a (h.sq a) (h.centered j a hj)

omit [Fintype I] in
theorem Full.stable (d : Full μ live dep g) (c : ∀ i, Cells (μ i)) : Stable c g := by
  intro i x
  obtain ⟨y,hy⟩ := d.onto _ ((d.lift x).preserve c i)
  refine ⟨y,?_⟩
  filter_upwards [(preserving μ i).quasiMeasurePreserving.ae hy] with z hz a
  rw [hz, average, insert_apply, Fin.insertNth_apply_same, Fin.removeNth_insertNth]
  rfl

end Continuum
#print axioms Continuum.sq_mean_le
#print axioms Continuum.average_memLp
#print axioms Continuum.centered_away
#print axioms Continuum.Centered.preserve
#print axioms Continuum.Full.stable
