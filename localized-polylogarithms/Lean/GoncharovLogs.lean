import GoncharovPowers

/-!
# Affine logarithms for an arbitrary signed coefficient triple

With coefficients a,b,c, the midpoint argument is multiplied by 2a/(-c).
Changing the coefficients affects only the constant term of the two
logarithms. Each label contributes the same function on its sample set.
-/
noncomputable section
open NumberField Finset MainData DirectSymbol
open scoped Classical
namespace DirectLabels.Groups
set_option maxHeartbeats 2000000

variable {C : Type} [Fintype C] {r : ℕ} (G : Groups C r)
    {F : Type} [Field F] [NumberField F] (S : C → Finset (𝓞 F))
    (d : Coeff F) {V : Type*} [AddCommGroup V] (ℓ : Additive Fˣ →+ V)

private theorem coeff_nonzero :
    (d.a : F) ≠ 0 ∧ (d.b : F) ≠ 0 ∧ -(d.c : F) ≠ 0 := by
  have hn : (d.a : F) * (d.b : F) * (d.c : F) ≠ 0 := by exact_mod_cast d.ne
  obtain ⟨hab,hc⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hab
  exact ⟨ha,hb,neg_ne_zero.mpr hc⟩

theorem argument_factor (u : Row S) :
    G.argument S u * (2 * (d.a:F) / -(d.c:F)) =
      ((d.a:F) / -(d.c:F)) * ((∏ i ∈ G.a, ((u i).val : F)) / ∏ i ∈ G.c, ((u i).val : F)) := by
  rw [argument, div_eq_mul_inv, mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  have h2 : (2 : F)⁻¹ * 2 = 1 := inv_mul_cancel₀ (by norm_num)
  calc
    _ = ((2:F)⁻¹ * 2) * (((d.a:F) * (-(d.c:F))⁻¹) *
        ((∏ i ∈ G.a, ((u i).val : F)) * (∏ i ∈ G.c, ((u i).val : F))⁻¹)) := by ring
    _ = _ := by rw [h2, one_mul]

theorem complement_factor (u : Row S) (hu : ∀ i, (u i).val ≠ 0) (he : G.solves S d u) :
    1 - G.argument S u * (2 * (d.a:F) / -(d.c:F)) =
      ((d.b:F) / -(d.c:F)) * ((∏ i ∈ G.b, ((u i).val : F)) / ∏ i ∈ G.c, ((u i).val : F)) := by
  have he' := congrArg (algebraMap (𝓞 F) F) (show _ + _ + _ = 0 from he)
  simp only [map_add, map_prod, map_mul, map_zero, ← RingOfIntegers.coe_eq_algebraMap] at he'
  have hc : (∏ i ∈ G.c, ((u i).val : F)) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun i _ => ?_
    exact_mod_cast hu i
  have hd := mul_ne_zero (coeff_nonzero d).2.2 hc
  rw [G.argument_factor S d u, sub_eq_iff_eq_add, add_comm, div_mul_div_comm,
    div_mul_div_comm, ← add_div, eq_neg_of_add_eq_zero_left he', ← neg_mul, div_self hd]

theorem log_affine_coeff (u : Row S) (hu : ∀ i, (u i).val ≠ 0) (he : G.solves S d u) :
    (logValue ℓ (1 - G.argument S u * (2 * (d.a:F) / -(d.c:F))),
      logValue ℓ (G.argument S u * (2 * (d.a:F) / -(d.c:F)))) =
      d.offsets ℓ + ∑ i, G.logContribution S ℓ i (u i) := by
  let x : C → F := fun i => (u i).val
  have hx (i : C) : x i ≠ 0 := by
    unfold x
    exact_mod_cast hu i
  have hn (s : Finset C) : (∏ i ∈ s, x i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hx i
  obtain ⟨ha,hb,hc⟩ := coeff_nonzero d
  rw [G.complement_factor S d u hu he, G.argument_factor S d u,
    log_mul ℓ (div_ne_zero hb hc) (div_ne_zero (hn G.b) (hn G.c)),
    log_mul ℓ (div_ne_zero ha hc) (div_ne_zero (hn G.a) (hn G.c)),
    log_div ℓ (hn G.b) (hn G.c), log_div ℓ (hn G.a) (hn G.c),
    log_prod ℓ G.b x hx, log_prod ℓ G.a x hx, log_prod ℓ G.c x hx]
  ext <;> simp only [Coeff.offsets, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum,
    logContribution, sum_sub_distrib, sum_ite_mem, univ_inter, x]

theorem log_affine_power [Module ℝ V] (t : ℕ) (ht : 0 < t) (u : Row S)
    (hu : ∀ i, (u i).val ≠ 0) (he : G.solves S (d.power t ht) u) :
    (logValue ℓ (1 - G.argument S u * (2 * ((d.power t ht).a:F) / -((d.power t ht).c:F))),
      logValue ℓ (G.argument S u * (2 * ((d.power t ht).a:F) / -((d.power t ht).c:F)))) =
      (t:ℝ) • d.offsets ℓ + ∑ i, G.logContribution S ℓ i (u i) := by
  rw [G.log_affine_coeff S (d.power t ht) ℓ u hu he, d.offsets_power_real]

end DirectLabels.Groups

#print axioms DirectLabels.Groups.argument_factor
#print axioms DirectLabels.Groups.complement_factor
#print axioms DirectLabels.Groups.log_affine_coeff
#print axioms DirectLabels.Groups.log_affine_power

