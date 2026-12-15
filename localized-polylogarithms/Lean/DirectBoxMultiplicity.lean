import DirectBoxNear

/-!
# Multiplicity in the prescribed period window

Count exact solutions by projecting onto any prescribed labels. The estimate
also holds after fixing a disjoint set of labels, within the same total
budget. The atom cap yields a quantitative bound along the sieve sequence.
These counts are for labelled rows, and do not identify distinct arguments.
-/

noncomputable section
open NumberField Finset MeasureTheory Filter WeightFive.FourierCount
open GlobalSieve TileScales DirectLabels DirectLabels.Groups PeriodCriterion
open scoped Classical Topology
namespace ZagierComparison
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

variable (F : Type) [Field F] [NumberField F] (i : ℕ) {η : ℝ} (hη : 0 < η)

theorem projection_surjective (S : Labels i → Finset (𝓞 F)) (he : Extends F i η S)
    (T : Finset (Labels i)) (hT : T.card ≤ i+2) :
    Function.Surjective (fun y : Solution F i S η => fun j : ↥T => y.val j.val) := by
  intro u
  obtain ⟨y,hy⟩ := he T hT u
  exact ⟨y,funext hy⟩

theorem solution_count (S : Labels i → Finset (𝓞 F)) (he : Extends F i η S)
    (T : Finset (Labels i)) (hT : T.card ≤ i+2) :
    ∏ j ∈ T, (S j).card ≤ Fintype.card (Solution F i S η) := by
  have h := Fintype.card_le_of_surjective _ (projection_surjective F i S he T hT)
  rw [Fintype.card_pi] at h
  simp only [Fintype.card_coe] at h
  rwa [prod_coe_sort T (fun j => (S j).card)] at h

abbrev Completions (S : Labels i → Finset (𝓞 F)) (η : ℝ)
    (W : Finset (Labels i)) (u : ∀ j : ↥W, ↥(S j.val)) :=
  {y : Solution F i S η // ∀ j : ↥W, y.val j.val = u j}

theorem completion_count (S : Labels i → Finset (𝓞 F)) (he : Extends F i η S)
    (W T : Finset (Labels i)) (hd : Disjoint W T) (hT : W.card + T.card ≤ i+2)
    (u : ∀ j : ↥W, ↥(S j.val)) :
    ∏ j ∈ T, (S j).card ≤ Fintype.card (Completions F i S η W u) := by
  have hsur : Function.Surjective (fun y : Completions F i S η W u =>
      fun j : ↥T => y.val.val j.val) := by
    intro z
    let v : ∀ j : ↥(W ∪ T), ↥(S j.val) := fun j =>
      if hw : j.val ∈ W then u ⟨j.val,hw⟩ else z ⟨j.val,(mem_union.mp j.property).resolve_left hw⟩
    obtain ⟨y,hy⟩ := he (W ∪ T) (by rwa [card_union_of_disjoint hd]) v
    refine ⟨⟨y,fun j => ?_⟩,funext fun j => ?_⟩
    · exact (hy ⟨j.val,mem_union_left _ j.property⟩).trans (dif_pos j.property)
    · have hn : j.val ∉ W := fun h => disjoint_left.mp hd h j.property
      exact (hy ⟨j.val,mem_union_right _ j.property⟩).trans (dif_neg hn)
  have h := Fintype.card_le_of_surjective _ hsur
  rw [Fintype.card_pi] at h
  simp only [Fintype.card_coe] at h
  rwa [prod_coe_sort T (fun j => (S j).card)] at h

private theorem cap_decay (d : ℕ) (hd : 0 < d) (L : ℝ) :
    ∀ᶠ t : ℕ in atTop, Real.exp (t:ℝ)*(2 * (Real.exp (L*t)/(height t)^d)) ≤ 1 := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (L+2)),
    eventually_ge_atTop 1] with t ht ht'
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast ht'
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hm : 2 ≤ Real.exp (t:ℝ) := by linarith [Real.add_one_le_exp (t:ℝ)]
  have hh : 0 < height t := Real.exp_pos _
  rw [← mul_div_assoc, ← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm
    (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.exp_add,height,← Real.exp_nat_mul,Real.exp_le_exp]
  have hc : (t:ℝ)^2 ≤ (t:ℝ)^3 := pow_le_pow_right₀ ht1 (by decide)
  nlinarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) t),
    mul_le_mul_of_nonneg_right hd1 (show 0 ≤ 10*(t:ℝ)^3 by positivity)]

theorem alphabet_growth {C : Type*} [Fintype C]
    {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}
    {P : Family (Axis F) C} (hg : ArcLaws.System F P S w) :
    ∀ᶠ t : ℕ in atTop, ∀ j : C,
      Real.exp (t:ℝ) ≤ (2*atomCap F C t)⁻¹ ∧
        (2*atomCap F C t)⁻¹ ≤ ((S t j).card : ℝ) := by
  have hb : ∀ᶠ t : ℕ in atTop, Real.exp (t:ℝ)*(2*atomCap F C t) ≤ 1 :=
    cap_decay _ (Module.finrank_pos (R:=ℚ) (M:=F)) _
  filter_upwards [hg.sieve 0 0 le_rfl le_rfl,hb] with t hd ht
  intro j
  have hp : 0 < 2 * atomCap F C t := by unfold atomCap height; dsimp; positivity
  refine ⟨by rw [← one_div]; exact (le_div_iff₀ hp).mpr ht,(inv_le_iff_one_le_mul₀ hp).mpr ?_⟩
  have hw := sum_le_card_nsmul (S t j) (w t j) (2 * atomCap F C t)
    (fun x hx => (hd.1.atom j x hx).2)
  rwa [hd.1.total,nsmul_eq_mul] at hw

theorem solution_growth {S : ℕ → Labels i → Finset (𝓞 F)} {w : ℕ → Labels i → 𝓞 F → ℝ}
    {P : Family (Axis F) (Labels i)} (hg : ArcLaws.System F P S w)
    (he : ∀ᶠ t : ℕ in atTop, Extends F i η (S t)) :
    ∀ᶠ t : ℕ in atTop, (Real.exp (t:ℝ))^(i+2) ≤ ((2*atomCap F (Labels i) t)⁻¹)^(i+2) ∧
      ((2*atomCap F (Labels i) t)⁻¹)^(i+2) ≤ (Fintype.card (Solution F i (S t) η) : ℝ) := by
  have hsize : i+2 ≤ (univ : Finset (Labels i)).card := by
    rw [card_univ,Fintype.card_fin]
    unfold length
    omega
  obtain ⟨T,_,hT⟩ := exists_subset_card_eq hsize
  filter_upwards [alphabet_growth F hg,he] with t ht he'
  refine ⟨pow_le_pow_left₀ (Real.exp_pos _).le (ht 0).1 _,?_⟩
  have hp : 0 ≤ (2*atomCap F (Labels i) t)⁻¹ :=
    (Real.exp_pos _).le.trans (ht 0).1
  have hh := solution_count F i (S t) he' T hT.le
  have hc := Nat.cast_le (α:=ℝ) |>.mpr hh
  rw [Nat.cast_prod] at hc
  apply le_trans _ hc
  rw [← hT, ← prod_const]
  exact prod_le_prod (fun _ _ => hp) (fun j _ => (ht j).2)

include hη in
theorem near_multiplicity :
    ∃ (S : ℕ → Labels i → Finset (𝓞 F)) (w : ℕ → Labels i → 𝓞 F → ℝ)
      (P : Family (Axis F) (Labels i)),
      P.Z = (fun _ => DirectBox.box F) ∧ ArcLaws.System F P S w ∧
      (∀ᶠ t in atTop, Valid F i (S t) ∧ Extends F i η (S t) ∧
        ∀ T : Finset (Labels i), T.card ≤ i+2 →
          ∏ j ∈ T, (S t j).card ≤ Fintype.card (Solution F i (S t) η)) ∧
      Tendsto (fun t => Fintype.card (Solution F i (S t) η)) atTop atTop := by
  obtain ⟨S,w,P,hZ,hg,he⟩ := near_completion F i hη
  refine ⟨S,w,P,hZ,hg,he.mono (fun t h => ⟨h.1,h.2,solution_count F i (S t) h.2⟩),?_⟩
  apply tendsto_atTop_mono' atTop _ tendsto_id
  filter_upwards [solution_growth F i hg (he.mono fun _ h => h.2)] with t ht
  apply (Nat.cast_le (α:=ℝ)).mp
  change (t:ℝ) ≤ (Fintype.card (Solution F i (S t) η) : ℝ)
  refine le_trans ?_ (ht.1.trans ht.2)
  calc
    (t:ℝ) ≤ Real.exp (t:ℝ) := by linarith [Real.add_one_le_exp (t:ℝ)]
    _ = Real.exp (t:ℝ)^1 := (pow_one _).symm
    _ ≤ _ := pow_le_pow_right₀ (Real.one_le_exp (by positivity)) (by omega)

end ZagierComparison
#print axioms ZagierComparison.solution_count
#print axioms ZagierComparison.completion_count
#print axioms ZagierComparison.alphabet_growth
#print axioms ZagierComparison.solution_growth
#print axioms ZagierComparison.near_multiplicity
