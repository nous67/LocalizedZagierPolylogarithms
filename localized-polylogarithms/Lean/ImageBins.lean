import ImagePacking
import DyadicBins

/-!
# Counting lifted centers at variable archimedean radii

The conductor norm times the product of the local displacement bounds
is bounded by T. Within each dyadic box of volume V this restricts the
conductor norm to at most T times 2^d divided by V. The resulting packing
bound saves a factor V before summing over the boxes.
-/

noncomputable section
open NumberField Finset TorusExact
open scoped Classical

namespace ImageBins
open DyadicBins

variable (F : Type) [Field F] [NumberField F]

def constant : ℝ := ImagePacking.constant F * (2 ^ Module.finrank ℚ F)^2

theorem positive : 0 < constant F :=
  mul_pos (ImagePacking.positive F) (by positivity)

theorem nonneg : 0 ≤ constant F := (positive F).le

private theorem coordinate (u : InfinitePlace F → ℝ) (v : InfinitePlace F) :
    u v ≤ ∏ w, (max 1 (u w))^w.mult := by
  let f := fun w : InfinitePlace F => (max 1 (u w))^w.mult
  have h (w) : 1 ≤ f w := one_le_pow₀ (le_max_left _ _)
  have hr : 1 ≤ ∏ w ∈ univ.erase v, f w := by
    simpa using (prod_le_prod (s := univ.erase v) (f := fun _ => (1:ℝ))
      (g := f) (fun _ _ => zero_le_one) (fun w _ => h w))
  have hv : u v ≤ f v := (le_max_right 1 _).trans
    (le_self_pow₀ (le_max_left _ _) (show 0 < v.mult from InfinitePlace.mult_pos).ne')
  change _ ≤ ∏ w, f w
  rw [← mul_prod_erase _ f (mem_univ v)]
  exact hv.trans (le_mul_of_one_le_right (zero_le_one.trans (h v)) hr)

private theorem assign (z : F) (c : InfinitePlace F → ℂ) (R T : ℝ) (n : ℕ)
    (hR : 0 ≤ R) (hn : T ≤ (2:ℝ)^n) (u : InfinitePlace F → ℝ)
    (hu : (Ideal.absNorm (conductor (TraceCenter.center F z)) : ℝ) *
      (∏ v, (max 1 (u v))^v.mult) ≤ T)
    (hz : ∀ v : InfinitePlace F, ‖v.embedding z - c v‖ ≤ R * u v) :
    ∃ j : InfinitePlace F → Fin (n+1),
      (Ideal.absNorm (conductor (TraceCenter.center F z)) : ℝ) ≤
        T * 2^Module.finrank ℚ F / volume F j ∧
      ∀ v : InfinitePlace F, ‖v.embedding z - c v‖ ≤ R * 2^(j v).val := by
  let N := (Ideal.absNorm (conductor (TraceCenter.center F z)) : ℝ)
  have hN : 1 ≤ N := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero
    (mt Ideal.absNorm_eq_zero_iff.mp (TraceCenter.nonzero F z)))
  have hv : (∏ v, (max 1 (u v))^v.mult) ≤ T :=
    (le_mul_of_one_le_left (prod_nonneg fun _ _ => by positivity) hN).trans hu
  obtain ⟨j,hj,hb⟩ := bin F u (fun v => (coordinate F u v).trans (hv.trans hn))
  refine ⟨j,?_,fun v => (hz v).trans (mul_le_mul_of_nonneg_left (hj v) hR)⟩
  rw [le_div_iff₀ (zero_lt_one.trans_le (volume_one F j))]
  refine (mul_le_mul_of_nonneg_left hb (zero_le_one.trans hN)).trans ?_
  rw [mul_left_comm, mul_comm T]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

private theorem pack (s : Finset F) (J : Ideal (𝓞 F)) (hJ : J ≠ ⊥)
    (hdiv : ∀ z ∈ s, conductor (TraceCenter.center F z) ≤ J)
    (c : InfinitePlace F → ℂ) (R T : ℝ) {n : ℕ} (hR : 0 ≤ R) (hT : 0 < T)
    (j : InfinitePlace F → Fin (n+1))
    (hsize : ∀ z ∈ s, (Ideal.absNorm (conductor (TraceCenter.center F z)) : ℝ) ≤
      T * 2^Module.finrank ℚ F / volume F j)
    (hb : ∀ z ∈ s, ∀ v : InfinitePlace F, ‖v.embedding z - c v‖ ≤ R * 2^(j v).val) :
    (s.card : ℝ) ≤ 1 + constant F * R^Module.finrank ℚ F * T^2 / (Ideal.absNorm J : ℝ) := by
  have hv : 0 < volume F j := zero_lt_one.trans_le (volume_one F j)
  have h := ImagePacking.bound F s hJ hdiv
    (show 0 < T * 2^Module.finrank ℚ F / volume F j by positivity)
    hsize c (fun v => R * 2^(j v).val) (fun _ => by positivity) hb
  have he : (∏ v : InfinitePlace F, (R * 2^(j v).val)^v.mult) =
      R^Module.finrank ℚ F * volume F j := by
    simp only [volume, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  rw [he] at h
  refine h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)))
  calc
    _ = constant F * R^Module.finrank ℚ F * T^2 / volume F j := by
      unfold constant
      field_simp
    _ ≤ _ := div_le_self (mul_nonneg (mul_nonneg (nonneg F) (by positivity))
      (sq_nonneg _)) (volume_one F j)

/-- Count all lifted image centers, even distinct lifts of the same torus
point. The number of shape choices is independent of the number of ideals. -/
theorem bound (s : Finset F) (J : Ideal (𝓞 F)) (hJ : J ≠ ⊥)
    (hdiv : ∀ z ∈ s, conductor (TraceCenter.center F z) ≤ J)
    (c : InfinitePlace F → ℂ) (R T : ℝ) (n : ℕ) (hR : 0 ≤ R)
    (hT : 0 < T) (hn : T ≤ (2:ℝ)^n)
    (hb : ∀ z ∈ s, ∃ u : InfinitePlace F → ℝ,
      (Ideal.absNorm (conductor (TraceCenter.center F z)) : ℝ) *
        (∏ v, (max 1 (u v))^v.mult) ≤ T ∧
      ∀ v : InfinitePlace F, ‖v.embedding z - c v‖ ≤ R * u v) :
    (s.card : ℝ) ≤ (Fintype.card (InfinitePlace F → Fin (n+1)) : ℝ) *
      (1 + constant F * R^Module.finrank ℚ F * T^2 / (Ideal.absNorm J : ℝ)) := by
  have hall (z : F) (hz : z ∈ s) :
      ∃ j : InfinitePlace F → Fin (n+1),
        (Ideal.absNorm (conductor (TraceCenter.center F z)) : ℝ) ≤
          T * 2^Module.finrank ℚ F / volume F j ∧
        ∀ v : InfinitePlace F, ‖v.embedding z - c v‖ ≤ R * 2^(j v).val := by
    obtain ⟨u,hu,hz'⟩ := hb z hz
    exact assign F z c R T n hR hn u hu hz'
  choose! f hf hf' using hall
  rw [card_eq_sum_card_fiberwise (s := s) (t := univ) (f := f) (fun _ _ => mem_univ _),
    Nat.cast_sum]
  let A := 1 + constant F * R^Module.finrank ℚ F * T^2 / (Ideal.absNorm J : ℝ)
  suffices (∑ j, ((s.filter fun z => f z = j).card : ℝ)) ≤
      ∑ _j : InfinitePlace F → Fin (n+1), A by
    simpa only [sum_const,card_univ,nsmul_eq_mul,A] using this
  refine sum_le_sum fun j _ => pack F _ J hJ
    (fun z hz => hdiv z (mem_filter.mp hz).1) c R T hR hT j ?_ ?_
  · intro z hz
    obtain ⟨hz',rfl⟩ := mem_filter.mp hz
    exact hf z hz'
  · intro z hz
    obtain ⟨hz',rfl⟩ := mem_filter.mp hz
    exact hf' z hz'

end ImageBins
#print axioms ImageBins.positive
#print axioms ImageBins.nonneg
#print axioms ImageBins.bound
