import IdealPacking

/-!
# Packing by a lower bound for the product of archimedean distances

The points need not lie in a common fractional ideal. Subdivide each
real coordinate into m cells, using one coordinate at a real place and
two at a complex place. A collision gives a small product of distances.
Choosing the least separating m controls the number of available cells.
-/
noncomputable section
open NumberField Finset
open scoped Classical
namespace ProductPacking

private theorem cell {r x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 0 < m) (hb : x ≤ r*m) :
    ∃ i : Fin m, r * i.val ≤ x ∧ x ≤ r * ((i.val : ℝ) + 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : 0 < m ∧ x ≤ r*m
    · obtain ⟨i,hi⟩ := ih h.1 h.2
      exact ⟨i.castSucc,hi⟩
    · refine ⟨Fin.last m,?_,?_⟩
      · change r * m ≤ x
        by_cases h0 : 0 < m
        · exact le_of_not_ge fun he => h ⟨h0,he⟩
        · rw [Nat.eq_zero_of_not_pos h0,Nat.cast_zero,mul_zero]
          exact hx
      · simpa only [Fin.val_last,Nat.cast_succ] using hb

private theorem bins {m : ℕ} (hm : 0 < m) {x R : ℝ} (hx : |x| ≤ R) :
    ∃ i : Fin m, 2*R*i.val ≤ m*(x+R) ∧ m*(x+R) ≤ 2*R*((i.val:ℝ)+1) := by
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  apply cell (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hm
  rw [mul_comm (2*R)]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

private theorem collision {m : ℕ} {R x y : ℝ} (i : Fin m)
    (hx : 2*R*i.val ≤ m*(x+R) ∧ m*(x+R) ≤ 2*R*((i.val:ℝ)+1))
    (hy : 2*R*i.val ≤ m*(y+R) ∧ m*(y+R) ≤ 2*R*((i.val:ℝ)+1)) :
    m * |x-y| ≤ 2*R := by
  rw [← abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m),← abs_mul]
  exact abs_le.mpr ⟨by linarith only [hx.1,hy.2],by linarith only [hx.2,hy.1]⟩

variable {F : Type} [Field F] [NumberField F]

private abbrev Coord (F : Type) [Field F] := Σ v : InfinitePlace F, Fin v.mult

omit [NumberField F] in
private theorem grid (s : Finset F) (c : InfinitePlace F → ℂ) (R : InfinitePlace F → ℝ)
    (hR : ∀ v, 0 ≤ R v) (hb : ∀ x ∈ s, ∀ v : InfinitePlace F, ‖v.embedding x - c v‖ ≤ R v)
    {m : ℕ} (hm : 0 < m) :
    ∃ u : ↥s → Coord F → Fin m, ∀ x y, u x = u y → ∀ v : InfinitePlace F,
      (m:ℝ) * ‖v.embedding x.val - v.embedding y.val‖ ≤ 4*R v := by
  let t (x : ↥s) (p : Coord F) :=
    if p.2.val = 0 then (p.1.embedding x.val - c p.1).re else (p.1.embedding x.val - c p.1).im
  have ht (x : ↥s) (p : Coord F) : |t x p| ≤ R p.1 := by
    unfold t
    split
    · exact (Complex.abs_re_le_norm _).trans (hb _ x.property _)
    · exact (Complex.abs_im_le_norm _).trans (hb _ x.property _)
  choose u hu using fun x p => bins hm (ht x p)
  refine ⟨u,?_⟩
  intro x y he v
  have he' (p : Coord F) : (m:ℝ) * |t x p - t y p| ≤ 2*R p.1 := by
    apply collision (u x p) (hu x p)
    rw [he]
    exact hu y p
  have hr : (m:ℝ) * |(v.embedding x.val - v.embedding y.val).re| ≤ 2*R v := by
    simpa only [t,if_true,Complex.sub_re,sub_sub_sub_cancel_right] using
      he' ⟨v,⟨0,InfinitePlace.mult_pos⟩⟩
  have hi : (m:ℝ) * |(v.embedding x.val - v.embedding y.val).im| ≤ 2*R v := by
    by_cases h : v.IsReal
    · rw [← InfinitePlace.embedding_of_isReal_apply h,← InfinitePlace.embedding_of_isReal_apply h
        (y.val),Complex.sub_im,Complex.ofReal_im,Complex.ofReal_im,sub_zero,abs_zero,mul_zero]
      exact mul_nonneg (by norm_num) (hR v)
    · have hv : 1 < v.mult := by simp [InfinitePlace.mult,h]
      simpa only [t,one_ne_zero,if_false,Complex.sub_im,sub_sub_sub_cancel_right] using
        he' ⟨v,⟨1,hv⟩⟩
  refine (mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im _) (Nat.cast_nonneg m)).trans ?_
  rw [mul_add]
  linarith only [hr,hi]

theorem max_bound (s : Finset F) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      δ ≤ ∏ v : InfinitePlace F, ‖v.embedding x - v.embedding y‖ ^ v.mult)
    (c : InfinitePlace F → ℂ) (R : InfinitePlace F → ℝ) (hR : ∀ v, 0 ≤ R v)
    (hb : ∀ x ∈ s, ∀ v : InfinitePlace F, ‖v.embedding x - c v‖ ≤ R v) :
    (s.card : ℝ) ≤ max 1 (8^Module.finrank ℚ F * (∏ v, R v ^ v.mult) / δ) := by
  let d := Module.finrank ℚ F
  let P := ∏ v, R v ^ v.mult
  have hp : 0 ≤ P := prod_nonneg fun v _ => pow_nonneg (hR v) _
  obtain ⟨m,hm,hlt,hle⟩ := IdealPacking.modulus d Module.finrank_pos 1 (4^d * P / δ)
    le_rfl (by positivity)
  rw [mul_one,div_lt_iff₀ hδ] at hlt
  rw [mul_one,← mul_div_assoc,← mul_assoc,← mul_pow,show (2:ℝ)*4=8 by norm_num] at hle
  obtain ⟨u,hu⟩ := grid s c R hR hb hm
  have inj : Function.Injective u := by
    intro x y hxy
    apply Subtype.ext
    by_contra hne
    apply not_le_of_gt hlt
    refine (mul_le_mul_of_nonneg_left (hsep _ x.property _ y.property hne) (by positivity :
      (0:ℝ) ≤ (m:ℝ)^d)).trans ?_
    unfold d P
    rw [← InfinitePlace.sum_mult_eq,← prod_pow_eq_pow_sum,← prod_pow_eq_pow_sum,
      ← prod_mul_distrib,← prod_mul_distrib]
    apply prod_le_prod
    · intro v _
      positivity
    · intro v _
      rw [← mul_pow,← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (hu x y hxy v) _
  have hcard : Fintype.card (Coord F) = d := by
    simp only [Coord,Fintype.card_sigma,Fintype.card_fin,InfinitePlace.sum_mult_eq,d]
  have hc := Fintype.card_le_of_injective u inj
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,hcard] at hc
  exact le_trans (by exact_mod_cast hc : (s.card:ℝ) ≤ (m:ℝ)^d) hle

theorem bound (s : Finset F) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      δ ≤ ∏ v : InfinitePlace F, ‖v.embedding x - v.embedding y‖ ^ v.mult)
    (c : InfinitePlace F → ℂ) (R : InfinitePlace F → ℝ) (hR : ∀ v, 0 ≤ R v)
    (hb : ∀ x ∈ s, ∀ v : InfinitePlace F, ‖v.embedding x - c v‖ ≤ R v) :
    (s.card : ℝ) ≤ 1 + 8^Module.finrank ℚ F * (∏ v, R v ^ v.mult) / δ := by
  have hp : 0 ≤ ∏ v, R v ^ v.mult := prod_nonneg fun v _ => pow_nonneg (hR v) _
  exact (max_bound s hδ hsep c R hR hb).trans
    (max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left zero_le_one))

/-- Indexed form. Separation itself implies injectivity on the index set. -/
theorem indexed {ι : Type*} (s : Finset ι) (z : ι → F) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      δ ≤ ∏ v : InfinitePlace F, ‖v.embedding (z i) - v.embedding (z j)‖ ^ v.mult)
    (c : InfinitePlace F → ℂ) (R : InfinitePlace F → ℝ) (hR : ∀ v, 0 ≤ R v)
    (hb : ∀ i ∈ s, ∀ v : InfinitePlace F, ‖v.embedding (z i) - c v‖ ≤ R v) :
    (s.card : ℝ) ≤ 1 + 8^Module.finrank ℚ F * (∏ v, R v ^ v.mult) / δ := by
  have hi : Set.InjOn z s := by
    intro i hi j hj he
    by_contra hne
    have hl := hsep i hi j hj hne
    simp only [he,sub_self,norm_zero,
      prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq] at hl
    rw [zero_pow (show Module.finrank ℚ F ≠ 0 from Module.finrank_pos.ne')] at hl
    exact not_le_of_gt hδ hl
  rw [← card_image_of_injOn hi]
  refine bound (s.image z) hδ ?_ c R hR ?_
  · intro x hx y hy hxy
    obtain ⟨i,hᵢ,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hⱼ,rfl⟩ := mem_image.mp hy
    exact hsep i hᵢ j hⱼ (fun h => hxy (congrArg z h))
  · intro x hx
    obtain ⟨i,hᵢ,rfl⟩ := mem_image.mp hx
    exact hb i hᵢ

end ProductPacking
#print axioms ProductPacking.max_bound
#print axioms ProductPacking.bound
#print axioms ProductPacking.indexed
