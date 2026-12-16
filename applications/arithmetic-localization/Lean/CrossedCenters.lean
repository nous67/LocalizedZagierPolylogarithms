import Mathlib

/-! Arithmetic Localization (39). Both occurrences of the second and
third functions are counted on their *images*. No bound on the size of
the kernels of the three multiplications is needed. -/
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 1200000
namespace ArithmeticLocalization.Centers

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {a b c : R}

theorem cancel (h : IsCoprime a b) {x y : M} (ha : a • x = a • y)
    (hb : b • x = b • y) : x = y := by
  obtain ⟨u, v, e⟩ := h
  calc
    x = (u * a + v * b) • x := by rw [e, one_smul]
    _ = (u * a + v * b) • y := by
      simp only [add_smul, mul_smul, ha, hb]
    _ = y := by rw [e, one_smul]

def slice (s : Finset M) (a : R) (z : M) := s.filter fun x => a • x = z

def pairs (s : Finset M) (a : R) :=
  (s ×ˢ s).filter fun p => a • p.1 = a • p.2

def cross (b c : R) (p : M × M) := (b • p.1, c • p.2)

theorem injective (s : Finset M) (hab : IsCoprime a b) (hac : IsCoprime a c)
    (hbc : IsCoprime b c) : Set.InjOn (cross b c) (pairs s a : Set (M × M)) := by
  rintro ⟨x,y⟩ h ⟨u,v⟩ k e
  have hxy : a • x = a • y := (mem_filter.mp h).2
  have huv : a • u = a • v := (mem_filter.mp k).2
  have hx : b • x = b • u := congrArg Prod.fst e
  have hy : c • y = c • v := congrArg Prod.snd e
  have hxu : x = u := by
    apply cancel (hab.symm.mul_right hbc) hx
    rw [mul_comm a c, mul_smul, mul_smul, hxy, huv, smul_comm c a, smul_comm c a v, hy]
  have hyv : y = v := cancel hac (hxy.symm.trans (hxu ▸ huv)) hy
  exact Prod.ext hxu hyv

def energy (s : Finset M) (a : R) (u : M → ℂ) :=
  ∑ z ∈ s.image (a • ·), ‖u z‖ ^ 2

theorem fibers (s : Finset M) (a : R) (f g : M → ℝ) :
    (∑ z ∈ s.image (a • ·),
       (∑ x ∈ slice s a z, f x) * ∑ y ∈ slice s a z, g y) =
       ∑ p ∈ pairs s a, f p.1 * g p.2 := by
  have hh (p : M × M) (hp : p ∈ pairs s a) :
      a • p.1 ∈ s.image (a • ·) := mem_image_of_mem _
        (mem_product.mp (mem_filter.mp hp).1).1
  rw [← sum_fiberwise_of_maps_to (g := fun p : M × M => a • p.1) hh]
  refine sum_congr rfl fun z _ => ?_
  have he : (pairs s a).filter (fun p => a • p.1 = z) = slice s a z ×ˢ slice s a z := by
    ext ⟨x,y⟩
    simp only [pairs, slice, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨hx,hy⟩, e⟩, h⟩
      exact ⟨⟨hx,h⟩,hy,e.symm.trans h⟩
    · rintro ⟨⟨hx,h⟩,hy,k⟩
      exact ⟨⟨⟨hx,hy⟩,h.trans k.symm⟩,h⟩
  rw [he, sum_product]
  rw [sum_mul]
  simp only [mul_sum]

theorem cross_bound (s : Finset M) (hab : IsCoprime a b) (hac : IsCoprime a c)
    (hbc : IsCoprime b c) (v w : M → ℂ) :
    (∑ p ∈ pairs s a, ‖v (b • p.1)‖ ^ 2 * ‖w (c • p.2)‖ ^ 2) ≤
      energy s b v * energy s c w := by
  let wt (p : M × M) := ‖v p.1‖ ^ 2 * ‖w p.2‖ ^ 2
  have h : (pairs s a).image (cross b c) ⊆ s.image (b • ·) ×ˢ s.image (c • ·) := by
    intro p hp
    obtain ⟨⟨x,y⟩,hm,rfl⟩ := mem_image.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hm).1
    exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩
  calc
    _ = ∑ p ∈ (pairs s a).image (cross b c), wt p :=
      (sum_image (f := wt) (injective s hab hac hbc)).symm
    _ ≤ ∑ p ∈ s.image (b • ·) ×ˢ s.image (c • ·), wt p :=
      sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by unfold wt; positivity)
    _ = _ := by
      unfold energy
      rw [sum_product, sum_mul]
      simp only [wt, mul_sum]

theorem three (s : Finset M) (hab : IsCoprime a b) (hac : IsCoprime a c)
    (hbc : IsCoprime b c) (u v w : M → ℂ) :
    (∑ x ∈ s, ‖u (a • x) * v (b • x) * w (c • x)‖) ^ 2 ≤
      energy s a u * (energy s b v * energy s c w) := by
  let f (x : M) := ‖v (b • x)‖
  let g (x : M) := ‖w (c • x)‖
  let t (z : M) := ∑ x ∈ slice s a z, f x * g x
  have eq : (∑ x ∈ s, ‖u (a • x) * v (b • x) * w (c • x)‖) =
      ∑ z ∈ s.image (a • ·), ‖u z‖ * t z := by
    rw [← sum_fiberwise_of_maps_to (g := fun x => a • x) (s := s)
      (t := s.image (a • ·)) (fun x hx => mem_image_of_mem _ hx)]
    refine sum_congr rfl fun z _ => ?_
    unfold t slice
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    simp only [norm_mul, (mem_filter.mp hx).2, f, g, mul_assoc]
  rw [eq]
  refine (sum_mul_sq_le_sq_mul_sq _ (fun z => ‖u z‖) t).trans
    (mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ => sq_nonneg _))
  refine (sum_le_sum fun z _ => sum_mul_sq_le_sq_mul_sq (slice s a z) f g).trans ?_
  rw [fibers s a (fun x => f x ^ 2) (fun x => g x ^ 2)]
  exact cross_bound s hab hac hbc v w

end ArithmeticLocalization.Centers
#print axioms ArithmeticLocalization.Centers.three
