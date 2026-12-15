import PairWeakTransport

/-!
# Arithmetic support of the paired laws

Products that have several decompositions are counted only once. Every
prime divisor still has a unique product label. The mass of a product
is at most the smaller of the two elementary maximal atom bounds, since
fixing one nonzero factor determines the other.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory Real WeightFive.FourierCount
open scoped Classical Topology NNReal ENNReal
namespace PairedSupport
open GlobalSieve TileScales FreePairs PairCondition PairWeak
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 230000

variable {F : Type} [Field F] [NumberField F] {C ι : Type*}
  (P : Family (Axis F) C) (p : Frame ι C)
  (U : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ)

theorem rough_mul {W : ℝ} {x y : 𝓞 F} (hx : RoughPrime.rough F W x)
    (hy : RoughPrime.rough F W y) : RoughPrime.rough F W (x*y) := by
  intro m hm h
  exact (m.isPrime.mem_or_mem h).elim (hx m hm) (hy m hm)

omit [NumberField F] in
theorem cross_coprime
    (hs : ∀ j k, j ≠ k → ∀ a ∈ U j, ∀ b ∈ U k, IsCoprime a b)
    {i j : ι} (hij : i ≠ j) {v z : 𝓞 F}
    (hv : v ∈ p.values U i) (hz : z ∈ p.values U j) : IsCoprime v z := by
  obtain ⟨a,ha,b,hb,rfl⟩ := (p.mem_values U i v).mp hv
  obtain ⟨c,hc,d,hd,rfl⟩ := (p.mem_values U j z).mp hz
  exact ((hs _ _ (p.left.injective.ne hij) _ ha _ hc).mul_right
    (hs _ _ (p.apart i j) _ ha _ hd)).mul_left
    ((hs _ _ (p.apart j i).symm _ hb _ hc).mul_right
      (hs _ _ (p.right.injective.ne hij) _ hb _ hd))

omit [NumberField F] in
theorem marginal_cap {B : ℝ} (hB : 0 ≤ B)
    (hn : ∀ j, ∀ x ∈ U j, x ≠ 0)
    (ha : ∀ j, ∀ x ∈ U j, 0 < w j x ∧ w j x ≤ B)
    (ht : ∀ j, ∑ x ∈ U j, w j x = 1)
    (i : ι) (v : 𝓞 F) : p.marginal U w i v ≤ B := by
  let f : 𝓞 F → ℝ := fun z => if z = v then 1 else 0
  have he : ∑ z ∈ p.values U i, p.marginal U w i z * f z = p.marginal U w i v := by
    by_cases h : v ∈ p.values U i
    · simp [f,h]
    · have hz : p.marginal U w i v = 0 := by
        apply sum_eq_zero
        intro x _
        have hn' : x.1.val*x.2.val ≠ v := fun e =>
          h ((p.mem_values U i v).mpr ⟨_,x.1.property,_,x.2.property,e⟩)
        simp [hn']
      simp [f,h,hz]
  rw [← he,marginal_test]
  calc
    _ ≤ ∑ x ∈ U (p.left i), w (p.left i) x * B := by
      refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (ha _ x hx).1.le
      by_cases h : ∃ y ∈ U (p.right i), x*y = v
      · obtain ⟨y,hy,rfl⟩ := h
        have hinj : ∀ z, x*z = x*y ↔ z = y := fun _ => mul_right_inj' (hn _ _ hx)
        simpa [f,hinj,hy] using (ha _ _ hy).2
      · push_neg at h
        exact (sum_eq_zero (fun y hy => by simp [f,h y hy])).trans_le hB
    _ = B := by rw [← sum_mul,ht,one_mul]

/-- All properties refer to the mass assigned after merging collisions. -/
structure Valid (H W cap : ℝ) : Prop where
  valid : ∀ i, ∀ v ∈ p.values U i, v ≠ 0 ∧ RoughPrime.rough F W v ∧
    scale (H^2) v ∈ region P p i
  separate : ∀ i j, i ≠ j → ∀ v ∈ p.values U i, ∀ z ∈ p.values U j, IsCoprime v z
  atom : ∀ i, ∀ v ∈ p.values U i, 0 < p.marginal U w i v ∧ p.marginal U w i v ≤ cap
  total : ∀ i, ∑ v ∈ p.values U i, p.marginal U w i v = 1

theorem paired_valid {H W cap X ε : ℝ} (hc : 0 ≤ cap)
    (h : Discrete (RingOfIntegers.basis F) P H W cap X ε U w) :
    Valid P p U w H W cap := by
  refine ⟨?_,fun _ _ h' _ hx _ hy => cross_coprime p U h.separate h' hx hy,
    fun i v hv => ⟨p.marginal_pos U w (fun j x hx => (h.atom j x hx).1) i v hv,
      marginal_cap p U w hc (fun j x hx => (h.valid j x hx).1) h.atom h.total i v⟩,
    p.marginal_total U w h.total⟩
  intro i v hv
  have he := in_region P p i (U := U) (H := H) (fun j x hx => (h.valid j x hx).2.2) ⟨v,hv⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := (p.mem_values U i v).mp hv
  exact ⟨mul_ne_zero (h.valid _ _ hx).1 (h.valid _ _ hy).1,
    rough_mul (h.valid _ _ hx).2.1 (h.valid _ _ hy).2.1,he⟩

end PairedSupport
#print axioms PairedSupport.rough_mul
#print axioms PairedSupport.cross_coprime
#print axioms PairedSupport.marginal_cap
#print axioms PairedSupport.paired_valid
