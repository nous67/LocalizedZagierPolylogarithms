import ArcTransport
import IdealPacking

/-!
# Multiplicity of overlapping packets in a finite torus covering

Use the actual lifted target centre in a fixed lift of the target point.
Different lifts of a single torus centre may all contribute. The proof
does not require injectivity on arcs or disjointness of their images.
-/

open MeasureTheory Finset
open scoped Classical

namespace PacketMultiplicity

variable {G E ι : Type*} [AddCommGroup G] {φ : G →+ G} [Fintype φ.ker]
  {S : Set G} {N D : ℕ}

/-- Every hit can be recovered from a lifted centre and a source label.
The same label may be used with multiple lifts of a projected centre. -/
theorem hits_le (lifted : G → Finset E) (labels : E → Finset ι)
    (read : G → E → ι → G)
    (cover : ∀ x ∈ S, ∃ z ∈ lifted (φ x), ∃ i ∈ labels z, read (φ x) z i = x)
    (packing : ∀ y, (lifted y).card ≤ N)
    (mult : ∀ z, (labels z).card ≤ D) (x : G) :
    (ArcTransport.hits φ S x).card ≤ N * D := by
  let codes := (lifted (φ x)).sigma labels
  let point (k : φ.ker) := (k : G) + x
  have inj : Function.Injective point := fun _ _ h => Subtype.ext (add_right_cancel h)
  let decode (p : Σ _ : E, ι) := read (φ x) p.1 p.2
  have sub : (ArcTransport.hits φ S x).image point ⊆ codes.image decode := by
    intro t ht
    obtain ⟨k, hk, rfl⟩ := mem_image.mp ht
    have hh := cover _ (ArcTransport.mem_hits.mp hk)
    rw [ArcTransport.map_shift] at hh
    obtain ⟨z, hz, i, hi, he⟩ := hh
    exact mem_image.mpr ⟨⟨z, i⟩, mem_sigma.mpr ⟨hz, hi⟩, he⟩
  calc
    _ = ((ArcTransport.hits φ S x).image point).card :=
      (card_image_of_injective _ inj).symm
    _ ≤ (codes.image decode).card := card_le_card sub
    _ ≤ codes.card := card_image_le
    _ = ∑ z ∈ lifted (φ x), (labels z).card := card_sigma _ _
    _ ≤ ∑ _z ∈ lifted (φ x), D := sum_le_sum fun z _ => mult z
    _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (packing _)

variable [AddCommGroup E] [Fintype ι]

/-- Source arcs in the quotient G are described using an additive projection π
from E and a lift A of the covering. The measurable set S can be any subset
of the covered region. The candidate lists are finite for each y separately. -/
structure Geometry (φ : G →+ G) (π : E →+ G) (A : E →+ E)
    (θ : ι → G) (S : Set G) where
  sectionOf : G → E
  proj : ∀ y, π (sectionOf y) = y
  intertwine : ∀ e, π (A e) = φ (π e)
  injective : Function.Injective A
  window : ι → Set E
  cover : ∀ x ∈ S, ∃ i, ∃ e ∈ window i, x = θ i + π e
  lifted : G → Finset E
  admissible : ∀ i, ∀ e ∈ window i, ∀ y, φ (θ i + π e) = y →
    sectionOf y - A e ∈ lifted y

variable {π : E →+ G} {A : E →+ E} {θ : ι → G}

/-- For a fixed target y, the source centre and the lifted target centre
determine the full source point. No choice of a measurable lift is needed. -/
theorem geometry_hits (geo : Geometry φ π A θ S)
    (packing : ∀ y, (geo.lifted y).card ≤ N)
    (mult : ∀ z : G, (univ.filter fun i => φ (θ i) = z).card ≤ D)
    (x : G) : (ArcTransport.hits φ S x).card ≤ N * D := by
  refine hits_le geo.lifted (fun z => univ.filter fun i => φ (θ i) = π z)
    (fun y z i => θ i + π (Function.invFun A (geo.sectionOf y - z))) ?_
    packing (fun z => mult (π z)) x
  intro t ht
  obtain ⟨i, e, he, rfl⟩ := geo.cover _ ht
  refine ⟨_, geo.admissible i e he _ rfl, i, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
  · rw [map_sub, geo.proj, geo.intertwine, map_add, add_sub_cancel_right]
  · simp only [sub_sub_cancel, Function.leftInverse_invFun geo.injective e]

/-- Arithmetic version. Within a projected fibre the possible original
centres differ by points of a prescribed finite subgroup H. -/
theorem subgroup_hits (geo : Geometry φ π A θ S)
    (packing : ∀ y, (geo.lifted y).card ≤ N)
    (H : AddSubgroup G) [Fintype H] (distinct : Function.Injective θ)
    (collision : ∀ i j, φ (θ i) = φ (θ j) → θ i - θ j ∈ H)
    (x : G) : (ArcTransport.hits φ S x).card ≤ N * Fintype.card H :=
  geometry_hits geo packing
    (ArcTransport.centre_multiplicity (label := fun i => φ (θ i)) H distinct collision) x

section Integrals

variable [MeasurableSpace G] [MeasurableAdd G] {μ : Measure G}
    [Measure.IsAddLeftInvariant μ]

/-- Integrate an arbitrary nonnegative integrable test against the
restricted pullback, averaging all translates by the kernel. -/
theorem integral (geo : Geometry φ π A θ S)
    (packing : ∀ y, (geo.lifted y).card ≤ N)
    (mult : ∀ z : G, (univ.filter fun i => φ (θ i) = z).card ≤ D)
    (hp : MeasurePreserving φ μ μ) (hs : MeasurableSet S)
    {f : G → ℝ} (hf : Integrable f μ) (pos : ∀ y, 0 ≤ f y) :
    (Fintype.card φ.ker : ℝ) * (∫ x in S, f (φ x) ∂μ) ≤
      (N : ℝ) * D * ∫ y, f y ∂μ := by
  have h := ArcTransport.restricted_integral hp hs MeasurableSet.univ
    (fun _ _ => Set.mem_univ _) (geometry_hits geo packing mult) hf pos
  simpa only [Measure.restrict_univ, Nat.cast_mul] using h

end Integrals

section Haar

variable [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [Measure.IsAddHaarMeasure μ]

/-- Overlapping packets on compact groups, with the degree and both
multiplicity factors explicit. -/
theorem energy (geo : Geometry φ π A θ S)
    (packing : ∀ y, (geo.lifted y).card ≤ N)
    (mult : ∀ z : G, (univ.filter fun i => φ (θ i) = z).card ≤ D)
    (hc : Continuous φ) (hs : Function.Surjective φ) (hS : MeasurableSet S)
    (T : C(G, ℂ)) :
    (Fintype.card φ.ker : ℝ) * (∫ x in S, ‖T (φ x)‖ ^ 2 ∂μ) ≤
      (N : ℝ) * D * ∫ y, ‖T y‖ ^ 2 ∂μ := by
  have ht : Integrable (fun y => ‖T y‖ ^ 2) μ :=
    (T.continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact integral geo packing mult (AddMonoidHom.measurePreserving hc hs rfl)
    hS ht (fun _ => sq_nonneg _)

/-- Parseval for an orthonormal family of frequencies, including the case
of a measurable subset of a packet rather than an entire union. -/
theorem parseval (geo : Geometry φ π A θ S)
    (packing : ∀ y, (geo.lifted y).card ≤ N)
    (mult : ∀ z : G, (univ.filter fun i => φ (θ i) = z).card ≤ D)
    (hc : Continuous φ) (hs : Function.Surjective φ) (hS : MeasurableSet S)
    {U : Type*} [Fintype U] (χ : U → C(G, ℂ)) (a : U → ℂ)
    (orth : Orthonormal ℂ fun u => ContinuousMap.toLp 2 μ ℂ (χ u)) :
    (Fintype.card φ.ker : ℝ) * (∫ x in S, ‖(∑ u, a u • χ u) (φ x)‖ ^ 2 ∂μ) ≤
      (N : ℝ) * D * ∑ u, ‖a u‖ ^ 2 := by
  let T := ∑ u, a u • χ u
  have eq : (∫ y, ‖T y‖ ^ 2 ∂μ) = ∑ u, ‖a u‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    simp only [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.ofReal_sum]
    rw [← ContinuousMap.inner_toLp μ T T]
    unfold T
    simp only [map_sum, map_smul]
    rw [orth.inner_sum a a Finset.univ]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [← eq]
  exact energy geo packing mult hc hs hS T

/-- Final scaled estimate (B). Y and R stand for the d-th powers of the
two lengths, M for the overlap term. The bounds for the box count and
the coefficient energy may use arbitrary real constants. -/
theorem scaled (geo : Geometry φ π A θ S)
    (H : AddSubgroup G) [Fintype H] (distinct : Function.Injective θ)
    (collision : ∀ i j, φ (θ i) = φ (θ j) → θ i - θ j ∈ H)
    (hc : Continuous φ) (hs : Function.Surjective φ) (hS : MeasurableSet S)
    {U : Type*} [Fintype U] (χ : U → C(G, ℂ)) (a : U → ℂ)
    (orth : Orthonormal ℂ fun u => ContinuousMap.toLp 2 μ ℂ (χ u))
    {Y R M cY cE cP : ℝ} (hR : 0 ≤ R) (hY : 0 ≤ cY)
    (ratio : Y ≤ cY * Fintype.card φ.ker * R)
    (coeff : R * (∑ u, ‖a u‖ ^ 2) ≤ cE)
    (packing : ∀ y, ((geo.lifted y).card : ℝ) ≤ cP * (1 + M)) :
    Y * (∫ x in S, ‖(∑ u, a u • χ u) (φ x)‖ ^ 2 ∂μ) ≤
      cY * cE * cP * Fintype.card H * (1 + M) := by
  let B := cP * (1 + M)
  have hB : 0 ≤ B := (Nat.cast_nonneg _).trans (packing 0)
  have hN : ∀ y, (geo.lifted y).card ≤ ⌊B⌋₊ := fun y => Nat.le_floor (packing y)
  have h := parseval geo hN
    (ArcTransport.centre_multiplicity (label := fun i => φ (θ i)) H distinct collision)
    hc hs hS χ a orth
  let I := ∫ x in S, ‖(∑ u, a u • χ u) (φ x)‖ ^ 2 ∂μ
  have hi : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  let W := ∑ u, ‖a u‖ ^ 2
  calc
    _ ≤ cY * Fintype.card φ.ker * R * I := mul_le_mul_of_nonneg_right ratio hi
    _ = cY * R * (Fintype.card φ.ker * I) := by ring
    _ ≤ cY * R * (⌊B⌋₊ * (Fintype.card H : ℝ) * W) :=
      mul_le_mul_of_nonneg_left h (mul_nonneg hY hR)
    _ = cY * Fintype.card H * (⌊B⌋₊ * (R * W)) := by ring
    _ ≤ cY * Fintype.card H * (B * cE) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_mul (Nat.floor_le hB) coeff (mul_nonneg hR (sum_nonneg fun _ _ => sq_nonneg _)) hB
    _ = _ := by unfold B; ring

end Haar

/-- A family of dyadic boxes may overlap arbitrarily. At each y it is
enough that the candidate lifts are covered and that each box satisfies
the indicated estimate. -/
theorem boxes {α β : Type*} (P : Finset α) (J : Finset β) (box : β → Finset α)
    (cover : ∀ z ∈ P, ∃ j ∈ J, z ∈ box j) {L B : ℝ} (hB : 0 ≤ B)
    (count : (J.card : ℝ) ≤ L) (each : ∀ j ∈ J, ((box j).card : ℝ) ≤ B) :
    (P.card : ℝ) ≤ L * B := by
  have sub : P ⊆ J.biUnion box := fun z hz => mem_biUnion.mpr (cover z hz)
  have h : P.card ≤ ∑ j ∈ J, (box j).card :=
    (card_le_card sub).trans card_biUnion_le
  calc
    _ ≤ ∑ j ∈ J, ((box j).card : ℝ) := by exact_mod_cast h
    _ ≤ ∑ _j ∈ J, B := sum_le_sum each
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right count hB

/-- One dyadic conductor scale T contributes the product of the box
volume x/(D*T*R) and the reciprocal separation T²/G. Here R is the
d-th power of the free length. This product never exceeds M. -/
theorem dyadic {x D T R G : ℝ} (hx : 0 ≤ x) (hD : 0 < D) (hT : 0 < T)
    (hR : 0 < R) (hG : 0 < G) (scale : D * T ≤ x) :
    x / (D*T*R) * (T^2/G) ≤ x^2 / (D^2 * G * R) := by
  calc
    _ = x * (D * T) / (D^2 * G * R) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right
      (by rw [sq]; exact mul_le_mul_of_nonneg_left scale hx) (by positivity)


section Grid

variable {α κ : Type*} [Fintype κ]

/-- Pack points in a half-open unit box by scaled coordinate floors.
No lattice or group structure on the points is needed. -/
theorem grid (P : Finset α) (coord : α → κ → ℝ)
    (inside : ∀ z ∈ P, ∀ i, coord z i ∈ Set.Ico (0 : ℝ) 1)
    {n : ℕ} (hn : 0 < n)
    (sep : ∀ z ∈ P, ∀ w ∈ P, z ≠ w →
      (∀ i, |coord z i - coord w i| ≤ 1 / (n : ℝ)) → False) :
    P.card ≤ n ^ Fintype.card κ := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let code : P → κ → Fin n := fun z i =>
    ⟨⌊(n : ℝ) * coord z.val i⌋₊, Nat.floor_lt (by
      exact mul_nonneg hn'.le (inside _ z.property i).1) |>.mpr (by
        simpa only [mul_one] using mul_lt_mul_of_pos_left (inside _ z.property i).2 hn')⟩
  have inj : Function.Injective code := by
    intro z w eq
    apply Subtype.ext
    by_contra h
    apply sep z z.property w w.property h
    intro i
    have he : ⌊(n : ℝ) * coord z.val i⌋₊ = ⌊(n : ℝ) * coord w.val i⌋₊ :=
      congrArg Fin.val (congrFun eq i)
    have zl := Nat.floor_le (mul_nonneg hn'.le (inside _ z.property i).1)
    have zu := Nat.lt_floor_add_one ((n : ℝ) * coord z.val i)
    have wl := Nat.floor_le (mul_nonneg hn'.le (inside _ w.property i).1)
    have wu := Nat.lt_floor_add_one ((n : ℝ) * coord w.val i)
    rw [he] at zl zu
    rw [le_div_iff₀ hn', mul_comm, ← abs_of_pos hn', ← abs_mul, abs_le]
    constructor <;> linarith only [zl, zu, wl, wu]
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective code inj

/-- Product separation of normalized differences implies an explicit
one-box count. The normalized coordinate defect t bounds each local
distance after factoring out its box width. Volume denotes the product
of those widths, including the factors for complex places. -/
theorem packed (P : Finset α) (coord : α → κ → ℝ)
    (inside : ∀ z ∈ P, ∀ i, coord z i ∈ Set.Ico (0 : ℝ) 1)
    (hd : 0 < Fintype.card κ) {V G : ℝ} (hv : 0 ≤ V) (hg : 0 < G)
    (sep : ∀ z ∈ P, ∀ w ∈ P, z ≠ w → ∀ t : ℝ, 0 ≤ t →
      (∀ i, |coord z i - coord w i| ≤ t) → G ≤ V * t ^ Fintype.card κ) :
    (P.card : ℝ) ≤ max 1 (2 ^ Fintype.card κ * (V / G)) := by
  obtain ⟨n, hn, lo, hi⟩ := IdealPacking.modulus _ hd 1 (V / G)
    le_rfl (div_nonneg hv hg.le)
  rw [mul_one] at lo hi
  have hs : P.card ≤ n ^ Fintype.card κ := by
    refine grid P coord inside hn ?_
    intro z hz w hw h close
    have ht := sep z hz w hw h (1 / n) (by positivity) close
    rw [div_pow, one_pow, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)] at ht
    exact lo.not_ge ((le_div_iff₀ hg).mpr (by rwa [mul_comm]))
  exact le_trans (by exact_mod_cast hs : (P.card : ℝ) ≤ (n : ℝ)^Fintype.card κ) hi

/-- Combine all conductor bins and all overlapping boxes. In this
statement the separation and volume constants are combined into C.
The final factor is exactly one plus the overlap term. -/
theorem dyadic_packing {β : Type*} (P : Finset α) (J : Finset β)
    (box : β → Finset α) (coord : β → α → κ → ℝ)
    (cover : ∀ z ∈ P, ∃ j ∈ J, z ∈ box j)
    (inside : ∀ j ∈ J, ∀ z ∈ box j, ∀ i, coord j z i ∈ Set.Ico (0 : ℝ) 1)
    (hd : 0 < Fintype.card κ)
    {L C x D R G : ℝ} (count : (J.card : ℝ) ≤ L)
    (hc : 1 ≤ C) (hx : 0 ≤ x) (hD : 0 < D) (hR : 0 < R) (hG : 0 < G)
    (T : β → ℝ) (ht : ∀ j ∈ J, 0 < T j) (scale : ∀ j ∈ J, D * T j ≤ x)
    (sep : ∀ j ∈ J, ∀ z ∈ box j, ∀ w ∈ box j, z ≠ w → ∀ t : ℝ, 0 ≤ t →
      (∀ i, |coord j z i - coord j w i| ≤ t) →
        G / T j ^ 2 ≤ C * (x / (D*T j*R)) * t ^ Fintype.card κ) :
    (P.card : ℝ) ≤ L * (2 ^ Fintype.card κ * C) * (1 + x^2 / (D^2 * G * R)) := by
  have hc' : 0 < C := lt_of_lt_of_le zero_lt_one hc
  rw [mul_assoc L]
  refine boxes P J box cover (by positivity) count ?_
  intro j hj
  have hT := ht j hj
  have m := dyadic hx hD hT hR hG (scale j hj)
  have b := packed (box j) (coord j) (inside j hj) hd
    (show 0 ≤ C * (x / (D*T j*R)) by positivity)
    (show 0 < G / T j ^ 2 by positivity) (sep j hj)
  refine b.trans (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hc)
      (le_add_of_nonneg_right (by positivity))
  · calc
      _ = 2 ^ Fintype.card κ * C * (x / (D * T j * R) * (T j ^ 2 / G)) := by
        rw [div_div_eq_mul_div]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (m.trans (le_add_of_nonneg_left zero_le_one))
        (by positivity)

end Grid


end PacketMultiplicity

#print axioms PacketMultiplicity.hits_le
#print axioms PacketMultiplicity.geometry_hits
#print axioms PacketMultiplicity.subgroup_hits
#print axioms PacketMultiplicity.integral
#print axioms PacketMultiplicity.energy
#print axioms PacketMultiplicity.parseval
#print axioms PacketMultiplicity.scaled
#print axioms PacketMultiplicity.boxes
#print axioms PacketMultiplicity.dyadic
#print axioms PacketMultiplicity.grid
#print axioms PacketMultiplicity.packed
#print axioms PacketMultiplicity.dyadic_packing
