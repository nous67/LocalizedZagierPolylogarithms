import ExactLevel

/-!
# Passing from rectangle estimates to Lipschitz tests

Here Ω indexes the finite set of label tuples, X their scaled locations, and
J the cells of a grid. The nonnegative joint masses p ω u record the residue
of each tuple. The full collision estimate is used only on the approximation
error, so that this part of the bound is independent of the number of cells.
-/

noncomputable section
open Finset UnitMixing ResidueEnergy
open scoped Classical NNReal

namespace MixingTransfer

variable {G J Ω X : Type*} [Fintype G] [Fintype J] [Fintype Ω]

/-- Counting ℓ² norm multiplied by the square root of the ring size. -/
def scaled (n : ℕ) (f : G → ℂ) : ℝ :=
  Real.sqrt n * ‖(WithLp.linearEquiv 2 ℂ (G → ℂ)).symm f‖

lemma scaled_sq (n : ℕ) (f : G → ℂ) :
    scaled n f ^ 2 = (n : ℝ) * ∑ u, ‖f u‖ ^ 2 := by
  rw [scaled, mul_pow, Real.sq_sqrt (by positivity)]
  exact congrArg ((n : ℝ) * ·)
    (EuclideanSpace.norm_sq_eq (WithLp.toLp 2 f : EuclideanSpace ℂ G))

lemma scaled_nonneg (n : ℕ) (f : G → ℂ) : 0 ≤ scaled n f := by
  unfold scaled
  positivity

lemma scaled_add (n : ℕ) (f g : G → ℂ) :
    scaled n (f + g) ≤ scaled n f + scaled n g := by
  unfold scaled
  rw [map_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)

lemma scaled_sum (n : ℕ) (f : J → G → ℂ) :
    scaled n (∑ j, f j) ≤ ∑ j, scaled n (f j) := by
  unfold scaled
  rw [map_sum, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

def center (f : G → ℂ) (g : G) := f g - avg f

section
variable [CommGroup G]

/-- Deleting the trivial Fourier coefficient is a contraction. -/
lemma scaled_center (n : ℕ) (f : G → ℂ) : scaled n (center f) ≤ scaled n f := by
  apply (sq_le_sq₀ (scaled_nonneg _ _) (scaled_nonneg _ _)).mp
  rw [scaled_sq, scaled_sq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  apply (mul_le_mul_iff_right₀ hpos).mp
  rw [← UnitMixing.parseval, ← UnitMixing.parseval]
  refine sum_le_sum fun χ _ => ?_
  unfold center
  rw [coeff_center]
  split
  · simp
  · exact le_rfl

end

lemma center_add (f g : G → ℂ) : center (f + g) = center f + center g := by
  ext x : 1
  simp only [center, Pi.add_apply, avg, sum_add_distrib, add_div]
  ring

lemma center_step (z : J → ℂ) (b : J → G → ℂ) :
    center (fun u => ∑ j, z j * b j u) =
      ∑ j, fun u => z j * center (b j) u := by
  ext u : 1
  simp only [center, avg, sum_apply, mul_sub, sum_sub_distrib]
  rw [sum_comm, sum_div]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum, mul_div_assoc]

section
variable [CommGroup G]

/-- The per-cell bound is for the remaining product, after removing one
label with small nontrivial Fourier coefficients. -/
def Screened (n : ℕ) (δ B : ℝ) (m : G → ℂ) : Prop :=
  ∃ a b : G → ℂ, m = conv a b ∧
    (∀ χ : Mode G, χ ≠ 0 → ‖coeff a χ‖ ≤ δ) ∧
    (n : ℝ) * (∑ u, ‖b u‖ ^ 2) ≤ B ^ 2

lemma step_bound (n : ℕ) (z : J → ℂ) (b : J → G → ℂ)
    {δ B : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hz : ∀ j, ‖z j‖ ≤ 1)
    (h : ∀ j, Screened n δ B (b j)) :
    scaled n (center (fun u => ∑ j, z j * b j u)) ≤
      (Fintype.card J : ℝ) * (δ * B) := by
  rw [center_step]
  refine (scaled_sum _ _).trans ?_
  rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun j _ => ?_
  obtain ⟨a,c,he,ha,hc⟩ := h j
  rw [he]
  apply (sq_le_sq₀ (scaled_nonneg _ _) (by positivity)).mp
  rw [scaled_sq, mul_pow]
  calc
    _ ≤ (n : ℝ) * ∑ u, ‖center (conv a c) u‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine sum_le_sum fun u _ => ?_
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hz j)
    _ ≤ (n : ℝ) * (δ ^ 2 * ∑ u, ‖c u‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (convolution_variance a c ha) (by positivity)
    _ ≤ _ := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hc (sq_nonneg _)

end

/-- Residue masses weighted by a function on the original tuples. -/
def mass (p : Ω → G → ℝ) (w : Ω → ℂ) (u : G) : ℂ :=
  ∑ ω, (p ω u : ℂ) * w ω

def cell (p : Ω → G → ℝ) (k : Ω → J) (j : J) (u : G) : ℂ :=
  ∑ ω ∈ univ.filter (fun ω => k ω = j), (p ω u : ℂ)

omit [Fintype G] in
lemma grid_identity (p : Ω → G → ℝ) (k : Ω → J) (w : Ω → ℂ) (z : J → ℂ) :
    mass p w = (fun u => ∑ j, z j * cell p k j u) +
      mass p (fun ω => w ω - z (k ω)) := by
  ext u : 1
  simp only [mass, Pi.add_apply, mul_sub, sum_sub_distrib]
  suffices (∑ j, z j * cell p k j u) = ∑ ω, (p ω u : ℂ) * z (k ω) by
    rw [this]
    ring
  rw [← sum_fiberwise (univ : Finset Ω) k (fun ω => (p ω u : ℂ) * z (k ω))]
  refine sum_congr rfl fun j _ => ?_
  rw [cell, mul_sum]
  exact sum_congr rfl fun ω hω => by rw [(mem_filter.mp hω).2, mul_comm]

omit [Fintype G] in
lemma mass_le {p : Ω → G → ℝ} (hp : ∀ ω u, 0 ≤ p ω u)
    {w : Ω → ℂ} {E : ℝ} (hw : ∀ ω, ‖w ω‖ ≤ E) (u : G) :
    ‖mass p w u‖ ≤ E * ∑ ω, p ω u := by
  rw [mass, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun ω _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp ω u), mul_comm]
  exact mul_le_mul_of_nonneg_right (hw ω) (hp ω u)

/-- A uniform bound E on the error costs E times the unweighted collision norm C.
In particular there is no factor involving the number of cells. -/
lemma error_bound {p : Ω → G → ℝ} (hp : ∀ ω u, 0 ≤ p ω u)
    {w : Ω → ℂ} {E C : ℝ} (hE : 0 ≤ E) (hC : 0 ≤ C)
    (hw : ∀ ω, ‖w ω‖ ≤ E) {n : ℕ}
    (hc : (n : ℝ) * (∑ u, (∑ ω, p ω u) ^ 2) ≤ C ^ 2) :
    scaled n (mass p w) ≤ E * C := by
  apply (sq_le_sq₀ (scaled_nonneg _ _) (by positivity)).mp
  rw [scaled_sq, mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (sq_nonneg E))
  rw [mul_left_comm (E^2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (mass_le hp hw u) _

variable [CommGroup G] [PseudoMetricSpace X]

/-- The test need not be a product. A Lipschitz condition on the space
of scaled tuples and a partition with nearby representatives suffice. -/
theorem lipschitz_mixing {p : Ω → G → ℝ} (hp : ∀ ω u, 0 ≤ p ω u)
    (k : Ω → J) (x : Ω → X) (rep : J → X) {w : X → ℂ} {L : ℝ≥0}
    (hw : ∀ t, ‖w t‖ ≤ 1) (hlip : LipschitzWith L w)
    {n : ℕ} {δ B C r : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hmesh : ∀ ω, dist (x ω) (rep (k ω)) ≤ r)
    (hc : (n : ℝ) * (∑ u, (∑ ω, p ω u) ^ 2) ≤ C ^ 2)
    (hs : ∀ j, Screened n δ B (cell p k j)) :
    scaled n (center (mass p (w ∘ x))) ≤
      (Fintype.card J : ℝ) * (δ * B) + (L : ℝ) * r * C := by
  rw [grid_identity p k (w ∘ x) (w ∘ rep), center_add]
  refine (scaled_add _ _ _).trans (add_le_add
    (step_bound n _ _ hδ hB (fun j => hw (rep j)) hs) ?_)
  refine (scaled_center _ _).trans (error_bound hp (by positivity) hC ?_ hc)
  intro ω
  simpa only [Function.comp_apply, dist_eq_norm_sub] using
    hlip.dist_le_mul_of_le (hmesh ω)

variable {R K : Type*} [CommRing R] [Fintype R] [Field K] [Fintype K]

/-- The crude branch of the exceptional conductor bound, valid for any
additive frequencies, even without a field quotient or character screening. -/
theorem unrestricted {p : Ω → Rˣ → ℝ} (hp : ∀ ω u, 0 ≤ p ω u)
    (T : Finset (AddChar R ℂ)) {w : Ω → ℂ} (hw : ∀ ω, ‖w ω‖ ≤ 1)
    {C : ℝ} (hC : 0 ≤ C)
    (hc : (Fintype.card R : ℝ) * (∑ u, (∑ ω, p ω u) ^ 2) ≤ C ^ 2) :
    (∑ ψ ∈ T, ‖transform (mass p w) ψ‖ ^ 2) ≤ C ^ 2 := by
  have h := error_bound hp zero_le_one hC hw hc
  rw [one_mul] at h
  calc
    _ ≤ ∑ ψ : AddChar R ℂ, ‖transform (mass p w) ψ‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    _ = scaled (Fintype.card R) (mass p w) ^ 2 := by rw [scaled_sq, additive_parseval]
    _ ≤ _ := pow_le_pow_left₀ (scaled_nonneg _ _) h _

/-- Separate the constant character contribution once for the full test.
The field-quotient term does not grow with the number of cells. -/
theorem exact_bound (f : R →+* K) (hf : Function.Surjective f)
    (T : Finset (AddChar R ℂ)) (ht : ∀ ψ ∈ T, ExactLevel.Exact ψ)
    (m : Rˣ → ℂ) (hm : ‖∑ u, m u‖ ≤ 1)
    {A : ℝ} (ha : scaled (Fintype.card R) (center m) ≤ A) :
    (∑ ψ ∈ T, ‖transform m ψ‖ ^ 2) ≤ 2 * A ^ 2 +
      2 * (((Fintype.card R : ℝ) / Fintype.card Rˣ) ^ 2 / Fintype.card K) := by
  refine (restricted_energy T m).trans (add_le_add ?_ ?_)
  · have h := pow_le_pow_left₀ (scaled_nonneg _ _) ha 2
    rw [scaled_sq] at h
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  · have h := pow_le_pow_left₀ (norm_nonneg _) hm 2
    rw [one_pow] at h
    exact mul_le_mul (mul_le_of_le_one_right (by norm_num) h)
      (ExactLevel.unit_energy f hf T ht) (by positivity) (by norm_num)

/-- The exact-conductor estimate for a general complex Lipschitz weight.
All constants are explicit. The only grid-dependent loss is in front
of the nontrivial multiplicative Fourier bound δ. -/
theorem lipschitz_exact (f : R →+* K) (hf : Function.Surjective f)
    (T : Finset (AddChar R ℂ)) (ht : ∀ ψ ∈ T, ExactLevel.Exact ψ)
    {p : Ω → Rˣ → ℝ} (hp : ∀ ω u, 0 ≤ p ω u) (htotal : ∑ u, ∑ ω, p ω u ≤ 1)
    (k : Ω → J) (x : Ω → X) (rep : J → X) {w : X → ℂ} {L : ℝ≥0}
    (hw : ∀ t, ‖w t‖ ≤ 1) (hlip : LipschitzWith L w)
    {δ B C r : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hmesh : ∀ ω, dist (x ω) (rep (k ω)) ≤ r)
    (hc : (Fintype.card R : ℝ) * (∑ u, (∑ ω, p ω u) ^ 2) ≤ C ^ 2)
    (hs : ∀ j, Screened (Fintype.card R) δ B (cell p k j)) :
    (∑ ψ ∈ T, ‖transform (mass p (w ∘ x)) ψ‖ ^ 2) ≤
      2 * ((Fintype.card J : ℝ) * (δ * B) + (L : ℝ) * r * C) ^ 2 +
      2 * (((Fintype.card R : ℝ) / Fintype.card Rˣ) ^ 2 / Fintype.card K) := by
  refine exact_bound f hf T ht _ ?_
    (lipschitz_mixing hp k x rep hw hlip hδ hB hC hr hmesh hc hs)
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum fun u _ => ?_) htotal)
  simpa only [one_mul] using
    (mass_le (w := w ∘ x) hp (fun ω => hw (x ω)) u)

section Independent

variable {Ξ I : Type*} [Fintype Ξ] [Fintype I]

/-- Independent first label and remaining tuple with multiplied residues.
A deterministic residue corresponds to a law supported at one unit per row. -/
def joint (p : Ω → G → ℝ) (q : Ξ → G → ℝ) (s : Ω × Ξ) (u : G) : ℝ :=
  ∑ y, p s.1 y * q s.2 (u / y)

omit [Fintype Ω] [Fintype Ξ] in
lemma joint_sum (p : Ω → G → ℝ) (q : Ξ → G → ℝ)
    (s : Finset Ω) (t : Finset Ξ) (u : G) :
    ∑ v ∈ s ×ˢ t, joint p q v u =
      ∑ y, (∑ ω ∈ s, p ω y) * ∑ ξ ∈ t, q ξ (u / y) := by
  unfold joint
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by rw [sum_product, sum_mul_sum]

omit [Fintype J] [Fintype I] in
lemma joint_cell (p : Ω → G → ℝ) (q : Ξ → G → ℝ)
    (k : Ω → J) (l : Ξ → I) (j : J) (i : I) :
    cell (joint p q) (Prod.map k l) (j,i) = conv (cell p k j) (cell q l i) := by
  ext u : 1
  calc
    _ = ∑ v ∈ (univ.filter fun ω => k ω = j) ×ˢ (univ.filter fun ξ => l ξ = i),
          (joint p q v u : ℂ) := by
      unfold cell
      refine sum_congr ?_ (fun v _ => rfl)
      ext ⟨ω,ξ⟩
      simp
    _ = _ := by
      rw [← Complex.ofReal_sum, joint_sum]
      simp only [cell, conv, Complex.ofReal_sum, Complex.ofReal_mul]

lemma joint_univ (p : Ω → G → ℝ) (q : Ξ → G → ℝ) (u : G) :
    ∑ v, joint p q v u = ∑ y, (∑ ω, p ω y) * ∑ ξ, q ξ (u / y) := by
  simpa only [univ_product_univ] using joint_sum p q univ univ u

/-- Nonnegative joint masses with total at most one. -/
structure Law (p : Ω → G → ℝ) : Prop where
  nonneg : ∀ ω u, 0 ≤ p ω u
  total : ∑ u, ∑ ω, p ω u ≤ 1

lemma joint_law {p : Ω → G → ℝ} {q : Ξ → G → ℝ} (hp : Law p) (hq : Law q) :
    Law (joint p q) := by
  constructor
  · exact fun v u => sum_nonneg fun y _ => mul_nonneg (hp.nonneg v.1 y) (hq.nonneg v.2 _)
  · simp_rw [joint_univ]
    rw [sum_comm]
    refine le_trans (sum_le_sum fun y _ => ?_) hp.total
    rw [← mul_sum]
    apply mul_le_of_le_one_right (sum_nonneg fun ω _ => hp.nonneg ω y)
    exact (Equiv.sum_comp (Equiv.divRight y) (fun u => ∑ ξ, q ξ u)).trans_le hq.total

/-- A per-residue atom bound for the remaining product is preserved by
averaging over translates induced by the first label. -/
lemma joint_cap {p : Ω → G → ℝ} (hp : Law p) {q : Ξ → G → ℝ}
    {n : ℕ} {B : ℝ} (hcap : ∀ u, (n : ℝ) * (∑ ξ, q ξ u) ≤ B ^ 2) (u : G) :
    (n : ℝ) * (∑ v, joint p q v u) ≤ B ^ 2 := by
  rw [joint_univ, mul_sum]
  calc
    _ ≤ ∑ y, (∑ ω, p ω y) * B ^ 2 := by
      refine sum_le_sum fun y _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hcap _) (sum_nonneg fun ω _ => hp.nonneg ω y)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_of_le_one_left (sq_nonneg _) hp.total

omit [CommGroup G] in
lemma collision {q : Ξ → G → ℝ} (hq : Law q) {n : ℕ} {B : ℝ}
    (hcap : ∀ u, (n : ℝ) * (∑ ξ, q ξ u) ≤ B ^ 2) :
    (n : ℝ) * (∑ u, (∑ ξ, q ξ u) ^ 2) ≤ B ^ 2 := by
  calc
    _ ≤ B ^ 2 * ∑ u, ∑ ξ, q ξ u := by
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun u _ => ?_
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hcap _) (sum_nonneg fun ξ _ => hq.nonneg ξ u)
    _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) hq.total

omit [CommGroup G] [Fintype I] in
lemma cell_collision {q : Ξ → G → ℝ} (hq : Law q) {n : ℕ} {B : ℝ}
    (hcap : ∀ u, (n : ℝ) * (∑ ξ, q ξ u) ≤ B ^ 2) (l : Ξ → I) (i : I) :
    (n : ℝ) * (∑ u, ‖cell q l i u‖ ^ 2) ≤ B ^ 2 := by
  refine le_trans ?_ (collision hq hcap)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine sum_le_sum fun u _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
  rw [cell, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg
    (sum_nonneg fun ξ _ => hq.nonneg ξ u)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ξ _ _ => hq.nonneg ξ u


/-- Full transfer with only a nontrivial character estimate for each
first-label rectangle and a single atom cap for the remaining product.
No collision or mixing estimate on the weighted tuples is assumed. -/
theorem independent_exact (f : R →+* K) (hf : Function.Surjective f)
    (T : Finset (AddChar R ℂ)) (ht : ∀ ψ ∈ T, ExactLevel.Exact ψ)
    {p : Ω → Rˣ → ℝ} {q : Ξ → Rˣ → ℝ} (hp : Law p) (hq : Law q)
    (k : Ω → J) (l : Ξ → I) (x : Ω × Ξ → X) (rep : J × I → X)
    {w : X → ℂ} {L : ℝ≥0} (hw : ∀ t, ‖w t‖ ≤ 1) (hlip : LipschitzWith L w)
    {δ B r : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (hmesh : ∀ v, dist (x v) (rep (Prod.map k l v)) ≤ r)
    (hcap : ∀ u, (Fintype.card R : ℝ) * (∑ ξ, q ξ u) ≤ B ^ 2)
    (hs : ∀ j, ∀ χ : Mode Rˣ, χ ≠ 0 → ‖coeff (cell p k j) χ‖ ≤ δ) :
    (∑ ψ ∈ T, ‖transform (mass (joint p q) (w ∘ x)) ψ‖ ^ 2) ≤
      2 * ((Fintype.card (J × I) : ℝ) * (δ * B) + (L : ℝ) * r * B) ^ 2 +
      2 * (((Fintype.card R : ℝ) / Fintype.card Rˣ) ^ 2 / Fintype.card K) := by
  have h := joint_law hp hq
  refine lipschitz_exact f hf T ht h.nonneg h.total (Prod.map k l) x rep hw hlip
    hδ hB hB hr hmesh (collision h (joint_cap hp hcap)) ?_
  rintro ⟨j,i⟩
  exact ⟨cell p k j, cell q l i, joint_cell p q k l j i, hs j, cell_collision hq hcap l i⟩


/-- Freeze only the first coordinate. The coefficient at each rectangle
can remain an arbitrary function of the rest of the tuple. -/
lemma slice_mass (p : Ω → G → ℝ) (q : Ξ → G → ℝ)
    (k : Ω → J) (z : J → Ξ → ℂ) (u : G) :
    mass (joint p q) (fun v => z (k v.1) v.2) u =
      ∑ j, conv (cell p k j) (mass q (z j)) u := by
  let F := fun ω => ∑ ξ, (joint p q (ω,ξ) u : ℂ) * z (k ω) ξ
  change (∑ v, (joint p q v u : ℂ) * z (k v.1) v.2) = _
  rw [Fintype.sum_prod_type]
  change (∑ ω, F ω) = _
  rw [← sum_fiberwise (univ : Finset Ω) k F]
  refine sum_congr rfl fun j _ => ?_
  unfold F joint
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, sum_mul]
  have hx (ω : Ω) (hω : ω ∈ univ.filter fun ω => k ω = j) :
      (∑ ξ, ∑ y, (p ω y : ℂ) * (q ξ (u / y) : ℂ) * z (k ω) ξ) =
        ∑ y, (p ω y : ℂ) * mass q (z j) (u / y) := by
    rw [(mem_filter.mp hω).2, sum_comm]
    simp only [mass, mul_sum, mul_assoc]
  rw [sum_congr rfl hx, sum_comm]
  simp only [conv, cell, sum_mul]

theorem slice_mixing {p : Ω → G → ℝ} {q : Ξ → G → ℝ} (hp : Law p) (hq : Law q)
    (k : Ω → J) (w : Ω × Ξ → ℂ) (z : J → Ξ → ℂ)
    {n : ℕ} {δ B E : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hz : ∀ j ξ, ‖z j ξ‖ ≤ 1)
    (herr : ∀ v : Ω × Ξ, ‖w v - z (k v.1) v.2‖ ≤ E)
    (hcap : ∀ u, (n : ℝ) * (∑ ξ, q ξ u) ≤ B ^ 2)
    (hs : ∀ j, ∀ χ : Mode G, χ ≠ 0 → ‖coeff (cell p k j) χ‖ ≤ δ) :
    scaled n (center (mass (joint p q) w)) ≤
      (Fintype.card J : ℝ) * (δ * B) + E * B := by
  let e := fun v : Ω × Ξ => w v - z (k v.1) v.2
  let b := fun j => conv (cell p k j) (mass q (z j))
  have he : mass (joint p q) w = (fun u => ∑ j, (1 : ℂ) * b j u) +
      mass (joint p q) e := by
    ext u : 1
    simp only [Pi.add_apply, one_mul, b, ← slice_mass p q k z u]
    simp only [mass, e, mul_sub, sum_sub_distrib]
    ring
  rw [he, center_add]
  refine (scaled_add _ _ _).trans (add_le_add ?_ ?_)
  · refine step_bound n (fun _ => 1) b hδ hB (by simp) ?_
    intro j
    refine ⟨cell p k j, mass q (z j), rfl, hs j, ?_⟩
    have H := error_bound hq.nonneg zero_le_one hB (hz j) (collision hq hcap)
    rw [one_mul] at H
    simpa only [scaled_sq] using pow_le_pow_left₀ (scaled_nonneg _ _) H 2
  · have H := joint_law hp hq
    exact (scaled_center _ _).trans
      (error_bound H.nonneg hE hB herr (collision H (joint_cap hp hcap)))


/-- A sharper special case for the free phase. It suffices that the
test be uniformly Lipschitz **in the separated label only**. Neither the
cardinality nor the metric dimension of the residual tuple enters the loss. -/
theorem slice_exact (f : R →+* K) (hf : Function.Surjective f)
    (T : Finset (AddChar R ℂ)) (ht : ∀ ψ ∈ T, ExactLevel.Exact ψ)
    {p : Ω → Rˣ → ℝ} {q : Ξ → Rˣ → ℝ} (hp : Law p) (hq : Law q)
    (k : Ω → J) (x : Ω → X) (rep : J → X) (w : Ξ → X → ℂ)
    {L : ℝ≥0} (hw : ∀ ξ t, ‖w ξ t‖ ≤ 1) (hlip : ∀ ξ, LipschitzWith L (w ξ))
    {δ B r : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (hmesh : ∀ ω, dist (x ω) (rep (k ω)) ≤ r)
    (hcap : ∀ u, (Fintype.card R : ℝ) * (∑ ξ, q ξ u) ≤ B ^ 2)
    (hs : ∀ j, ∀ χ : Mode Rˣ, χ ≠ 0 → ‖coeff (cell p k j) χ‖ ≤ δ) :
    (∑ ψ ∈ T, ‖transform (mass (joint p q) (fun v => w v.2 (x v.1))) ψ‖ ^ 2) ≤
      2 * ((Fintype.card J : ℝ) * (δ * B) + (L : ℝ) * r * B) ^ 2 +
      2 * (((Fintype.card R : ℝ) / Fintype.card Rˣ) ^ 2 / Fintype.card K) := by
  have h := joint_law hp hq
  refine exact_bound f hf T ht _ ?_ ?_
  · refine (norm_sum_le _ _).trans (le_trans (sum_le_sum fun u _ => ?_) h.total)
    simpa only [one_mul] using
      (mass_le (w := fun v => w v.2 (x v.1)) h.nonneg (fun v => hw _ _) u)
  · refine slice_mixing hp hq k _ (fun j ξ => w ξ (rep j)) hδ hB (by positivity)
      (fun j ξ => hw ξ _) ?_ hcap hs
    intro v
    simpa only [dist_eq_norm_sub] using (hlip v.2).dist_le_mul_of_le (hmesh v.1)

end Independent

end MixingTransfer
#print axioms MixingTransfer.step_bound
#print axioms MixingTransfer.error_bound
#print axioms MixingTransfer.lipschitz_mixing
#print axioms MixingTransfer.unrestricted
#print axioms MixingTransfer.lipschitz_exact
#print axioms MixingTransfer.independent_exact
#print axioms MixingTransfer.slice_mixing
#print axioms MixingTransfer.slice_exact
