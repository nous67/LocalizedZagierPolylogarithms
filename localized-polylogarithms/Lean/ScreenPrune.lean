import Amplification
import UniformPruning

/-!
# Deleting the large prime factors of exceptional conductors

At one scale, Q indexes the conductors in range. The family H q consists
of their primitive characters and can be empty. The finite type T indexes
all pairs (label, grid rectangle), and a t is a pre-deletion subprobability.
P indexes the large primes, including those occurring at other labels.
The output cut is a function of this original data alone.
-/

noncomputable section
namespace ScreenPrune
open Finset WeightFive.UniformPruning
open scoped Classical ComplexConjugate

variable {Y Q P T L : Type*} [Fintype Y] [Fintype Q] [Fintype T]
  {H : Q → Type*}

/-- The weighted expectation, with no complex conjugation. -/
def test (p : Y → ℝ) (g : Y → ℂ) : ℂ := ∑ y, (p y : ℂ) * g y

def flags (a : Y → ℝ) (ψ : ∀ q, H q → Y → ℂ) (δ : ℝ) : Finset Q :=
  univ.filter fun q => ∃ h : H q, δ ≤ ‖test a (ψ q h)‖

/-- Count conductors rather than characters. Pick one witness per
conductor, then invoke amplification on the witness family. -/
theorem flags_bound {X : Type*} [Fintype X] [Nonempty X] [DecidableEq X] {k : ℕ}
    (p : (Fin k → Y) → X) (a : Y → ℝ)
    (χ : ∀ q, H q → X → ℂ) (ψ : ∀ q, H q → Y → ℂ)
    {M ε δ : ℝ} (ha : ∀ y, 0 ≤ a y) (hM : ∀ x, Amplification.mass p a x ≤ M)
    (ht : ∑ x, Amplification.mass p a x ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hχ : ∀ q h x, ‖χ q h x‖ ≤ 1)
    (hm : ∀ q h y, χ q h (p y) = ∏ j, ψ q h (y j))
    (hoff : ∀ q r, q ≠ r → ∀ h h',
       ‖∑ x, χ r h' x * conj (χ q h x)‖ / (Fintype.card X : ℝ) ≤ ε)
    (hsmall : ε * ((Fintype.card X : ℝ) * M) ≤ δ ^ (2 * k) / 2) :
    ((flags a ψ δ).card : ℝ) ≤ 2 * ((Fintype.card X : ℝ) * M) / δ ^ (2 * k) := by
  let F := flags a ψ δ
  have ex : ∀ q : F, ∃ h : H q.val, δ ≤ ‖test a (ψ q.val h)‖ :=
    fun q => (mem_filter.mp q.property).2
  choose w hw using ex
  have he := Amplification.card_bound F.attach p a
    (fun q : F => χ q.val (w q)) (fun q : F => ψ q.val (w q))
    ha hM ht hε hδ (fun q _ => hχ _ _) (fun q _ => hm _ _)
    (fun q _ r _ hqr => hoff _ _ (fun eq => hqr (Subtype.ext eq)) _ _)
    (fun q _ => hw q) hsmall
  rwa [card_attach] at he

/-- All primes selected by any original label and grid test. -/
def blacklist (a : T → Y → ℝ) (ψ : ∀ q, H q → Y → ℂ)
    (D : Q → Finset P) (δ : ℝ) : Finset P :=
  univ.biUnion fun t => (flags (a t) ψ δ).biUnion D

private theorem union_bound {I : Type*} (s : Finset I) (v : I → Finset P) {b : ℝ}
    (hb : ∀ i, ((v i).card : ℝ) ≤ b) : ((s.biUnion v).card : ℝ) ≤ s.card * b := by
  have h : (s.biUnion v).card ≤ ∑ i ∈ s, (v i).card := card_biUnion_le
  calc
    _ ≤ ∑ i ∈ s, ((v i).card : ℝ) := by exact_mod_cast h
    _ ≤ ∑ _i ∈ s, b := sum_le_sum fun i _ => hb i
    _ = _ := by simp [nsmul_eq_mul]

theorem blacklist_size (a : T → Y → ℝ) (ψ : ∀ q, H q → Y → ℂ)
    (D : Q → Finset P) {δ B : ℝ} {K : ℕ}
    (hB : ∀ t, ((flags (a t) ψ δ).card : ℝ) ≤ B)
    (hK : ∀ q, (D q).card ≤ K) :
    ((blacklist a ψ D δ).card : ℝ) ≤ (Fintype.card T : ℝ) * (B * K) := by
  have h' (t : T) : (((flags (a t) ψ δ).biUnion D).card : ℝ) ≤ B * K := by
    have hk' : ∀ q, ((D q).card : ℝ) ≤ (K : ℝ) := fun q => Nat.cast_le.mpr (hK q)
    have he := union_bound (flags (a t) ψ δ) D (b := (K : ℝ)) hk'
    apply le_trans he
    exact mul_le_mul_of_nonneg_right (hB t) (Nat.cast_nonneg K)
  have hs := union_bound (univ : Finset T) (fun t => (flags (a t) ψ δ).biUnion D) h'
  rw [card_univ] at hs
  exact hs

def survivorsOf (F : Y → Finset P) (E : Finset P) : Finset Y :=
  univ.filter fun y => ∀ r ∈ E, r ∉ F y

/-- The same cut is applied to all laws, including the one on which
a character correlation is later evaluated. -/
def prune (p : L → Y → ℝ) (F : Y → Finset P) (E : Finset P) (i : L) : Y → ℝ :=
  conditioned (p i) (survivorsOf F E)

theorem survives (p : L → Y → ℝ) (F : Y → Finset P) (E : Finset P)
    {i : L} {y : Y} (hy : prune p F E i y ≠ 0) :
    p i y ≠ 0 ∧ ∀ r ∈ E, r ∉ F y := by
  have hm : y ∈ survivorsOf F E := by
    by_contra he
    exact hy (by simp [prune, conditioned, he])
  exact ⟨fun hz => hy (by simp [prune, conditioned, hz]), (mem_filter.mp hm).2⟩

theorem loss (p : Y → ℝ) (F : Y → Finset P) (E : Finset P)
    (hp : ∀ y, 0 ≤ p y) (hn : ∑ y, p y = 1) {b : ℝ}
    (hb : ∀ r ∈ E, ∑ y with r ∈ F y, p y ≤ b) :
    1 - ∑ y ∈ survivorsOf F E, p y ≤ (E.card : ℝ) * b := by
  have eq := sum_add_sum_compl (survivorsOf F E) p
  rw [hn] at eq
  rw [← eq, add_sub_cancel_left]
  apply cover_sum _ _ hp E (fun r => univ.filter fun y => r ∈ F y) _ hb
  intro y hy
  have h : ¬∀ r ∈ E, r ∉ F y := fun hh =>
    (mem_compl.mp hy) (mem_filter.mpr ⟨mem_univ _,hh⟩)
  push_neg at h
  obtain ⟨r,hr,hy'⟩ := h
  exact ⟨r,hr,mem_filter.mpr ⟨mem_univ _,hy'⟩⟩

theorem unflagged (p : L → Y → ℝ) (F : Y → Finset P)
    (a : T → Y → ℝ) (ψ : ∀ q, H q → Y → ℂ) (D : Q → Finset P)
    {δ : ℝ} {i : L} {y : Y}
    (hy : prune p F (blacklist a ψ D δ) i y ≠ 0) {q : Q}
    (hq : ∃ r ∈ D q, r ∈ F y) (t : T) (h : H q) :
    ‖test (a t) (ψ q h)‖ < δ := by
  obtain ⟨r,hr,hr'⟩ := hq
  by_contra! he
  have hf : q ∈ flags (a t) ψ δ := mem_filter.mpr ⟨mem_univ _,h,he⟩
  have hb : r ∈ blacklist a ψ D δ :=
    mem_biUnion.mpr ⟨t,mem_univ _,mem_biUnion.mpr ⟨q,hf,hr⟩⟩
  exact (survives p F _ hy).2 r hb hr'


theorem preserve (p : L → Y → ℝ) (F : Y → Finset P) (E : Finset P) (i : L)
    (hp : ∀ y, 0 ≤ p i y) (hn : ∑ y, p i y = 1) {ρ : ℝ}
    (hs : 1 - ∑ y ∈ survivorsOf F E, p i y ≤ ρ) (hρ : ρ ≤ 1/2) :
    (∑ y, prune p F E i y = 1) ∧
    (∀ y, 0 ≤ prune p F E i y ∧ prune p F E i y ≤ 2 * p i y) ∧
    (∀ g : Y → ℂ, (∀ y, ‖g y‖ ≤ 1) →
      ‖test (prune p F E i) g - test (p i) g‖ ≤ 2 * ρ) := by
  have ha : 1/2 ≤ ∑ y ∈ survivorsOf F E, p i y := by linarith
  have hpos : 0 < ∑ y ∈ survivorsOf F E, p i y := by linarith
  obtain ⟨hpt,ht⟩ := condition_change (p i) (survivorsOf F E) hp hn ha
  constructor
  · unfold prune conditioned
    rw [Finset.sum_ite_mem, univ_inter, ← sum_div, div_self hpos.ne']
  constructor
  · intro y
    have h1 : |prune p F E i y - p i y| ≤ p i y := hpt y
    rw [abs_le] at h1
    constructor <;> linarith
  intro g hg
  unfold test
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ y, |conditioned (p i) (survivorsOf F E) y - p i y| := by
      refine sum_le_sum fun y _ => ?_
      rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hg y)
    _ ≤ _ := by rw [ht]; linarith


/-- Uniform in the retained point, its label, the tested label,
the character, and all tests approximated by a grid test. -/
theorem screen (p : L → Y → ℝ) (F : Y → Finset P)
    (a : T → Y → ℝ) (ψ : ∀ q, H q → Y → ℂ) (D : Q → Finset P)
    {δ B b ρ : ℝ} {K : ℕ}
    (hp : ∀ i y, 0 ≤ p i y) (hn : ∀ i, ∑ y, p i y = 1)
    (hB : ∀ t, ((flags (a t) ψ δ).card : ℝ) ≤ B)
    (hK : ∀ q, (D q).card ≤ K) (hb : 0 ≤ b)
    (hpack : ∀ i r, ∑ y with r ∈ F y, p i y ≤ b)
    (hcost : (Fintype.card T : ℝ) * (B * K) * b ≤ ρ) (hρ : ρ ≤ 1/2) :
    let E := blacklist a ψ D δ
    (∀ i, 1 - ∑ y ∈ survivorsOf F E, p i y ≤ ρ ∧
       (∑ y, prune p F E i y = 1) ∧
       (∀ y, 0 ≤ prune p F E i y ∧ prune p F E i y ≤ 2 * p i y) ∧
       (∀ g : Y → ℂ, (∀ y, ‖g y‖ ≤ 1) →
         ‖test (prune p F E i) g - test (p i) g‖ ≤ 2 * ρ)) ∧
    (∀ i y, prune p F E i y ≠ 0 → ∀ q, (∃ r ∈ D q, r ∈ F y) →
      ∀ (h : H q) (j : L) (g : Y → ℂ) (η : ℝ), (∀ y, ‖g y‖ ≤ 1) →
        (∃ t, ‖test (p j) g - test (a t) (ψ q h)‖ ≤ η) →
        ‖test (prune p F E j) g‖ ≤ 2 * ρ + η + δ) := by
  let E := blacklist a ψ D δ
  have hs (i : L) : 1 - ∑ y ∈ survivorsOf F E, p i y ≤ ρ :=
    (loss (p i) F E (hp i) (hn i) (fun r _ => hpack i r)).trans
      ((mul_le_mul_of_nonneg_right (blacklist_size a ψ D hB hK) hb).trans hcost)
  have he (i : L) := preserve p F E i (hp i) (hn i) (hs i) hρ
  refine ⟨fun i => ⟨hs i, he i⟩, ?_⟩
  rintro i y hy q hq h j g η hg ⟨t,ht⟩
  have hu := unflagged p F a ψ D hy hq t h
  have hv := norm_add_le_of_le (norm_add_le_of_le ((he j).2.2 g hg) ht) hu.le
  rw [sub_add_sub_cancel, sub_add_cancel] at hv
  exact hv

/-- The grid approximation hypothesis only needs a mass bound on
a set containing the symmetric difference of the two rectangles. -/
theorem grid_error (p : Y → ℝ) (A B S : Finset Y) (χ : Y → ℂ)
    (hp : ∀ y, 0 ≤ p y) (hχ : ∀ y, ‖χ y‖ ≤ 1)
    (hS : ∀ y, y ∉ S → (y ∈ A ↔ y ∈ B)) :
    ‖test p (fun y => if y ∈ A then χ y else 0) -
      test (fun y => if y ∈ B then p y else 0) χ‖ ≤ ∑ y ∈ S, p y := by
  unfold test
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  nth_rw 1 [← univ_inter S]
  rw [← sum_ite_mem]
  refine sum_le_sum fun y _ => ?_
  by_cases h : y ∈ S
  · have hh : |p y| * ‖χ y‖ ≤ p y := by
      rw [abs_of_nonneg (hp y)]
      exact mul_le_of_le_one_right (hp y) (hχ y)
    by_cases ha : y ∈ A <;> by_cases hb : y ∈ B <;>
      simp [ha,hb,h,hh,hp y]
  · by_cases hb : y ∈ B <;> simp [h,hS y h,hb]


/-- Grid-to-all-rectangles version. The index T, the grid and the cut
are fixed before any of the final sets A or errors η are quantified. -/
theorem rectangles (p : L → Y → ℝ) (F : Y → Finset P)
    (a : T → Y → ℝ) (ψ : ∀ q, H q → Y → ℂ) (D : Q → Finset P)
    {δ B b ρ : ℝ} {K : ℕ}
    (hp : ∀ i y, 0 ≤ p i y) (hn : ∀ i, ∑ y, p i y = 1)
    (hB : ∀ t, ((flags (a t) ψ δ).card : ℝ) ≤ B)
    (hK : ∀ q, (D q).card ≤ K) (hb : 0 ≤ b)
    (hpack : ∀ i r, ∑ y with r ∈ F y, p i y ≤ b)
    (hcost : (Fintype.card T : ℝ) * (B * K) * b ≤ ρ) (hρ : ρ ≤ 1/2)
    (hχ : ∀ q h y, ‖ψ q h y‖ ≤ 1)
    {i : L} {y : Y} (hy : prune p F (blacklist a ψ D δ) i y ≠ 0)
    {q : Q} (hq : ∃ r ∈ D q, r ∈ F y) (h : H q) (j : L) (A : Finset Y) {η : ℝ}
    (hgrid : ∃ (t : T) (G S : Finset Y),
      a t = (fun z => if z ∈ G then p j z else 0) ∧
      (∀ z, z ∉ S → (z ∈ A ↔ z ∈ G)) ∧ ∑ z ∈ S, p j z ≤ η) :
    ‖∑ z ∈ A, (prune p F (blacklist a ψ D δ) j z : ℂ) * ψ q h z‖ ≤ 2 * ρ + η + δ := by
  let g (z : Y) : ℂ := if z ∈ A then ψ q h z else 0
  have hg (z : Y) : ‖g z‖ ≤ 1 := by
    by_cases he : z ∈ A <;> simp [g,he,hχ q h z]
  obtain ⟨t,G,S,ht,hs,hμ⟩ := hgrid
  have ht' : ‖test (p j) g - test (a t) (ψ q h)‖ ≤ η := by
    rw [ht]
    exact (grid_error (p j) A G S (ψ q h) (hp j) (hχ q h) hs).trans hμ
  have hr := (screen p F a ψ D hp hn hB hK hb hpack hcost hρ).2
    i y hy q hq h j g η hg ⟨t,ht'⟩
  simpa only [test,g,mul_ite,mul_zero,sum_ite_mem,univ_inter] using hr


theorem quotient_unit {R : Type*} [CommRing R] (x : R) (I : Ideal R)
    (h : IsCoprime (Ideal.span {x}) I) : IsUnit (Ideal.Quotient.mk I x) := by
  have hh : (1 : R) ∈ Ideal.span {x} ⊔ I := by
    rw [Ideal.isCoprime_iff_sup_eq.mp h]
    exact Submodule.mem_top
  obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp hh
  obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp ha
  have h1 := congrArg (Ideal.Quotient.mk I) he
  rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hb, add_zero, map_mul, map_one] at h1
  exact isUnit_of_mul_eq_one _ _ h1


/-- Different colors remain units modulo every ideal dividing an
element of the other color. This applies to prime powers, too. -/
theorem retained_unit {R : Type*} [CommRing R] (x : Y → R)
    (p : L → Y → ℝ) (F : Y → Finset P) (E : Finset P)
    (hcp : ∀ i j, i ≠ j → ∀ y z, p i y ≠ 0 → p j z ≠ 0 → IsCoprime (x y) (x z))
    {i j : L} (hij : i ≠ j) {y z : Y}
    (hy : prune p F E i y ≠ 0) (hz : prune p F E j z ≠ 0)
    (I : Ideal R) (hI : Ideal.span {x z} ≤ I) :
    IsUnit (Ideal.Quotient.mk I (x y)) := by
  have h := hcp i j hij y z (survives p F E hy).1 (survives p F E hz).1
  apply quotient_unit
  rw [Ideal.isCoprime_iff_sup_eq]
  apply top_unique
  have h' := Ideal.isCoprime_iff_sup_eq.mp ((Ideal.isCoprime_span_singleton_iff _ _).mpr h)
  exact h' ▸ sup_le_sup_left hI (Ideal.span {x y})

end ScreenPrune
#print axioms ScreenPrune.flags_bound
#print axioms ScreenPrune.blacklist_size
#print axioms ScreenPrune.loss
#print axioms ScreenPrune.survives
#print axioms ScreenPrune.unflagged
#print axioms ScreenPrune.preserve
#print axioms ScreenPrune.screen
#print axioms ScreenPrune.retained_unit
#print axioms ScreenPrune.grid_error
#print axioms ScreenPrune.rectangles
