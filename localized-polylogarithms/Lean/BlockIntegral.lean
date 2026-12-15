import ArcTest
import UniformIntegral

/-!
# Free blocks as product tests

The head has index none. A tuple of samples from the individual supports
embeds into the larger alphabet used by the additive character bounds.
Extending the test by zero off this image leaves both its mean and its
wave unchanged. Thus regularity is needed only on the compact supports.
-/

noncomputable section
open NumberField MeasureTheory Finset Module.Free
open scoped Classical

namespace BlockIntegral
open GlobalSieve AmbientTile GluingScreen

variable {F : Type} [Field F] {C J : Type*} {k : ℕ}

/-- List the head followed by the remaining free labels. -/
def label (i : C) (j : Fin k → C) (t : Option (Fin k)) : C := t.elim i j

section Explicit
variable [Fintype C] [Fintype J] (b : Module.Basis J ℤ (𝓞 F)) (H : ℝ)
    (S : C → Finset (𝓞 F)) (i : C) (j : Fin k → C)
    (Z : (Option (Fin k) → J → ℝ) → ℂ)

/-- Evaluate the test on the scaled coordinates. The condition on the
tail is independent of the head and hence preserves its Lipschitz bound. -/
def block : ArcTest.Block S k where
  i := i
  j := j
  Z p := if ∀ r, (p.2 r).val ∈ S (j r) then
      Z (fun t => t.elim (scaled b H p.1.val) (fun r => scaled b H (p.2 r).val))
    else 0

private def embed (x : ∀ t, ↥(S (label i j t))) :
    ↥(S i) × (Fin k → ↥(sites S)) :=
  (x none, fun r => ⟨(x (some r)).val,
    mem_biUnion.mpr ⟨j r, mem_univ _, (x (some r)).property⟩⟩)

private theorem embed_injective : Function.Injective (embed S i j) := by
  intro x y e
  funext t
  cases t with
  | none => exact congrArg Prod.fst e
  | some r => exact Subtype.ext (congrArg (fun p => (p.2 r).val) e)

private theorem in_range (p : ↥(S i) × (Fin k → ↥(sites S)))
    (hp : ∀ r, (p.2 r).val ∈ S (j r)) : p ∈ Set.range (embed S i j) := by
  refine ⟨fun t => Option.casesOn (motive := fun t => ↥(S (label i j t))) t
    p.1 (fun r => ⟨(p.2 r).val, hp r⟩), ?_⟩
  exact Prod.ext rfl (funext fun _ => Subtype.ext rfl)

variable (w : C → 𝓞 F → ℝ)

private theorem sum_eq (φ : 𝓞 F → ℂ) :
    (∑ x : ↥(S i), ∑ y : Fin k → ↥(sites S),
      (w i x.val : ℂ) * ((∏ r, extend S w (j r) (y r) : ℝ) : ℂ) *
        (block b H S i j Z).Z (x,y) * φ (x.val * ∏ r, (y r).val)) =
    ∑ x : ∀ t, ↥(S (label i j t)), ((∏ t, w (label i j t) (x t) : ℝ) : ℂ) *
       Z (fun t => scaled b H (x t)) * φ (∏ t, (x t).val) := by
  let g := fun p : ↥(S i) × (Fin k → ↥(sites S)) =>
    (w i p.1.val : ℂ) * ((∏ r, extend S w (j r) (p.2 r) : ℝ) : ℂ) *
      (block b H S i j Z).Z p * φ (p.1.val * ∏ r, (p.2 r).val)
  refine (Fintype.sum_prod_type g).symm.trans ?_
  symm
  refine Fintype.sum_of_injective _ (embed_injective S i j) _ g ?_ ?_
  · intro p hp
    have hn := mt (in_range S i j p) hp
    simp only [g, block, if_neg hn, mul_zero, zero_mul]
  · intro x
    let p := embed S i j x
    have hp (r) : (p.2 r).val ∈ S (j r) := (x (some r)).property
    have hw : (∏ r, extend S w (j r) (p.2 r)) =
        ∏ r, w (label i j (some r)) (x (some r)) := by
      exact prod_congr rfl fun r _ => if_pos (hp r)
    have he : (block b H S i j Z).Z p = Z (fun t => scaled b H (x t)) := by
      simp only [block, if_pos hp]
      exact congrArg Z (funext fun t => by cases t <;> rfl)
    change _ = (w i p.1.val : ℂ) * ((∏ r, extend S w (j r) (p.2 r) : ℝ) : ℂ) *
      (block b H S i j Z).Z p * φ (p.1.val * ∏ r, (p.2 r).val)
    rw [hw, he, Fintype.prod_option, Fintype.prod_option, Complex.ofReal_mul]
    rfl

/-- The unmodulated block mean is the independent product quadrature. -/
theorem mean_eq :
    ArcTest.mean (block b H S i j Z) w =
      ∑ x : ∀ t, ↥(S (label i j t)), ((∏ t, w (label i j t) (x t) : ℝ) : ℂ) *
        Z (fun t => scaled b H (x t)) := by
  simpa only [mul_one] using sum_eq b H S i j Z w (fun _ => 1)

/-- The wave is the same quadrature with its actual arithmetic phase. -/
theorem wave_eq (q : Ideal (𝓞 F)) (a : 𝓞 F) (χ : AddChar (𝓞 F ⧸ q) ℂ) :
    ArcTest.wave (block b H S i j Z) w q a χ =
      ∑ x : ∀ t, ↥(S (label i j t)), ((∏ t, w (label i j t) (x t) : ℝ) : ℂ) *
        Z (fun t => scaled b H (x t)) * χ (Ideal.Quotient.mk q (a * ∏ t, (x t).val)) :=
  sum_eq b H S i j Z w (fun z => χ (Ideal.Quotient.mk q (a * z)))

end Explicit

variable [Fintype J]

/-- Almost-sure support suffices for the archimedean bound. -/
theorem integral_le_one (P : Family J C) (i : C) (j : Fin k → C)
    (Z : (Option (Fin k) → J → ℝ) → ℂ)
    (hZ : ∀ y, (∀ r, y r ∈ P.Z (label i j r)) → ‖Z y‖ ≤ 1) :
    ‖∫ y, Z y ∂Measure.pi (fun r => P.μ (label i j r))‖ ≤ 1 := by
  let μ := fun r => P.μ (label i j r)
  letI hμ (r) : IsProbabilityMeasure (μ r) := P.prob _
  have hs : ∀ᵐ y ∂Measure.pi μ, ∀ r, y r ∈ P.Z (label i j r) := by
    rw [ae_all_iff]
    exact fun r => (Measure.quasiMeasurePreserving_eval μ r).ae
      (GridIntegral.ae_support P (label i j r))
  exact (norm_integral_le_of_norm_le_const (hs.mono hZ)).trans_eq (by simp)

variable [Fintype C] [NumberField F]

private theorem dec_eq (n : ℕ) :
    (fun a b : Option (Fin n) => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Option (Fin n))) := Subsingleton.elim _ _

section Finite
variable {b : Module.Basis J ℤ (𝓞 F)} {P : Family J C} {H W cap X ε : ℝ}
    {S : C → Finset (𝓞 F)} {w : C → 𝓞 F → ℝ}

/-- Only positivity, normalization and support membership enter the
finite mean bound. -/
theorem mean_le_one (G : Discrete b P H W cap X ε S w) (i : C) (j : Fin k → C)
    (Z : (Option (Fin k) → J → ℝ) → ℂ)
    (hZ : ∀ y, (∀ r, y r ∈ P.Z (label i j r)) → ‖Z y‖ ≤ 1) :
    ‖ArcTest.mean (block b H S i j Z) w‖ ≤ 1 := by
  rw [mean_eq]
  have ht (t : Option (Fin k)) : ∑ x : ↥(S (label i j t)), w (label i j t) x = 1 := by
    rw [sum_coe_sort]
    exact G.total _
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ x : ∀ t, ↥(S (label i j t)), ∏ t, w (label i j t) (x t) := by
      refine sum_le_sum fun x _ => ?_
      have hn : 0 ≤ ∏ t, w (label i j t) (x t) :=
        prod_nonneg fun t _ => (G.atom _ _ (x t).property).1.le
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
      exact mul_le_of_le_one_right hn (hZ _ fun t => (G.valid _ _ (x t).property).2.2)
    _ = 1 := by
      have h := Fintype.prod_sum (fun t (x : ↥(S (label i j t))) => w (label i j t) x)
      rw [← h]
      simp only [ht, prod_const_one]

/-- A single error bound for every block length, including a lone head. -/
theorem approximate (G : Discrete b P H W cap X ε S w) (hx : 1 ≤ X)
    (i : C) (j : Fin k → C) {η L : ℝ} (hη : 0 < η) (hL : 0 ≤ L)
    (Z : (Option (Fin k) → J → ℝ) → ℂ)
    (hZ : ∀ y, (∀ r, y r ∈ P.Z (label i j r)) → ‖Z y‖ ≤ 1)
    (hl : ∀ y, (∀ r, y r ∈ P.Z (label i j r)) → ∀ z, (∀ r, z r ∈ P.Z (label i j r)) →
      ‖Z y - Z z‖ ≤ L * dist y z) :
    ‖ArcTest.mean (block b H S i j Z) w - ∫ y, Z y ∂Measure.pi (fun r => P.μ (label i j r))‖ ≤
      ((k:ℝ)+1) * (2*L*η + ((⌊2*P.R/η⌋₊:ℝ)+1)^Fintype.card J*ε) := by
  rw [mean_eq]
  have h := ProductIntegral.approximate G hx (label i j) hη hL Z hZ hl
  rw [dec_eq k, Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h
  exact h

end Finite

section Canonical
variable {P : Family (ChooseBasisIndex ℤ (𝓞 F)) C}

/-- A Lipschitz test on the compact supports is admissible for the
additive-center bounds of the same frozen family. -/
theorem admissible {H W cap X ε : ℝ} {S : C → Finset (𝓞 F)} {w : C → 𝓞 F → ℝ}
    (G : Discrete (RingOfIntegers.basis F) P H W cap X ε S w)
    (i : C) (j : Fin k → C) {T : Finset C}
    (hT : T.card ≤ k) (hi : i ∉ T) (hj : ∀ r, j r ∉ T) {L : ℝ} (hL : 0 ≤ L)
    (Z : (Option (Fin k) → ChooseBasisIndex ℤ (𝓞 F) → ℝ) → ℂ)
    (hZ : ∀ y, (∀ r, y r ∈ P.Z (label i j r)) → ‖Z y‖ ≤ 1)
    (hl : ∀ y, (∀ r, y r ∈ P.Z (label i j r)) → ∀ z, (∀ r, z r ∈ P.Z (label i j r)) →
      ‖Z y - Z z‖ ≤ L * dist y z) :
    ArcTest.Admissible (block (RingOfIntegers.basis F) H S i j Z) H L T := by
  let z := scaled (RingOfIntegers.basis F) H
  have hs (x : ↥(S i)) (a : Fin k → ↥(sites S)) (ha : ∀ r, (a r).val ∈ S (j r))
      (t : Option (Fin k)) :
      t.elim (z x.val) (fun r => z (a r).val) ∈ P.Z (label i j t) := by
    cases t with
    | none => exact (G.valid i _ x.property).2.2
    | some r => exact (G.valid _ _ (ha r)).2.2
  refine ⟨hT,hi,hj,?_,?_⟩
  · rintro ⟨x,a⟩
    simp only [block]
    split
    · exact hZ _ (hs x a ‹_›)
    · simp
  · intro x y a
    simp only [block]
    split_ifs with ha
    · refine (hl _ (hs x a ha) _ (hs y a ha)).trans (mul_le_mul_of_nonneg_left ?_ hL)
      refine (dist_pi_le_iff dist_nonneg).mpr fun t => ?_
      cases t with
      | none => exact le_rfl
      | some r => simp [dist_nonneg]
    · rw [sub_zero, norm_zero]
      exact mul_nonneg hL dist_nonneg

open TileScales Filter Real

/-- Uniform quadrature of exact block means on the same frozen sequence. -/
theorem uniform (k : ℕ) {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}
    (hg : FrozenLaws.Good F P S w) {P₀ b : ℝ} (hp : 0 ≤ P₀) (hb : 0 ≤ b) :
    ∀ᶠ t : ℕ in atTop, ∀ (i : C) (j : Fin k → C)
      (Z : (Option (Fin k) → ChooseBasisIndex ℤ (𝓞 F) → ℝ) → ℂ),
      (∀ y, (∀ r, y r ∈ P.Z (label i j r)) → ‖Z y‖ ≤ 1) →
      (∀ y, (∀ r, y r ∈ P.Z (label i j r)) → ∀ z, (∀ r, z r ∈ P.Z (label i j r)) →
        ‖Z y - Z z‖ ≤ exp (b*t) * dist y z) →
      ‖ArcTest.mean (block (RingOfIntegers.basis F) (height t) (S t) i j Z) (w t) -
        ∫ y, Z y ∂Measure.pi (fun r => P.μ (label i j r))‖ ≤ exp (-P₀*t) := by
  filter_upwards [UniformIntegral.approximate (Option (Fin k)) hg hp hb] with t h i j Z hZ hl
  rw [mean_eq]
  specialize h (label i j) Z hZ hl
  rw [dec_eq k] at h
  exact h

end Canonical
end BlockIntegral
#print axioms BlockIntegral.mean_eq
#print axioms BlockIntegral.wave_eq
#print axioms BlockIntegral.integral_le_one
#print axioms BlockIntegral.mean_le_one
#print axioms BlockIntegral.approximate
#print axioms BlockIntegral.admissible
#print axioms BlockIntegral.uniform
