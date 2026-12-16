import WindowSupport

/-!
The midpoint case of Arithmetic Localization, Theorem 10.3. Use the
finite set of arguments fixed for all targets to get one threshold.
No bound on this threshold or on the denominators is asserted.
-/
open Filter NumberField Module PeriodCriterion ZagierIntegral BBDR.Published
open scoped Classical TensorProduct
noncomputable section
namespace ArithmeticLocalization.Local
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 430000
set_option synthInstance.maxSize 950
set_option maxRecDepth 4400

variable {F : Type} [Field F] [NumberField F] {i : ℕ} {η : ℝ}
    (K : ℕ → Type) [∀ n, AddCommGroup (K n)] [∀ n, Module ℚ (K n)]
    (ρ : ∀ j, K (j+2) →ₗ[ℚ] target F j)
    (ψ : ∀ j, NativeQuot F standard j →+ K (j+2))
    (hb : ∀ j, BBDR.Published.Borel F j (ρ j))
    (hg : ∀ j, BBDR.Published.Diagram F standard j (ρ j) (ψ j))

/-- Absolute multiplicative height, using the product-formula
normalizations of the infinite and finite places. -/
def absHeight (x : F) : ℝ :=
  ((∏ w : InfinitePlace F, (max 1 (w x)) ^ w.mult) *
    ∏ᶠ v : FinitePlace F, max 1 (v x)) ^ (1 / (finrank ℚ F : ℝ))

/-- All primes in the support of the principal fractional ideal have
absolute norm at most X. Here the finite places are those of F. -/
def sUnit (X : ℝ) (x : F) : Prop :=
  x ≠ 0 ∧ ∀ v : FinitePlace F, v x ≠ 1 → (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤ X

theorem eventually_sUnit (x : F) (hx : x ≠ 0) : ∀ᶠ X in atTop, sUnit X x := by
  have h := FinitePlace.mulSupport_finite hx
  have hp : ∀ᶠ X : ℝ in atTop, ∀ v ∈ Function.mulSupport (fun w : FinitePlace F => w x),
      (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤ X :=
    (eventually_all_finite h).mpr (fun _ _ => eventually_ge_atTop _)
  exact hp.mono fun _ hX => ⟨hx,hX⟩

def admissible (η X : ℝ) (a : Args F) : Prop :=
  region F η a.val ∧ sUnit X a.val ∧ sUnit X (1 - a.val) ∧ absHeight a.val ≤ X

theorem eventually_admissible {a : Args F} (ha : region F η a.val) :
    ∀ᶠ X in atTop, admissible η X a := by
  filter_upwards [eventually_sUnit a.val a.property.1,
    eventually_sUnit (1 - a.val) (sub_ne_zero.mpr (Ne.symm a.property.2)),
    eventually_ge_atTop (absHeight a.val)] with X hx hy hH
  exact ⟨ha,hx,hy,hH⟩

include hb hg in
/-- Uniform in the tuple. A fixed finite set inside the midpoint window
suffices at all sufficiently large cutoffs, with height exponent one. -/
theorem simultaneous_cutoff (i : ℕ) (hη : 0 < η) :
    ∃ B : Finset (Args F), ∀ᶠ X in atTop, (∀ a ∈ B, admissible η X a) ∧
      ∀ x : ∀ j : Wt i, K (j.val+2), ∃ (q : ℚ) (z : CommonZ F i η),
        0 < q ∧ z.val.val.support ⊆ B ∧ ∀ j, q • imageAt K ψ z j = x j := by
  obtain ⟨B,hs,hB⟩ := fixed_support K ρ ψ hb hg i hη
  refine ⟨B,?_⟩
  have h : ∀ᶠ X in atTop, ∀ a ∈ B, admissible η X a :=
    (eventually_all_finset B).mpr fun a ha => eventually_admissible (hs a ha)
  exact h.mono fun _ hX => ⟨hX,hB⟩

include hb hg in
theorem at_large_cutoffs (i : ℕ) (hη : 0 < η) :
    ∀ᶠ X in atTop, ∀ x : ∀ j : Wt i, K (j.val+2),
      ∃ (q : ℚ) (z : CommonZ F i η), 0 < q ∧
        (∀ a ∈ z.val.val.support, admissible η X a) ∧
        ∀ j, q • imageAt K ψ z j = x j := by
  obtain ⟨B,hB⟩ := simultaneous_cutoff K ρ ψ hb hg i hη
  filter_upwards [hB] with X hX
  intro x
  obtain ⟨q,z,hq,hs,e⟩ := hX.2 x
  exact ⟨q,z,hq,fun a ha => hX.1 a (hs ha),e⟩

end ArithmeticLocalization.Local
#print axioms ArithmeticLocalization.Local.eventually_sUnit
#print axioms ArithmeticLocalization.Local.simultaneous_cutoff
#print axioms ArithmeticLocalization.Local.at_large_cutoffs
