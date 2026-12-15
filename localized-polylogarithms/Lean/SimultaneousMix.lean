import FrozenMix
import FrozenRatio
import ExactMix

/-!
# Simultaneous distribution, unit mixing and exact additive energy

There is no assumed input estimate about finite probabilities, primes or
characters in the existence theorem. The continuous data are a finite
family of compactly supported Lipschitz probability densities, supported
away from all coordinate zeros in the mixed embedding.
-/
noncomputable section
open NumberField Finset Filter Real Module.Free
open scoped Classical
namespace SimultaneousMix
open TileScales GlobalSieve GluingScreen FrozenLaws MixingTransfer FrozenMix
set_option maxHeartbeats 530000
variable {F : Type} [Field F] [NumberField F] {C : Type*} [Fintype C] {k : ℕ}

/-- The same pushforward and the same weight occur in both estimates.
The energy estimate applies to every subset of the exact characters. -/
def Estimates (S : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ) (H L ε W₀ : ℝ)
    (f : Ideal (𝓞 F)) [Fintype (𝓞 F ⧸ f)] (i : C) (j : Fin k → C) : Prop :=
  ∃ (u : ↥(S i) → (𝓞 F ⧸ f)ˣ) (v : (Fin k → ↥(sites S)) → (𝓞 F ⧸ f)ˣ),
    (∀ x, (u x).val = Ideal.Quotient.mk f x.val) ∧
    (∀ y, 0 < (∏ r, extend S w (j r) (y r)) →
      (v y).val = Ideal.Quotient.mk f (∏ r, (y r).val)) ∧
    ∀ Z : ↥(S i) × (Fin k → ↥(sites S)) → ℂ, (∀ a, ‖Z a‖ ≤ 1) →
      (∀ x y : ↥(S i), ∀ a, ‖Z (x,a)-Z (y,a)‖ ≤
        L * dist (AmbientTile.scaled (RingOfIntegers.basis F) H x.val)
          (AmbientTile.scaled (RingOfIntegers.basis F) H y.val)) →
      let m := mass (joint (ModeLift.residueLaw (fun x => w i x.val) u) (tailLaw S w j f v)) Z
      (Ideal.absNorm f : ℝ) * (∑ x, ‖center m x‖^2) ≤ ε ∧
      ((∃ p : RoughPrime.Pr F, f ≤ p.asIdeal ∧ W₀ < (Ideal.absNorm p.asIdeal : ℝ)) →
        ∀ T : Finset (AddChar (𝓞 F ⧸ f) ℂ), (∀ ψ ∈ T, ExactLevel.Exact ψ) →
          (∑ ψ ∈ T, ‖ResidueEnergy.transform m ψ‖^2) ≤ ε)

variable (F) [Nonempty C] (P : Family (ChooseBasisIndex ℤ (𝓞 F)) C)

/-- One choice of laws works before every exponent, every choice of
the frozen labels, the free factors and all the residue data. -/
theorem laws (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ w, mixedEmbedding.normAtPlace w (TileApprox.chart F y) ≠ 0) :
    ∃ (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ),
      Good F P S w ∧ Screened F S w ∧
      ∀ (k : ℕ) (p b : ℝ), 0 ≤ p → 0 ≤ b → ∀ᶠ t : ℕ in atTop,
        ∀ (T : Finset C) (f : Ideal (𝓞 F)), T.card ≤ k →
          Allowed F (S t) (exp (b*t)) T f → f ≠ ⊥ ∧
          (Ideal.absNorm f : ℝ) / Nat.card (𝓞 F ⧸ f)ˣ ≤ 2 * exp (b*t) ∧
          ∀ [Fintype (𝓞 F ⧸ f)] (i : C) (j : Fin k → C), i ∉ T → (∀ r, j r ∉ T) →
            Estimates (S t) (w t) (height t) (exp (b*t)) (exp (-p*t)) (exp ((t:ℝ)^2)) f i j := by
  obtain ⟨S,w,hg,hs⟩ := FrozenLaws.laws F P h
  refine ⟨S,w,hg,hs,?_⟩
  intro k p b hp hb
  filter_upwards [FrozenMix.uniform F P h hg k (show 0 ≤ p+1 by positivity) hb,
    FrozenRatio.uniform F P h hg hb, ExactMix.bound (F := F) p b hp hb]
    with t hm hr he T f hT ha
  obtain ⟨hf,hmix⟩ := hm T f hT ha
  have hratio := hr T f ha
  refine ⟨hf,hratio,?_⟩
  intro inst i j hi hj
  obtain ⟨u,v,hu,hv,hw⟩ := hmix i j hi hj
  refine ⟨u,v,hu,hv,?_⟩
  intro Z hZ hL
  obtain ⟨h1,h2⟩ := hw Z hZ hL
  constructor
  · rw [← scaled_sq]
    refine (pow_le_pow_left₀ (scaled_nonneg _ _) h2 2).trans ?_
    rw [← Real.exp_nat_mul]
    apply exp_le_exp.mpr
    push_cast
    nlinarith only [Nat.cast_nonneg (α := ℝ) t, mul_nonneg hp (Nat.cast_nonneg t)]
  · intro hb'
    rw [Nat.card_eq_fintype_card] at hratio
    exact he f hf hb' hratio _ h1 h2

end SimultaneousMix
#print axioms SimultaneousMix.laws
