import FrozenMix
import GroupedEnergy

/-!
# Free product energy for the screened laws

The exact-product bound is uniform in the prescribed coefficient, even if
it depends on the height. Each free factor saves one full power of the
ambient volume, up to an exponential loss in the sieve parameter.
-/
noncomputable section
open NumberField Finset Filter Real Module.Free
open scoped Classical
namespace FreeEnergy
open TileScales GlobalSieve FrozenLaws GluingScreen WeightFive.FourierCount

private theorem cost (d k U : ℕ) (E : ℝ) :
    ∃ Δ : ℝ, 0 ≤ Δ ∧ ∀ᶠ t : ℕ in atTop,
      (((U:ℝ) * 2^(k*((10*d+1)*t)))^k) * (2*(exp (E*t)/(height t)^d))^k ≤
        exp (Δ*t) / (height t)^(d*k) := by
  obtain ⟨_,J,_,_,hj,_,hdec⟩ :=
    MixDecay.bounds d k U (E := E) (A := 0) (R := 0) (P := 0) (b := 0)
      le_rfl le_rfl le_rfl le_rfl
  refine ⟨2*J, by positivity, ?_⟩
  filter_upwards [hdec] with t dec
  have hh : 0 < height t := exp_pos _
  have hn : (height t)^(d*k) ≤ exp (0*(t:ℝ)) * (height t)^(d*k) := by simp
  rw [le_div_iff₀ (by positivity), mul_comm _ ((height t)^(d*k)), mul_assoc (2:ℝ),
    two_mul (J * (t:ℝ)), Real.exp_add, ← sq]
  exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans (dec.1 _ hn)

set_option maxHeartbeats 2000000
variable (F : Type) [Field F] [NumberField F] {C : Type*} [Fintype C]
  (P : Family (ChooseBasisIndex ℤ (𝓞 F)) C)
  {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}

/-- Global mean square with arbitrarily repeated labels and a bounded
complex test of the entire tuple. -/
theorem uniform (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ w, mixedEmbedding.normAtPlace w (TileApprox.chart F y) ≠ 0)
    (hg : Good F P S w) (k : ℕ) :
    ∃ Δ : ℝ, 0 ≤ Δ ∧ ∀ᶠ t : ℕ in atTop, ∀ (i : Fin k → C) (c : 𝓞 F), c ≠ 0 →
      ∀ f : (Fin k → ↥(sites (S t))) → ℂ, (∀ y, ‖f y‖ ≤ 1) →
      (∫ z, ‖poly (coords F) (fun y : Fin k → ↥(sites (S t)) => c * ∏ j, (y j).val)
        (fun y => ((∏ j, extend (S t) (w t) (i j) (y j) : ℝ) : ℂ) * f y) z‖ ^ 2
        ∂WeightFive.FourierCount.prob (Axis F)) ≤
      exp (Δ*t) / (height t)^(Module.finrank ℚ F*k) := by
  obtain ⟨l,A,hl,ha,box⟩ := SupportWindow.bounds F P h
  let d := Module.finrank ℚ F
  let E : ℝ := (10*(d:ℝ)+1)*Real.log (Fintype.card C)+2
  let U := (TileWindow.centers F (A/l) 1 1).card
  obtain ⟨Δ,hΔ,hcost⟩ := cost d k U E
  refine ⟨Δ,hΔ,?_⟩
  filter_upwards [hg 0 0 le_rfl le_rfl, TileLaws.eventual F C ha (show (0:ℝ) ≤ 0 from le_rfl),
    eventually_gt_atTop 0, hcost] with t gl sz ht loss i c hc f hf
  obtain ⟨G,_⟩ := gl
  let A₀ := sites (S t)
  let a := fun r => extend (S t) (w t) (i r)
  have hpos : 0 < height t := exp_pos _
  have hcp : 0 ≤ 2 * atomCap F C t := by dsimp only [atomCap]; positivity
  have hcap (r : Fin k) (x : A₀) :
      0 ≤ a r x ∧ a r x ≤ 2 * atomCap F C t := by
    unfold a extend
    split_ifs with hx
    · exact ⟨(G.atom _ _ hx).1.le, (G.atom _ _ hx).2⟩
    · exact ⟨le_rfl,hcp⟩
  have hscale : 1 < exp ((t:ℝ)^2) := one_lt_exp_iff.mpr (by positivity)
  have hr (x) (h : x ∈ A₀) : RoughPrime.rough F (exp ((t:ℝ)^2)) x := by
    obtain ⟨r,_,hx'⟩ := mem_biUnion.mp h
    exact (G.valid r x hx').2.1
  have hbox (x) (h : x ∈ A₀) :
      ∀ σ : F →+* ℂ, l*height t ≤ ‖σ (algebraMap (𝓞 F) F x)‖ ∧
        ‖σ (algebraMap (𝓞 F) F x)‖ ≤ A*height t := by
    obtain ⟨r,_,hx'⟩ := mem_biUnion.mp h
    exact box _ (exp_pos _) r _ (G.valid r x hx').2.2
  exact (GroupedEnergy.box A₀ k c hc hscale hl ha hpos sz.2.2.1 hr hbox a hcp hcap
    (fun j => GluingScreen.prob (S t) (w t) G.total (i j)) f hf).trans loss

/-- At the scale of a product with another `s` prescribed factors, the
volume cost remaining in the mean square comes only from those factors. -/
theorem scaled (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ w, mixedEmbedding.normAtPlace w (TileApprox.chart F y) ≠ 0)
    (hg : Good F P S w) (k : ℕ) :
    ∃ Δ : ℝ, 0 ≤ Δ ∧ ∀ᶠ t : ℕ in atTop, ∀ (i : Fin k → C) (c : 𝓞 F), c ≠ 0 →
      ∀ f : (Fin k → ↥(sites (S t))) → ℂ, (∀ y, ‖f y‖ ≤ 1) → ∀ s : ℕ,
      (height t ^ (k+s)) ^ Module.finrank ℚ F *
        (∫ z, ‖poly (coords F) (fun y : Fin k → ↥(sites (S t)) => c * ∏ j, (y j).val)
          (fun y => ((∏ j, extend (S t) (w t) (i j) (y j) : ℝ) : ℂ) * f y) z‖ ^ 2
          ∂WeightFive.FourierCount.prob (Axis F)) ≤
      exp (Δ*t) * height t ^ (Module.finrank ℚ F*s) := by
  obtain ⟨Δ,hΔ,hU⟩ := uniform F P h hg k
  refine ⟨Δ,hΔ,?_⟩
  filter_upwards [hU] with t hu i c hc f hf s
  have hh : 0 < height t := exp_pos _
  refine (mul_le_mul_of_nonneg_left (hu i c hc f hf) (by positivity)).trans ?_
  rw [pow_add, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm k, Nat.mul_comm s]
  exact le_of_eq (by field_simp)

end FreeEnergy
#print axioms FreeEnergy.uniform
#print axioms FreeEnergy.scaled
