import FreeEnergy
import ArcAssembly

/-!
# The small-value region on the number-field character torus

The two global mean squares absorb the powers of H contributed by
the prescribed factors in groups h and k. The additional 1/10 in
the sublevel threshold leaves a saving H^(-d/20), uniformly on
measurable subsets. The labels may repeat inside the free tuples.
-/
noncomputable section
open NumberField Finset Filter Real Module.Free MeasureTheory
open WeightFive.FourierCount
open scoped Classical
namespace BelowThreshold
open TileScales GlobalSieve FrozenLaws ArcAssembly

def threshold (d sh sk t : ℕ) : ℝ :=
  height t ^ (-((d:ℝ) * ((sh:ℝ) + sk + 1/10) / 2))

theorem threshold_pos (d sh sk t : ℕ) : 0 < threshold d sh sk t :=
  Real.rpow_pos_of_pos (exp_pos _) _

/-- After squaring, the saving is precisely exp(-d t³). -/
theorem decay {d : ℕ} (hd : 0 < d) (sh sk : ℕ) (A B p : ℝ) :
    ∀ᶠ t : ℕ in atTop, (threshold d sh sk t)^2 *
      ((exp (A*t)*height t^(d*sh)) * (exp (B*t)*height t^(d*sk))) ≤ exp (-p*t)^2 := by
  have hs (x : ℝ) : ∀ᶠ t : ℕ in atTop, x ≤ (t:ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop x)
  filter_upwards [hs 1, hs (A+B+2*p)] with t ht h
  have h₁ : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have h₂ : A+B+2*p ≤ (d:ℝ)*t^2 := h.trans
    ((show (t:ℝ) ≤ (t:ℝ)^2 by nlinarith).trans (le_mul_of_one_le_left (sq_nonneg _) h₁))
  have h₃ := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg t)
  unfold threshold height
  rw [← exp_mul, ← exp_nat_mul, ← exp_nat_mul, ← exp_nat_mul, ← exp_nat_mul]
  simp only [← exp_add, exp_le_exp]
  push_cast
  linarith only [h₃]

theorem scaled {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g h : Ω → ℂ}
    (hg : MemLp g 2 μ) (hh : MemLp h 2 μ)
    {s : Set Ω} {u Y E A B : ℝ} (hu : 0 ≤ u) (hY : 0 ≤ Y) (he : 0 ≤ E)
    (hf : ∀ᵐ t ∂μ.restrict s, ‖f t‖ ≤ u)
    (ha : Y * (∫ t, ‖g t‖^2 ∂μ) ≤ A) (hb : Y * (∫ t, ‖h t‖^2 ∂μ) ≤ B)
    (hcost : u^2 * (A * B) ≤ E^2) :
    Y * (∫ t in s, ‖prod3 f g h t‖ ∂μ) ≤ E := by
  have h1 : 0 ≤ ∫ t, ‖g t‖^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have h2 : 0 ≤ ∫ t, ‖h t‖^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  refine (mul_le_mul_of_nonneg_left (small_integral hg hh hu hf) hY).trans ?_
  apply le_of_sq_le_sq _ he
  refine le_trans ?_ hcost
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2]
  have h3 := mul_le_mul_of_nonneg_left
    (mul_le_mul ha hb (mul_nonneg hY h2) ((mul_nonneg hY h1).trans ha)) (sq_nonneg u)
  linarith only [h3]

variable {F : Type} [Field F] [NumberField F] {C : Type*} [Fintype C] {k : ℕ}

def polynomial (S : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ)
    (i : Fin k → C) (c : 𝓞 F) (v : (Fin k → ↥(GluingScreen.sites S)) → ℂ) :
    UnitAddTorus (Axis F) → ℂ :=
  poly (coords F) (fun y : Fin k → ↥(GluingScreen.sites S) => c * ∏ j, (y j).val)
    (fun y => ((∏ j, GluingScreen.extend S w (i j) (y j) : ℝ) : ℂ) * v y)

theorem continuous (S : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ) (i : Fin k → C)
    (c : 𝓞 F) (v : (Fin k → ↥(GluingScreen.sites S)) → ℂ) :
    Continuous (polynomial S w i c v) := continuous_poly _ _ _

set_option maxHeartbeats 1200000
variable (F) (P : Family (ChooseBasisIndex ℤ (𝓞 F)) C)
    {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}

/-- Arbitrary measurable portions of the small-value set. The first
coefficient and its tuple mask need no bounds because the cutoff is
imposed directly on their Fourier polynomial. -/
theorem uniform
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
    (hg : Good F P S w) (r sg sh sk : ℕ) (hsh : sh ≤ r) (hsk : sk ≤ r) (p : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ (i : Fin (r-sg) → C) (j : Fin (r-sh) → C) (l : Fin (r-sk) → C)
      (a b c : 𝓞 F), b ≠ 0 → c ≠ 0 →
      ∀ (x : (Fin (r-sg) → ↥(GluingScreen.sites (S t))) → ℂ)
        (y : (Fin (r-sh) → ↥(GluingScreen.sites (S t))) → ℂ)
        (z : (Fin (r-sk) → ↥(GluingScreen.sites (S t))) → ℂ),
      (∀ v, ‖y v‖ ≤ 1) → (∀ v, ‖z v‖ ≤ 1) →
      let f := polynomial (S t) (w t) i a x
      let g := polynomial (S t) (w t) j b y
      let k := polynomial (S t) (w t) l c z
      let d := Module.finrank ℚ F
      ∀ E : Set (UnitAddTorus (Axis F)), MeasurableSet E →
        (∀ α ∈ E, ‖f α‖ ≤ threshold d sh sk t) →
        (height t ^ r)^d * (∫ α in E, ‖prod3 f g k α‖ ∂prob (Axis F)) ≤ exp (-p*t) ∧
        (height t ^ r)^d * ‖∫ α in E, prod3 f g k α ∂prob (Axis F)‖ ≤ exp (-p*t) := by
  obtain ⟨A,_,hA⟩ := FreeEnergy.scaled F P h hg (r-sh)
  obtain ⟨B,_,hB⟩ := FreeEnergy.scaled F P h hg (r-sk)
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  filter_upwards [hA,hB,decay hd sh sk A B p] with t h₁ h₂ h₃
  intro i j l a b c hb hc x y z hy hz f g k d E hE hf
  have hu := h₁ j b hb y hy sh
  have hv := h₂ l c hc z hz sk
  rw [Nat.sub_add_cancel hsh] at hu
  rw [Nat.sub_add_cancel hsk] at hv
  have hj : MemLp g 2 (prob (Axis F)) :=
    (continuous (S t) (w t) j b y).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hl : MemLp k 2 (prob (Axis F)) :=
    (continuous (S t) (w t) l c z).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hv' : 0 ≤ (height t ^ r)^d := by unfold height; positivity
  have hsmall : ∀ᵐ α ∂(prob (Axis F)).restrict E, ‖f α‖ ≤ threshold d sh sk t :=
    (ae_restrict_mem hE).mono hf
  have htotal := scaled hj hl (threshold_pos _ _ _ _).le hv' (exp_pos _).le hsmall hu hv h₃
  exact ⟨htotal, (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hv').trans htotal⟩

/-- The full closed sublevel set, at the exact threshold from §8.1. -/
theorem bound
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
    (hg : Good F P S w) (r sg sh sk : ℕ) (hsh : sh ≤ r) (hsk : sk ≤ r) (p : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ (i : Fin (r-sg) → C) (j : Fin (r-sh) → C) (l : Fin (r-sk) → C)
      (a b c : 𝓞 F), b ≠ 0 → c ≠ 0 →
      ∀ (x : (Fin (r-sg) → ↥(GluingScreen.sites (S t))) → ℂ)
        (y : (Fin (r-sh) → ↥(GluingScreen.sites (S t))) → ℂ)
        (z : (Fin (r-sk) → ↥(GluingScreen.sites (S t))) → ℂ),
      (∀ v, ‖y v‖ ≤ 1) → (∀ v, ‖z v‖ ≤ 1) →
      let f := polynomial (S t) (w t) i a x
      let g := polynomial (S t) (w t) j b y
      let k := polynomial (S t) (w t) l c z
      let d := Module.finrank ℚ F
      let E := {α | ‖f α‖ ≤ threshold d sh sk t}
      (height t ^ r)^d * (∫ α in E, ‖prod3 f g k α‖ ∂prob (Axis F)) ≤ exp (-p*t) ∧
      (height t ^ r)^d * ‖∫ α in E, prod3 f g k α ∂prob (Axis F)‖ ≤ exp (-p*t) := by
  filter_upwards [uniform F P h hg r sg sh sk hsh hsk p] with t ht
  intro i j l a b c hb hc x y z hy hz f g k d E
  have hE : MeasurableSet E :=
    (isClosed_le (continuous (S t) (w t) i a x).norm continuous_const).measurableSet
  exact ht i j l a b c hb hc x y z hy hz E hE (fun _ hα => hα)

end BelowThreshold
#print axioms BelowThreshold.decay
#print axioms BelowThreshold.scaled
#print axioms BelowThreshold.continuous
#print axioms BelowThreshold.uniform
#print axioms BelowThreshold.bound
