import CenterFamily
import CenterIntegral

/-!
# Integrated large-prime centers with arbitrary measurable masks

A mask can select a different displacement region at each exact character.
Absolute values are taken inside both finite sums. The displacement box
and the residual conductor cutoff may grow at different rates.
-/
noncomputable section
open NumberField Finset Filter Real Module.Free MeasureTheory
open scoped Classical
namespace ExceptionalIntegral
open ArcTest ArcCompare CenterFamily TileScales ArcLaws
set_option maxHeartbeats 1600000

variable {F : Type} [Field F] [NumberField F] {C J : Type*} [Fintype C] [Fintype J]
  {S : C → Finset (𝓞 F)} {k l m : ℕ}

/-- A measurable family is measured both before and after summing the centers. -/
def Estimate (b p : ℝ) (t : ℕ) (Q : Finset (Ideal (𝓞 F)))
    (v : (J → ℝ) → (q : Ideal (𝓞 F)) → AddChar (𝓞 F ⧸ q) ℂ → ℂ) : Prop :=
  let U := CenterIntegral.box J b t
  let A := fun β => ∑ q ∈ Q, ∑ χ ∈ exactSet q, ‖v β q χ‖
  let Z := fun β => ∑ q ∈ Q, ∑ χ ∈ exactSet q, v β q χ
  IntegrableOn A U ∧ IntegrableOn Z U ∧
    (∫ β in U, A β) ≤ exp (-p*t) ∧ (∫ β in U, ‖Z β‖) ≤ exp (-p*t) ∧
    ‖∫ β in U, Z β‖ ≤ exp (-p*t)

theorem integrate (b p : ℝ) {t : ℕ} (ht : Fintype.card J ≤ t)
    (Q : Finset (Ideal (𝓞 F)))
    (v : (J → ℝ) → (q : Ideal (𝓞 F)) → AddChar (𝓞 F ⧸ q) ℂ → ℂ)
    (hm : ∀ q ∈ Q, ∀ χ ∈ exactSet q, Measurable (fun β => v β q χ))
    (h : ∀ β ∈ CenterIntegral.box J b t,
      (∑ q ∈ Q, ∑ χ ∈ exactSet q, ‖v β q χ‖) ≤ exp (-((p+(Fintype.card J : ℝ)*b+1)*t))) :
    Estimate b p t Q v := by
  let U := CenterIntegral.box J b t
  let A := fun β => ∑ q ∈ Q, ∑ χ ∈ exactSet q, ‖v β q χ‖
  let Z := fun β => ∑ q ∈ Q, ∑ χ ∈ exactSet q, v β q χ
  let E := exp (-((p+(Fintype.card J : ℝ)*b+1)*t))
  have hmU : MeasurableSet U := measurableSet_Icc
  have hv : volume U ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  have hmA : Measurable A := Finset.measurable_fun_sum _ fun q hq =>
    Finset.measurable_fun_sum _ fun χ hχ => (hm q hq χ hχ).norm
  have hmZ : Measurable Z := Finset.measurable_fun_sum _ fun q hq =>
    Finset.measurable_fun_sum _ fun χ hχ => hm q hq χ hχ
  have hz (β) : ‖Z β‖ ≤ A β :=
    (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
  have hi : IntegrableOn (fun _ => E) U := integrableOn_const hv
  have hiA : IntegrableOn A U := by
    refine Integrable.mono' hi hmA.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hmU] with β hβ
    rw [Real.norm_of_nonneg ((norm_nonneg _).trans (hz β))]
    exact h β hβ
  have hiZ : IntegrableOn Z U :=
    Integrable.mono' hiA hmZ.aestronglyMeasurable (ae_of_all _ hz)
  have hA : (∫ β in U, A β) ≤ exp (-p*t) := by
    refine (setIntegral_mono_on hiA hi hmU h).trans ?_
    rw [setIntegral_const, smul_eq_mul]
    exact CenterIntegral.cost J p b ht
  have hZ : (∫ β in U, ‖Z β‖) ≤ exp (-p*t) :=
    (setIntegral_mono_on hiZ.norm hiA hmU (fun β _ => hz β)).trans hA
  exact ⟨hiA,hiZ,hA,hZ,(norm_integral_le_integral_norm _).trans hZ⟩

theorem masked (w : C → 𝓞 F → ℝ) (x : Block S k) (y : Block S l) (z : Block S m)
    (W : ℝ) (V : Finset (Ideal (𝓞 F))) (a b c : 𝓞 F) (target : Ideal (𝓞 F) → ℂ)
    (M : (q : Ideal (𝓞 F)) → AddChar (𝓞 F ⧸ q) ℂ → ℂ)
    (hM : ∀ q ∈ V, Large W q → ∀ χ ∈ exactSet q, ‖M q χ‖ ≤ 1) :
    (∑ q ∈ V with Large W q, ∑ χ ∈ exactSet q, ‖M q χ * value w x y z q a b c χ‖) ≤
    ∑ q ∈ V, charge w x y z W q a b c (target q) := by
  rw [sum_filter]
  refine sum_le_sum fun q hq => ?_
  by_cases hq' : Large W q
  · rw [if_pos hq', charge, if_pos hq']
    refine sum_le_sum fun χ hχ => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hM q hq hq' χ hχ)
  · rw [if_neg hq', charge, if_neg hq']
    exact norm_nonneg _

variable (F) (P : GlobalSieve.Family (ChooseBasisIndex ℤ (𝓞 F)) C)
    {S' : ℕ → C → Finset (𝓞 F)} {w' : ℕ → C → 𝓞 F → ℝ}

theorem uniform
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
    (hg : System F P S' w') {a b c : 𝓞 F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (k l m : ℕ) (J : Type*) [Fintype J] {p d B : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ d)
    (hB : 0 ≤ B) :
    ∀ᶠ t : ℕ in atTop, ∀ (A E D : Finset C) (u : C → 𝓞 F)
      (V : Finset (Ideal (𝓞 F))), Disjoint A E → Disjoint A D → Disjoint E D →
      (∀ j ∈ A ∪ E ∪ D, u j ∈ S' t j) →
      Candidates (exp (d*t)) V (freeze a A u) (freeze b E u) (freeze c D u) →
      ∀ (x : (J → ℝ) → Block (S' t) k) (y : (J → ℝ) → Block (S' t) l)
        (z : (J → ℝ) → Block (S' t) m)
        (M : (J → ℝ) → (q : Ideal (𝓞 F)) → AddChar (𝓞 F ⧸ q) ℂ → ℂ),
      let U := CenterIntegral.box J B t
      let W := exp ((t:ℝ)^2)
      let waveAt := fun β q => value (w' t) (x β) (y β) (z β) q
        (freeze a A u) (freeze b E u) (freeze c D u)
      (∀ β ∈ U, Admissible (x β) (height t) (exp ((d+1)*t)) (E ∪ D)) →
      (∀ β ∈ U, Admissible (y β) (height t) (exp ((d+1)*t)) (A ∪ D)) →
      (∀ β ∈ U, Admissible (z β) (height t) (exp ((d+1)*t)) (A ∪ E)) →
      (∀ β ∈ U, ∀ q ∈ V, Large W q → ∀ χ ∈ exactSet q, ‖M β q χ‖ ≤ 1) →
      (∀ q ∈ V, Large W q → ∀ χ ∈ exactSet q,
        Measurable (fun β => M β q χ) ∧ Measurable (fun β => waveAt β q χ)) →
      Estimate B p t (V.filter (Large W)) (fun β q χ => M β q χ * waveAt β q χ) := by
  have hp' : 0 ≤ p+(Fintype.card J : ℝ)*B+1 := by positivity
  filter_upwards [CenterFamily.uniform F P h hg ha hb hc hab hac hbc k l m hp' hd,
    eventually_ge_atTop (Fintype.card J)]
    with t hs ht A E D u V hAE hAD hED hu hV x y z M U W waveAt hx hy hz hM hm
  refine integrate B p ht _ _ ?_ ?_
  · intro q hq χ hχ
    obtain ⟨hv,hl⟩ := mem_filter.mp hq
    obtain ⟨h₁,h₂⟩ := hm q hv hl χ hχ
    exact h₁.mul h₂
  · intro β hβ
    have he := hs A E D u V hAE hAD hED hu hV (x β) (y β) (z β) (hx β hβ) (hy β hβ) (hz β hβ)
    rw [neg_mul] at he
    exact (masked (w' t) (x β) (y β) (z β) W V (freeze a A u) (freeze b E u)
      (freeze c D u) (fun q => ArcReplace.principal W q a b c) (M β) (hM β hβ)).trans he

end ExceptionalIntegral
#print axioms ExceptionalIntegral.integrate
#print axioms ExceptionalIntegral.masked
#print axioms ExceptionalIntegral.uniform
