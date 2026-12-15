import MainData
import SupportWindow

/-!
# Uniform archimedean and gcd sizes for a frozen coefficient

The constants are chosen before the frozen set. They work also for the
empty product. No condition on the prime factors of the conductor is
needed for the bound on its gcd with the coefficient.
-/
noncomputable section
open NumberField Finset Filter Module.Free
open scoped Classical
namespace FrozenSize
open TileScales GlobalSieve CenterFamily MainData

variable {F : Type} [Field F] [NumberField F] {C : Type*}

theorem coefficient {a : 𝓞 F} (ha : a ≠ 0) :
    ∃ c B : ℝ, 0 < c ∧ 1 ≤ B ∧
      ∀ σ : F →+* ℂ, c ≤ ‖σ (algebraMap (𝓞 F) F a)‖ ∧
        ‖σ (algebraMap (𝓞 F) F a)‖ ≤ B := by
  let z := mixedEmbedding F (algebraMap (𝓞 F) F a)
  have hz : ∀ y ∈ ({z} : Set _), ∀ w, mixedEmbedding.normAtPlace w y ≠ 0 := by
    intro y hy w
    rw [Set.mem_singleton_iff.mp hy, show z = _ from rfl, mixedEmbedding.normAtPlace_apply,
      ← InfinitePlace.norm_embedding_eq]
    exact norm_ne_zero_iff.mpr ((map_ne_zero w.embedding).mpr (RingOfIntegers.coe_ne_zero_iff.mpr ha))
  obtain ⟨c,B,hc,hB,hs⟩ := GeneratorBound.bounds isCompact_singleton hz
  refine ⟨c,B,hc,hB,fun σ => ?_⟩
  have hv := hs z (Set.mem_singleton _) (InfinitePlace.mk σ)
  rwa [show z = _ from rfl, mixedEmbedding.normAtPlace_apply, InfinitePlace.apply] at hv

theorem gcd_bound {a : 𝓞 F} (ha : a ≠ 0) {U H : ℝ} {n : ℕ}
    (hu : ∀ σ : F →+* ℂ, ‖σ (algebraMap (𝓞 F) F a)‖ ≤ U*H^n)
    (q : Ideal (𝓞 F)) :
    (Ideal.absNorm (q ⊔ Ideal.span {a}) : ℝ) ≤
      U ^ Module.finrank ℚ F * (H ^ Module.finrank ℚ F)^n := by
  have hne : Ideal.span ({a} : Set (𝓞 F)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp ha
  have hp := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hne)
  have hg : Ideal.span {a} ≤ q ⊔ Ideal.span {a} := le_sup_right
  refine (Nat.cast_le.mpr (Nat.le_of_dvd hp (Ideal.absNorm_dvd_absNorm_of_le hg))).trans
    ((ProductFibers.norm_le hu).trans_eq ?_)
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]

variable [Fintype C]

/-- The same bounds hold for all subsets of the alphabet of labels and
any fixed nonzero coefficient. In particular each of the three groups
can use this statement independently. -/
theorem uniform (F : Type) [Field F] [NumberField F]
    (P : Family (ChooseBasisIndex ℤ (𝓞 F)) C)
    {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ w, mixedEmbedding.normAtPlace w (TileApprox.chart F y) ≠ 0)
    (hg : FrozenLaws.Good F P S w) {a : 𝓞 F} (ha : a ≠ 0) :
    ∃ c U : ℝ, 0 < c ∧ 0 ≤ U ∧ ∀ᶠ t : ℕ in atTop,
      ∀ (T : Finset C) (u : C → 𝓞 F), (∀ j ∈ T, u j ∈ S t j) →
        let z := freeze a T u
        z ≠ 0 ∧ (∀ σ : F →+* ℂ, c * height t ^ T.card ≤ ‖σ (algebraMap (𝓞 F) F z)‖ ∧
          ‖σ (algebraMap (𝓞 F) F z)‖ ≤ U * height t ^ T.card) ∧
        (∀ q : Ideal (𝓞 F), (Ideal.absNorm (q ⊔ Ideal.span {z}) : ℝ) ≤
          U ^ Module.finrank ℚ F * (height t ^ Module.finrank ℚ F) ^ T.card) := by
  obtain ⟨l,A,hl,hA,hbox⟩ := SupportWindow.bounds F P h
  obtain ⟨c,B,hc,hB,hcoef⟩ := coefficient ha
  let lo := min l 1
  let hi := max A 1
  have hlo : 0 < lo := lt_min hl zero_lt_one
  have hhi : 1 ≤ hi := le_max_right _ _
  refine ⟨c * lo ^ Fintype.card C, B * hi ^ Fintype.card C,
    by positivity,by positivity,?_⟩
  filter_upwards [hg 0 0 le_rfl le_rfl] with t ht T u hu
  have hh : 0 < height t := Real.exp_pos _
  have hs (j) (hj : j ∈ T) := ht.1.valid j _ (hu j hj)
  have hne : freeze a T u ≠ 0 :=
    mul_ne_zero ha (prod_ne_zero_iff.mpr fun j hj => (hs j hj).1)
  have hm (j) (hj : j ∈ T) := hbox _ hh j _ (hs j hj).2.2
  have he (σ : F →+* ℂ) :
      c * lo ^ Fintype.card C * height t ^ T.card ≤
        ‖σ (algebraMap (𝓞 F) F (freeze a T u))‖ ∧
      ‖σ (algebraMap (𝓞 F) F (freeze a T u))‖ ≤ B * hi ^ Fintype.card C * height t ^ T.card := by
    rw [freeze,map_mul,map_mul,norm_mul,map_prod,map_prod,norm_prod,
      mul_assoc c,mul_assoc B]
    constructor
    · refine mul_le_mul (hcoef σ).1 ?_ (by positivity) (norm_nonneg _)
      calc
        _ ≤ lo^T.card * height t^T.card :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hlo.le (min_le_right _ _)
            (card_le_univ T)) (by positivity)
        _ = ∏ _j ∈ T, lo*height t := by rw [prod_const,mul_pow]
        _ ≤ _ := prod_le_prod (fun _ _ => by positivity) fun j hj =>
          (mul_le_mul_of_nonneg_right (min_le_left _ _) hh.le).trans (hm j hj σ).1
    · refine mul_le_mul (hcoef σ).2 ?_ (prod_nonneg fun _ _ => norm_nonneg _)
        (zero_le_one.trans hB)
      calc
        _ ≤ ∏ _j ∈ T, hi*height t := prod_le_prod (fun _ _ => norm_nonneg _) fun j hj =>
          (hm j hj σ).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hh.le)
        _ = hi^T.card * height t^T.card := by rw [prod_const,mul_pow]
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hhi (card_le_univ T)) (by positivity)
  exact ⟨hne,he,gcd_bound hne (fun σ => (he σ).2)⟩

theorem eventual (F : Type) [Field F] [NumberField F]
    (P : Family (ChooseBasisIndex ℤ (𝓞 F)) C)
    {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ w, mixedEmbedding.normAtPlace w (TileApprox.chart F y) ≠ 0)
    (hg : FrozenLaws.Good F P S w) (d : MainData.Coeff F) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ᶠ t : ℕ in atTop,
      ∀ {X : ℝ} (e : MainData.Choice d (S t) X),
        let a := CenterFamily.freeze d.a e.A e.u
        a ≠ 0 ∧ (∀ v : InfinitePlace F, c * (TileScales.height t ^ e.A.card) ≤
          ‖v.embedding (algebraMap (𝓞 F) F a)‖) ∧
        (∀ q : Ideal (𝓞 F), q ≠ ⊥ → (Ideal.absNorm (q ⊔ Ideal.span {a}) : ℝ) ≤
          K * (TileScales.height t ^ Module.finrank ℚ F)^e.A.card) := by
  have ha := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp d.ne).1).1
  obtain ⟨c,U,hc,hU,hs⟩ := uniform F P h hg ha
  refine ⟨c,U ^ Module.finrank ℚ F,hc,by positivity,?_⟩
  filter_upwards [hs] with t ht X e
  obtain ⟨hne,hσ,hq⟩ := ht e.A e.u fun j hj =>
    e.retained j (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl hj))))
  exact ⟨hne,fun v => (hσ v.embedding).1,fun q _ => hq q⟩

end FrozenSize
#print axioms FrozenSize.coefficient
#print axioms FrozenSize.gcd_bound
#print axioms FrozenSize.uniform
#print axioms FrozenSize.eventual
