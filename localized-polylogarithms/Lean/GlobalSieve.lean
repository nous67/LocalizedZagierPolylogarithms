import SiftedLaws
import GlobalRectangle
import TileDecay

/-!
# One sequence of probability laws on bounded sets over a number field

Real coordinates use the specified integral basis. The density may
vanish near or on an irregular boundary. It is Lipschitz on the ambient
space, is zero outside the compact set, and gives the probability law.
The family of residue/rectangle errors is uniform after the laws have
been fixed. Every positive atom in different labels is coprime.
-/
noncomputable section
open scoped Classical NNReal
open NumberField MeasureTheory Finset Filter Real
namespace GlobalSieve
open TileStatement TileScales TilePartition AmbientTile

variable {F : Type} [Field F] [NumberField F] {J C : Type*} [Fintype J]

/-- Continuous input to Lemma 7.4. -/
structure Family (J C : Type*) [Fintype J] where
  μ : C → Measure (J → ℝ)
  prob : ∀ i, IsProbabilityMeasure (μ i)
  Z : C → Set (J → ℝ)
  ρ : C → (J → ℝ) → ℝ
  R : ℝ
  B : ℝ
  L : ℝ≥0
  hR : 0 ≤ R
  hB : 0 ≤ B
  compact : ∀ i, IsCompact (Z i)
  bound : ∀ i, ∀ x ∈ Z i, ‖x‖ ≤ R
  lip : ∀ i, LipschitzWith L (ρ i)
  off : ∀ i, ∀ x ∉ Z i, ρ i x = 0
  upper : ∀ i x, ρ i x ≤ B
  density : ∀ i s, MeasurableSet s → (μ i).real s = ∫ x in s, ρ i x

variable (b : Module.Basis J ℤ (𝓞 F)) (P : Family J C)

def coefficient : ℝ := max P.B
  (max (MeasureTheory.volume.real (Metric.closedBall (0 : J → ℝ) P.R) * (P.L:ℝ))
    (4 * Fintype.card J * (2*P.R)^(Fintype.card J - 1) * P.B))

def regionIndex (H : ℝ) (M : ℕ) (i : C) := retained b H M P.R (P.Z i)
def whole (H : ℝ) (M : ℕ) (i : C) := (regionIndex b P H M i).biUnion (tile b M)
def weightsAt (H : ℝ) (M : ℕ) (a : Sample F C) (i : C) :=
  mix b M (coeff (regionIndex b P H M i) (P.μ i) (cell b H M)) (a.2 i)

structure Discrete (H W cap X ε : ℝ) (S : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ) : Prop where
  valid : ∀ i, ∀ x ∈ S i, x ≠ 0 ∧ RoughPrime.rough F W x ∧ scaled b H x ∈ P.Z i
  separate : ∀ i j, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, IsCoprime x y
  atom : ∀ i, ∀ x ∈ S i, 0 < w i x ∧ w i x ≤ cap
  total : ∀ i, ∑ x ∈ S i, w i x = 1
  bound : ∀ i, ∀ q : Ideal (𝓞 F), q ≠ ⊥ → (Ideal.absNorm q : ℝ) ≤ X →
    ∀ v : 𝓞 F ⧸ q, IsUnit v → ∀ A : Set (J → ℝ), MeasurableSet A →
    ∀ l r : J → ℝ, BoxLoss.Rectangle A l r →
    |(∑ x ∈ S i with Ideal.Quotient.mk q x = v ∧ scaled b H x ∈ A, w i x) -
      1 / (Nat.card (𝓞 F ⧸ q)ˣ : ℝ) * (P.μ i).real A| ≤ ε

def active (H : ℝ) (M : ℕ) (a : Sample F C) (i : C) :=
  (whole b P H M i).filter (fun x => weightsAt b P H M a i x ≠ 0)

theorem restrict_sum {α : Type*} (S : Finset α) (w : α → ℝ)
    (p : α → Prop) [DecidablePred p] :
    (∑ x ∈ S.filter (fun x => w x ≠ 0) with p x, w x) = ∑ x ∈ S with p x, w x := by
  apply sum_subset
  · exact filter_subset_filter _ (filter_subset _ _)
  intro x hx h
  by_contra hn
  exact h (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hx).1,hn⟩,(mem_filter.mp hx).2⟩)

theorem const_nonneg : 0 ≤ coefficient P := le_trans P.hB (le_max_left _ _)

theorem omitted (i : C) :
    MeasureTheory.volume.real (P.Z i) * (P.L:ℝ) ≤ coefficient P := by
  have hs : P.Z i ⊆ Metric.closedBall 0 P.R := by
    intro y hy
    simpa only [Metric.mem_closedBall,dist_zero_right] using P.bound i y hy
  exact (mul_le_mul_of_nonneg_right (measureReal_mono hs
    (isCompact_closedBall _ _).measure_lt_top.ne) (NNReal.coe_nonneg _)).trans
    ((le_max_left _ _).trans (le_max_right _ _))

theorem finite {H W X ε cap error bound : ℝ} {M : ℕ} {a : Sample F C}
    (hH : 0 < H) (hm : 0 < M) (hM : (M:ℝ) ≤ H)
    (G : Good (TileWindow.centers F ((P.R+1)*TileWindow.radius b 0) H M)
      (fun z => TileProgression.points b (M • z) M) W cap X ε a)
    (he : 0 ≤ ε) (hc : 0 ≤ cap)
    (hsmall : coefficient P * ((M:ℝ)/H) ≤ 1/2)
    (herr : ε + coefficient P * ((M:ℝ)/H) + coefficient P * ((M:ℝ)/H) ≤ error)
    (hcap : 2 * coefficient P * ((M:ℝ)/H)^Fintype.card J * cap ≤ bound) :
    Discrete b P H W bound X error (active b P H M a) (weightsAt b P H M a) := by
  letI : ∀ i, IsProbabilityMeasure (P.μ i) := P.prob
  let T := regionIndex b P H M
  let S := cell b H M
  let m (i : C) := (P.μ i).real (⋃ z ∈ T i, S z)
  let h := (M:ℝ)/H
  have hpos : 0 ≤ h := by unfold h; positivity
  have ht (i : C) : T i ⊆ TileWindow.centers F ((P.R+1)*TileWindow.radius b 0) H M :=
    filter_subset _ _
  have hs (i : C) (z : 𝓞 F) (_ : z ∈ T i) := measurable_cell b H M z
  have hd (i : C) : (↑(T i) : Set (𝓞 F)).PairwiseDisjoint S :=
    fun _ _ _ _ hne => AmbientTile.disjoint b hH hm hne
  have hz (i : C) (z : 𝓞 F) (hzi : z ∈ T i) : S z ⊆ P.Z i :=
    subset_closure.trans ((mem_filter.mp hzi).2)
  have hw i := AmbientTile.weights b (P.μ i) (P.density i) hH hm hM P.hR (P.compact i)
    (P.bound i) (P.lip i) (P.off i) (P.upper i)
  have hl (i : C) : 1 - m i ≤ coefficient P * h := by
    have hlo : 1 - MeasureTheory.volume.real (P.Z i) * (P.L:ℝ) * h ≤ m i := by
      unfold m
      rw [measureReal_biUnion_finset (hd i) (hs i)]
      exact (hw i).1
    exact le_trans (by linarith only [hlo] :
      1 - m i ≤ MeasureTheory.volume.real (P.Z i) * (P.L:ℝ) * h)
      (mul_le_mul_of_nonneg_right (omitted P i) hpos)
  have hm' (i : C) : 1/2 ≤ m i := by linarith only [(hl i).trans hsmall]
  have hm0 (i : C) : 0 < m i := lt_of_lt_of_le (by norm_num) (hm' i)
  constructor
  · intro i x hx
    obtain ⟨hx',hne⟩ := mem_filter.mp hx
    have ho := G.support i (TilePartition.index b M x) x (right_ne_zero_of_mul hne)
    obtain ⟨z,hz',hxz⟩ := mem_biUnion.mp hx'
    refine ⟨ho.2.2.1, ho.2.2.2, hz i z hz' ?_⟩
    apply (scaled_mem b hH x z).mpr
    simpa only [tile,nsmul_eq_mul] using hxz
  · intro i j hij x hx y hy
    exact good_coprime b M G i j hij _ _ (mem_filter.mp hx).2 (mem_filter.mp hy).2
  · intro i x hx
    obtain ⟨hx',hne⟩ := mem_filter.mp hx
    have hu := good_atoms b M (T i) (P.μ i) S hm G i (hm0 i)
      (fun z _ => (hw i).2.2 z) x hx'
    refine ⟨lt_of_le_of_ne hu.1 (Ne.symm hne), hu.2.trans (le_trans ?_ hcap)⟩
    apply mul_le_mul_of_nonneg_right _ hc
    apply (div_le_iff₀ (hm0 i)).mpr
    calc
      _ ≤ coefficient P * h ^ Fintype.card J :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = 2 * coefficient P * h ^ Fintype.card J * (1/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hm' i)
        (mul_nonneg (mul_nonneg (by norm_num) (const_nonneg P)) (by positivity))
  · intro i
    have eq := restrict_sum (whole b P H M i) (weightsAt b P H M a i) (fun _ => True)
    simp only [Finset.filter_true] at eq
    exact eq.trans (good_mass b M (T i) (P.μ i) S hm G (ht i) i (hs i) (hd i) (hm0 i))
  · intro i q hq hn v hv A hA l r hbox
    unfold active
    rw [restrict_sum]
    have hd' := GlobalRectangle.estimate b (T i) (P.μ i) hH hm G (ht i) i q hq hn v hv
      he (hm0 i) P.hR P.hB (fun z hzi y hy => P.bound i y (hz i z hzi hy))
      (P.lip i).continuous (P.upper i) (P.density i) A hA hbox
    refine hd'.trans (le_trans (add_le_add (add_le_add le_rfl ?_) (hl i)) herr)
    rw [mul_right_comm _ ((M:ℝ)/H) P.B]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hpos

variable [Fintype C] [Nonempty C]

/-- Uniform atom bound with exponent J₀ = (10d+1) log m + 2. -/
def atomCap (F : Type) [Field F] [NumberField F] (C : Type*) [Fintype C] (t : ℕ) :=
  let d := Module.finrank ℚ F
  exp (((10*(d:ℝ)+1)*Real.log (Fintype.card C)+2)*t) / (height t)^d

/-- One sequence of finite positive laws works for every fixed
accuracy and modulus exponent. Coordinates are in the given basis. -/
theorem laws :
    ∃ (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ),
    ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → ∀ᶠ t : ℕ in atTop,
      Discrete b P (height t) (exp ((t:ℝ)^2)) (atomCap F C t)
        (exp (B*t)) (exp (-A*t)) (S t) (w t) := by
  let d := Module.finrank ℚ F
  have hK : 0 ≤ (P.R + 1) * TileWindow.radius b 0 :=
    mul_nonneg (add_nonneg P.hR zero_le_one) (TileWindow.radius_nonneg b le_rfl)
  obtain ⟨a,ha⟩ := SiftedLaws.tiles b C hK
  refine ⟨fun t => active b P (height t) (side d t) (a t),
    fun t => weightsAt b P (height t) (side d t) (a t), ?_⟩
  intro A B hA hB
  have hcard : Fintype.card J = d := by
    rw [← Module.finrank_eq_card_basis b, RingOfIntegers.rank]
  filter_upwards [ha (A+1) B (by positivity) hB, side_bounds d 0,
    TileDecay.bounds d (Fintype.card C) Fintype.card_pos hA (const_nonneg P)]
      with t hg hs hd
  have hpos : 0 < side d t := by exact_mod_cast hs.2.2.2.1
  exact finite b P (exp_pos _) hpos hs.2.2.1 hg (exp_pos _).le
    (by unfold SiftedLaws.cap; dsimp; positivity)
    hd.1 hd.2.1 (by rw [hcard]; exact hd.2.2)

end GlobalSieve
#print axioms GlobalSieve.finite
#print axioms GlobalSieve.laws
