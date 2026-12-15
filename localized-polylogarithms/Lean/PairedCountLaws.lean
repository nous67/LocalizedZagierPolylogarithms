import PairedCountMarginal

/-!
# The normalized signed marginal estimate on every small subset

For any admissible coefficient triple, the same sequence of laws gives
the estimate for every subset of at most 2N paired labels. A prescription
requires support only at the prescribed indices. The denominator is
positive even if the equation has no solutions in that fibre.
-/
noncomputable section
open NumberField Finset Real Filter WeightFive.FourierCount
open scoped Classical
namespace PairedCount
open GlobalSieve TileScales PairCondition
open MainData (Coeff)
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 200000

variable {F : Type} [Field F] [NumberField F] {C : Type*} {ι : Type}
    (P : Family (Axis F) C) (p : Frame ι C) [DecidableEq ι] [Fintype ι]
    {S : C → Finset (𝓞 F)} {w : C → 𝓞 F → ℝ}
    {A B D T : Finset ι} {N R n : ℕ} {r q H : ℝ} (d : Coeff F)

omit [NumberField F] [DecidableEq ι] in
theorem extend_tuple (ht : ∀ i, ∑ z ∈ S i, w i z = 1)
    {v : ι → 𝓞 F} (hv : ∀ i ∈ T, v i ∈ p.values S i) :
    ∃ z ∈ p.support S, ∀ i ∈ T, z i = v i := by
  have he (i : ι) : ∃ x ∈ p.values S i, i ∈ T → x = v i := by
    by_cases hi : i ∈ T
    · exact ⟨v i,hv i hi,fun _ => rfl⟩
    have h := p.marginal_total S w ht i
    obtain ⟨x,hx⟩ := nonempty_of_ne_empty (show p.values S i ≠ ∅ from by
      intro hc; rw [hc,sum_empty] at h; exact zero_ne_one h)
    exact ⟨x,hx,fun h' => (hi h').elim⟩
  choose z hz h using he
  exact ⟨z,(p.mem_support S _).mpr fun i => (p.mem_values S i _).mp (hz i),h⟩

omit [NumberField F] in
theorem fibre_congr {v z : ι → 𝓞 F} (he : ∀ i ∈ T, z i = v i) :
    fibre p S T z = fibre p S T v := by
  ext x
  simp only [fibre,mem_filter]
  exact and_congr_right fun _ => ⟨fun h i hi => (h i hi).trans (he i hi),
    fun h i hi => (h i hi).trans (he i hi).symm⟩

omit [NumberField F] [DecidableEq ι] [Fintype ι] in
theorem mass_congr {v z : ι → 𝓞 F} (he : ∀ i ∈ T, z i = v i) :
    mass p S w T z = mass p S w T v :=
  prod_congr rfl fun i hi => congrArg (p.marginal S w i) (he i hi)

theorem kernel_congr {v z : ι → 𝓞 F} (he : ∀ i ∈ T, z i = v i)
    (ψ : (ι → FreePairs.Vec F) → ℝ) :
    kernel p S w H R d A B D T z ψ = kernel p S w H R d A B D T v ψ := by
  rw [kernel,kernel,fibre_congr p he,mass_congr p he]

theorem ordered_congr (g : Groups A B D R) (small : T.card < R)
    {v z : ι → 𝓞 F} (he : ∀ i ∈ T, z i = v i) (ψ : (ι → FreePairs.Vec F) → ℝ) :
    ordered P p H d g small z ψ = ordered P p H d g small v ψ := by
  have hp (U : Finset ι) : ∏ i ∈ U ∩ T, z i = ∏ i ∈ U ∩ T, v i :=
    prod_congr rfl fun i hi => he i (mem_inter.mp hi).2
  have ht : insertTest H (A \ T) (B \ T) (D \ T) z ψ =
      insertTest H (A \ T) (B \ T) (D \ T) v ψ := by
    funext x
    apply congrArg ψ
    funext i
    unfold glue
    split_ifs with ha hb hd
    · rfl
    · rfl
    · rfl
    · unfold JointPaired.scale; rw [he i ((g.partition T).absent ha hb hd)]
  unfold ordered
  rw [ht]
  unfold main PairJoint.main
  rw [hp A,hp B,hp D]

theorem reference_congr (g : Groups A B D R) (small : T.card < R)
    {v z : ι → 𝓞 F} (he : ∀ i ∈ T, z i = v i) (ψ : (ι → FreePairs.Vec F) → ℝ) :
    reference P p H d g small z ψ = reference P p H d g small v ψ := by
  unfold reference
  split_ifs <;> exact ordered_congr P p _ _ small he ψ

omit [NumberField F] in
theorem fibre_mass (g : Groups A B D R) (ht : ∀ i, ∑ z ∈ S i, w i z = 1)
    {v : ι → 𝓞 F} (hv : ∀ i ∈ T, v i ∈ p.values S i) :
    (∑ z ∈ fibre p S T v, mass p S w univ z) = mass p S w T v := by
  obtain ⟨z,hz,he⟩ := extend_tuple p ht hv
  have h (U : Finset ι) :
      ∑ x ∈ (cut p U).support S, mass (cut p U) S w univ x = 1 :=
    (cut p U).law_total S w ht
  rw [← fibre_congr p he,← mass_congr p he,fibre_sum p S (g.partition T) hz]
  simp only [mass_glue p S w (g.partition T),← mul_sum,h,mul_one]

omit [DecidableEq ι] in
theorem solution_nonneg (hw : ∀ i, ∀ a ∈ S i, 0 < w i a)
    {z : ι → 𝓞 F} (hz : z ∈ p.support S) :
    0 ≤ solution p S w H R d A B D z := by
  unfold solution
  split
  · exact mul_nonneg (by positivity) (mass_pos p S w hw univ hz).le
  · exact le_rfl

/-- A normalized signed marginal estimate simultaneously on all
supports, including every choice of the underlying label partition. -/
def Marginals (S : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ)
    (d : Coeff F) (N R n : ℕ) (r q : ℝ) (hR : 10*N/3+1 ≤ R) : Prop :=
  ∀ {ι : Type} [DecidableEq ι] [Fintype ι] (p : Frame ι C)
    {A B D : Finset ι} (g : Groups A B D R) (T : Finset ι) (hT : T.card ≤ 2*N)
    (v : ι → 𝓞 F), (∀ i ∈ T, v i ∈ p.values S i) →
    0 < mass p S w T v ∧
    (∑ z ∈ fibre p S T v, mass p S w univ z) = mass p S w T v ∧
    ∀ ψ : (ι → FreePairs.Vec F) → ℝ, FullTest P p ψ (exp (q*n)) →
    |kernel p S w (height n) R d A B D T v ψ -
      reference P p (height n) d g (T := T) (by omega) v ψ| ≤ exp (-r*n)

theorem marginals_at (hw : ∀ i, ∀ a ∈ S i, 0 < w i a) (ht : ∀ i, ∑ z ∈ S i, w i z = 1)
    (hs : ∀ j, ∀ x ∈ S j, AmbientTile.scaled (RingOfIntegers.basis F) (height n) x ∈ P.Z j)
    (h₁ : Estimate P S w d N R n r q) (h₂ : Estimate P S w (rotate d) N R n r q)
    (h₃ : Estimate P S w (rotate (rotate d)) N R n r q)
    (hR : 10*N/3+1 ≤ R) : Marginals P S w d N R n r q hR := by
  intro ι _ _ p A B D g T hT v hv
  obtain ⟨z,hz,he⟩ := extend_tuple p ht hv
  refine ⟨(mass_pos p S w hw T hz).trans_eq (mass_congr p he),fibre_mass p g ht hv,?_⟩
  intro ψ hψ
  have hsmall : T.card < R := by omega
  rw [← kernel_congr p d he ψ,← reference_congr P p d g hsmall he ψ]
  exact marginal P p hw d h₁ h₂ h₃ g hsmall hT hz
    (scaled_mem P p hs ((p.mem_support S z).mp hz)) ψ hψ

variable [Fintype C] {S₀ : ℕ → C → Finset (𝓞 F)} {w₀ : ℕ → C → 𝓞 F → ℝ}

theorem marginals (hg : ArcLaws.System F P S₀ w₀) (hu : Uniform P S₀ w₀)
    (hR : 10*N/3+1 ≤ R) (hr : 0 ≤ r) (hq : 0 ≤ q) :
    ∀ᶠ n : ℕ in atTop, Marginals P (S₀ n) (w₀ n) d N R n r q hR := by
  filter_upwards [hg.sieve 0 0 le_rfl le_rfl,hu d N R hR r q hr hq,
    hu (rotate d) N R hR r q hr hq,hu (rotate (rotate d)) N R hR r q hr hq] with n hs h₁ h₂ h₃
  exact marginals_at P d (fun i a ha => (hs.1.atom i a ha).1) hs.1.total
    (fun i a ha => (hs.1.valid i a ha).2.2) h₁ h₂ h₃ hR

/-- Choose the laws before fixing the equation, weight and precision.
The comparison term still has its elementary integral representation. -/
theorem marginal_laws [Nonempty C]
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0) :
    ∃ (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ),
      ArcLaws.System F P S w ∧
      ∀ (d : Coeff F) (N R : ℕ) (hR : 10*N/3+1 ≤ R) (r q : ℝ), 0 ≤ r → 0 ≤ q →
        ∀ᶠ n : ℕ in atTop, Marginals P (S n) (w n) d N R n r q hR := by
  obtain ⟨S,w,hg,_,hu⟩ := laws P h
  exact ⟨S,w,hg,fun d _ _ hR _ _ hr hq => marginals P d hg hu hR hr hq⟩

theorem five_marginals (hg : ArcLaws.System F P S₀ w₀) (hu : Uniform P S₀ w₀)
    (hr : 0 ≤ r) (hq : 0 ≤ q) :
    ∀ᶠ n : ℕ in atTop, Marginals P (S₀ n) (w₀ n) d 5 17 n r q (by decide) :=
  marginals P d hg hu (by decide) hr hq

end PairedCount

#print axioms PairedCount.extend_tuple
#print axioms PairedCount.fibre_mass
#print axioms PairedCount.solution_nonneg
#print axioms PairedCount.reference_congr
#print axioms PairedCount.kernel_congr
#print axioms PairedCount.marginals_at
#print axioms PairedCount.marginals
#print axioms PairedCount.marginal_laws
#print axioms PairedCount.five_marginals
