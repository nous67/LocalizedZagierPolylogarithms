import DeltaPaired
import PairedCount

/-!
# Conditional count using only the independent paired laws

The main term is the limit of the normalized mass of a ball around
zero, tested against a joint function of all free pairs. Both sides
of the comparison use just product labels. Enumeration of elementary
factors and elimination of a head are internal to the proof.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount Real
open scoped Classical Topology
namespace DeltaCount
open GlobalSieve MainData TileScales PairCondition JointDelta
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 80000

variable {F : Type} [Field F] [NumberField F] {C : Type*} (P : Family (Axis F) C)
  {ι ι₁ ι₂ ι₃ : Type} {k l m : ℕ}
  (p : Frame ι C) (A B D : Finset ι) (d : Coeff F)
  (a : Frame ι₁ C) (b : Frame ι₂ C) (c : Frame ι₃ C)
  (s : ι₁ ⊕ ι₁ ≃ Option (Fin k)) (t : ι₂ ⊕ ι₂ ≃ Option (Fin l))
  (u : ι₃ ⊕ ι₃ ≃ Option (Fin m))
  [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
  (φ : FreePairs.Output F ι₁ ι₂ ι₃ → ℝ)
  (H : ℝ) (v : ι → 𝓞 F)
  (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ ν, mixedEmbedding.normAtPlace ν (TileApprox.chart F y) ≠ 0)

def independent : Measure (ι₁ → FreePairs.Vec F) :=
  Measure.pi fun i => JointDelta.law P (a.left i) (a.right i)

def productLaw : Measure (FreePairs.Output F ι₁ ι₂ ι₃) :=
  (independent P a).prod ((independent P b).prod (independent P c))

def frozen : JointPhysical.Data F :=
  ⟨H,2*A.card,2*B.card,2*D.card,d.a * ∏ i ∈ A, v i,d.b * ∏ i ∈ B, v i,d.c * ∏ i ∈ D, v i⟩

def average : ℝ → ℝ :=
  ballValue (frozen A B D d H v) d φ (productLaw P a b c)

theorem product_prob : IsProbabilityMeasure (productLaw P a b c) := by
  letI hl (i j : C) : IsProbabilityMeasure (JointDelta.law P i j) := JointDelta.prob P i j
  unfold productLaw independent
  infer_instance

theorem group_eq :
    groupLaw P (PairLabels.labels a s) s = independent P a := by
  unfold groupLaw independent
  simp only [← PairLabels.left,← PairLabels.right]

include h in
theorem limit (hH : 0 < H) (hv : ∀ i ∈ D, v i ≠ 0)
    (hφ : ContinuousOn φ (PairedCount.region P a b c)) :
    Tendsto (average P A B D d a b c φ H v) (𝓝[>] (0:ℝ))
      (𝓝 (PairedCount.main P A B D d a b c s t u φ H v)) := by
  have hn : (frozen A B D d H v).c ≠ 0 :=
    mul_ne_zero (right_ne_zero_of_mul d.ne) (prod_ne_zero_iff.mpr hv)
  have hm : JointDelta.image P (PairLabels.labels a s) (PairLabels.labels b t)
      (PairLabels.labels c u) s t u ⊆ PairedCount.region P a b c := by
    rintro _ ⟨x,hx,rfl⟩
    exact PairedCount.project_mem P a b c s t u hx
  have hd := JointDelta.paired P (frozen A B D d H v) d
    (PairLabels.labels a s) (PairLabels.labels b t) (PairLabels.labels c u) s t u φ
    (JointPhysical.valid _ _ _ h hH hn) (hφ.mono hm)
  rw [pairedLaw,group_eq,group_eq,group_eq] at hd
  exact hd

include h in
theorem independent_of_heads {k' l' m' : ℕ}
    (s' : ι₁ ⊕ ι₁ ≃ Option (Fin k')) (t' : ι₂ ⊕ ι₂ ≃ Option (Fin l'))
    (u' : ι₃ ⊕ ι₃ ≃ Option (Fin m')) (hH : 0 < H) (hv : ∀ i ∈ D, v i ≠ 0)
    (hφ : ContinuousOn φ (PairedCount.region P a b c)) :
    PairedCount.main P A B D d a b c s t u φ H v =
      PairedCount.main P A B D d a b c s' t' u' φ H v :=
  tendsto_nhds_unique (limit P A B D d a b c s t u φ H v h hH hv hφ)
    (limit P A B D d a b c s' t' u' φ H v h hH hv hφ)

theorem continuous {M : ℝ} (hφ : PairedCount.Test P a b c φ M) :
    ContinuousOn φ (PairedCount.region P a b c) := by
  refine (LipschitzOnWith.of_dist_le_mul (K := M.toNNReal) ?_).continuousOn
  intro x hx y hy
  rw [Real.dist_eq]
  exact (hφ.2 x hx y hy).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal M) dist_nonneg)

/-- The limit exists for every supported prescription, with a
simultaneous estimate. The target on the paired side does not refer
to an enumeration, a factorization, or a solved variable. -/
def Estimate (S : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ)
    (d : Coeff F) (N R n : ℕ) (r q : ℝ) : Prop :=
  ∀ {ι ι₁ ι₂ ι₃ : Type} [Fintype ι] [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (p : Frame ι C) (A B D : Finset ι) (a : Frame ι₁ C) (b : Frame ι₂ C) (c : Frame ι₃ C),
    PairedCount.Configuration p A B D a b c N R →
    ∀ v : ι → 𝓞 F, v ∈ p.support S →
    ∀ φ : FreePairs.Output F ι₁ ι₂ ι₃ → ℝ, PairedCount.Test P a b c φ (exp (q*n)) →
    ∃ L : ℝ, Tendsto (average P A B D d a b c φ (height n) v) (𝓝[>] (0:ℝ)) (𝓝 L) ∧
      |PairedCount.count A B D d a b c φ S w (height n) R v - L| ≤ exp (-r*n)

def Uniform (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ) : Prop :=
  ∀ (d : Coeff F) (N R : ℕ), 10*N/3+1 ≤ R → ∀ (r q : ℝ), 0 ≤ r → 0 ≤ q →
    ∀ᶠ n : ℕ in atTop, Estimate P (S n) (w n) d N R n r q

variable [Fintype C] {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}

include h in
theorem uniform (hg : ArcLaws.System F P S w) (ht : PairedCount.Uniform P S w) :
    Uniform P S w := by
  intro d N R hR r q hr hq
  filter_upwards [hg.sieve 0 0 le_rfl le_rfl,ht d N R hR r q hr hq] with n hn he
  intro ι ι₁ ι₂ ι₃ _ _ _ _ p A B D a b c hcfg v hv φ hφ
  obtain ⟨⟨s⟩,⟨t⟩,⟨u⟩⟩ := PairedCount.enumerations p A B D a b c hR hcfg
  refine ⟨_, ?_, he p A B D a b c hcfg s t u v hv φ hφ⟩
  apply limit P A B D d a b c s t u φ _ v h (exp_pos _) _ (continuous P a b c φ hφ)
  intro i _
  obtain ⟨g,hg,j,hj,heq⟩ := (p.mem_support _ _).mp hv i
  exact heq ▸ mul_ne_zero (hn.1.valid _ _ hg).1 (hn.1.valid _ _ hj).1

include h in
theorem laws [Nonempty C] :
    ∃ (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ),
      ArcLaws.System F P S w ∧ Uniform P S w := by
  obtain ⟨S,w,hg,_,ht⟩ := PairedCount.laws P h
  exact ⟨S,w,hg,uniform P h hg ht⟩

omit [Fintype C] in
theorem five (ht : Uniform P S w) (d : Coeff F) {r q : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q) :
    ∀ᶠ n : ℕ in atTop, Estimate P (S n) (w n) d 5 17 n r q :=
  ht d 5 17 (by decide) r q hr hq

end DeltaCount
#print axioms DeltaCount.product_prob
#print axioms DeltaCount.limit
#print axioms DeltaCount.independent_of_heads
#print axioms DeltaCount.uniform
#print axioms DeltaCount.laws
#print axioms DeltaCount.five
