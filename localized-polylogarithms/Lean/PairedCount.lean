import PairJoint
import JointPaired
import PairLabels

/-!
# Uniform count on three blocks of product labels

Every finite sum in the final comparison uses the product labels and
their actual marginal masses, including collisions. The comparison term
uses the elementary head integral of the pulled-back test. Separate
bijections in each group enumerate the two slots in each pair. The
estimate holds simultaneously for every such enumeration.
-/

noncomputable section
open NumberField Finset Real Filter WeightFive.FourierCount
open scoped Classical
namespace PairedCount
open MainData GlobalSieve TileScales PairCondition PairLabels
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 200000

variable {F : Type} [Field F] [NumberField F] {C : Type*} (P : Family (Axis F) C)
  {ι ι₁ ι₂ ι₃ : Type} {k l m : ℕ}
  (p : Frame ι C) (A B D : Finset ι) (d : Coeff F)
  (a : Frame ι₁ C) (b : Frame ι₂ C) (c : Frame ι₃ C)
  (s : ι₁ ⊕ ι₁ ≃ Option (Fin k)) (t : ι₂ ⊕ ι₂ ≃ Option (Fin l))
  (u : ι₃ ⊕ ι₃ ≃ Option (Fin m))

/-- The support condition on the paired side uses only the two
elementary compact sets at each label. -/
def block (a : Frame ι C) (x : ι → FreePairs.Vec F) : Prop :=
  ∀ i, ∃ v ∈ P.Z (a.left i), ∃ w ∈ P.Z (a.right i), FreePairs.pair F v w = x i

def region : Set (FreePairs.Output F ι₁ ι₂ ι₃) :=
  {x | block P a x.1 ∧ block P b x.2.1 ∧ block P c x.2.2}

theorem project_mem {x : FreePairs.Input F k l m}
    (hx : x ∈ JointPullback.support P (labels a s) (labels b t) (labels c u)) :
    FreePairs.project F (JointPaired.slots s t u) x ∈ region P a b c := by
  have aux {J : Type} {n : ℕ} (q : Frame J C) (e : J ⊕ J ≃ Option (Fin n))
      (y : JointCube.Block (Axis F) n)
      (hy : ∀ i, y i ∈ P.Z (BlockIntegral.label (labels q e).head (labels q e).tail i)) :
      block P q (fun j => FreePairs.pair F (y (e (.inl j))) (y (e (.inr j)))) := by
    intro i
    exact ⟨_, (left q e i).symm ▸ hy (e (.inl i)), _, (right q e i).symm ▸ hy (e (.inr i)), rfl⟩
  exact ⟨aux a s _ hx.1,aux b t _ hx.2.1,aux c u _ hx.2.2⟩

variable [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
  (φ : FreePairs.Output F ι₁ ι₂ ι₃ → ℝ)

def Test (M : ℝ) : Prop :=
  (∀ x ∈ region P a b c, |φ x| ≤ M) ∧
  (∀ x ∈ region P a b c, ∀ y ∈ region P a b c, |φ x - φ y| ≤ M * dist x y)

theorem pullback {M K : ℝ} (hM : 0 ≤ M) (hK : FreePairs.cost F P.R * M ≤ K)
    (hφ : Test P a b c φ M) :
    let S := JointPullback.support P (labels a s) (labels b t) (labels c u)
    let f := fun x => φ (FreePairs.project F (JointPaired.slots s t u) x)
    (∀ x ∈ S, |f x| ≤ K) ∧ (∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ K * dist x y) := by
  dsimp only
  have mem := fun x hx => project_mem P a b c s t u (x := x) hx
  have bound := JointPullback.support_bound P (labels a s) (labels b t) (labels c u)
  refine ⟨fun x hx => (hφ.1 _ (mem x hx)).trans
    ((le_mul_of_one_le_left hM (FreePairs.cost_one F P.R)).trans hK), ?_⟩
  intro x hx y hy
  refine (hφ.2 _ (mem x hx) _ (mem y hy)).trans ((mul_le_mul_of_nonneg_left
    (FreePairs.lip F _ P.hR (bound x hx) (bound y hy)) hM).trans ?_)
  rw [← mul_assoc, mul_comm M]
  exact mul_le_mul_of_nonneg_right hK dist_nonneg

/-- The main term solves for the third elementary head and then
evaluates the test at the resulting tuple of paired coordinates. -/
def main (H : ℝ) (v : ι → 𝓞 F) : ℝ :=
  PairJoint.main P A B D d (labels a s) (labels b t) (labels c u) H v
    (fun x => φ (FreePairs.project F (JointPaired.slots s t u) x))

/-- The actual sum on the three free blocks, after fixing the
prescribed products. It has no remaining conditioning denominator. -/
def count (S : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ) (H : ℝ) (R : ℕ)
    (v : ι → 𝓞 F) : ℝ :=
  JointPaired.count S w H R (d.a * ∏ i ∈ A, v i) (d.b * ∏ i ∈ B, v i)
    (d.c * ∏ i ∈ D, v i) a b c φ

variable [Fintype ι] {S : C → Finset (𝓞 F)} {w : C → 𝓞 F → ℝ}

theorem condition (hw : ∀ i, ∀ z ∈ S i, 0 < w i z) (H : ℝ) (R : ℕ)
    (v : ι → 𝓞 F) (hv : p.Supported S v) :
    p.condition S w v (PairJoint.elementary P p A B D d (labels a s) (labels b t)
      (labels c u) S w H R (fun x => φ (FreePairs.project F (JointPaired.slots s t u) x))) =
    count A B D d a b c φ S w H R v := by
  have hd := (p.pos_iff S w hw v).mpr hv
  rw [Frame.condition,div_eq_iff hd.ne',mul_comm,Frame.denominator,sum_mul]
  refine sum_congr rfl fun x hx => ?_
  apply congrArg (_ * ·)
  rw [PairJoint.elementary,JointPaired.identity _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (matches_frame a s) (matches_frame b t) (matches_frame c u),
    p.freeze_assign,p.freeze_assign,p.freeze_assign,(mem_filter.mp hx).2]
  rfl

include s in
theorem length (R g : ℕ) (h : g + Fintype.card ι₁ = R) :
    2*g+k+1 = 2*R := by
  have he := Fintype.card_congr s
  rw [Fintype.card_sum,Fintype.card_option,Fintype.card_fin] at he
  omega

/-- The first group is the one with most prescriptions. The avoided
labels are exactly those needed by the underlying count. -/
structure Configuration (N R : ℕ) : Prop where
  ab : Disjoint A B
  ad : Disjoint A D
  bd : Disjoint B D
  largestB : B.card ≤ A.card
  largestD : D.card ≤ A.card
  size : A.card + B.card + D.card ≤ 2*N
  lengthA : A.card + Fintype.card ι₁ = R
  lengthB : B.card + Fintype.card ι₂ = R
  lengthD : D.card + Fintype.card ι₃ = R
  freeA : Disjoint (p.labels B ∪ p.labels D) (a.labels univ)
  freeB : Disjoint (p.labels A ∪ p.labels D) (b.labels univ)
  freeD : Disjoint (p.labels A ∪ p.labels B) (c.labels univ)

omit [Fintype ι] in
/-- All admissible groups have enough free pairs to form head and tail
enumerations, including at the endpoint of the split budget. -/
theorem enumerations {N R : ℕ} (hR : 10*N/3+1 ≤ R)
    (h : Configuration p A B D a b c N R) :
    Nonempty (ι₁ ⊕ ι₁ ≃ Option (Fin (PairedOne.tail R A.card))) ∧
    Nonempty (ι₂ ⊕ ι₂ ≃ Option (Fin (PairedOne.tail R B.card))) ∧
    Nonempty (ι₃ ⊕ ι₃ ≃ Option (Fin (PairedOne.tail R D.card))) := by
  have h₁ := h.lengthA
  have h₂ := h.lengthB
  have h₃ := h.lengthD
  have hs := h.size
  exact ⟨⟨PairLabels.split (by unfold PairedOne.tail; omega)⟩,
    ⟨PairLabels.split (by unfold PairedOne.tail; omega)⟩,
    ⟨PairLabels.split (by unfold PairedOne.tail; omega)⟩⟩

variable [Fintype C]

omit [Fintype C] in
theorem compare (hw : ∀ i, ∀ z ∈ S i, 0 < w i z) {N R n : ℕ} {r q M : ℝ}
    (ht : JointRaw.Estimate F P S w d (2*R) n r q)
    (hR : 10*N/3+1 ≤ R) (h : Configuration p A B D a b c N R)
    (v : ι → 𝓞 F) (hv : v ∈ p.support S)
    (hM : 0 ≤ M) (hK : FreePairs.cost F P.R * M ≤ exp (q*n)) (hφ : Test P a b c φ M) :
    |count A B D d a b c φ S w (height n) R v -
      main P A B D d a b c s t u φ (height n) v| ≤ exp (-r*n) := by
  have hv' := (p.mem_support S v).mp hv
  obtain ⟨hs,hl⟩ := pullback P a b c s t u φ hM hK hφ
  rw [← condition P p A B D d a b c s t u φ hw _ _ _ hv']
  exact PairJoint.compare P p A B D d _ _ _ hw ht hR
    h.ab h.ad h.bd h.largestB h.largestD h.size
    (length s R _ h.lengthA) (length t R _ h.lengthB) (length u R _ h.lengthD)
    (avoids a s h.freeA) (avoids b t h.freeB) (avoids c u h.freeD)
    v hv' _ hs hl

/-- The quantifiers over prescribed values, free labels, choices of
heads, and tests are all inside the scale quantifier. -/
def Estimate (S : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ)
    (d : Coeff F) (N R n : ℕ) (r q : ℝ) : Prop :=
  ∀ {ι ι₁ ι₂ ι₃ : Type} [Fintype ι] [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (p : Frame ι C) (A B D : Finset ι) (a : Frame ι₁ C) (b : Frame ι₂ C) (c : Frame ι₃ C),
    Configuration p A B D a b c N R →
    ∀ {k l m : ℕ} (s : ι₁ ⊕ ι₁ ≃ Option (Fin k)) (t : ι₂ ⊕ ι₂ ≃ Option (Fin l))
      (u : ι₃ ⊕ ι₃ ≃ Option (Fin m)) (v : ι → 𝓞 F), v ∈ p.support S →
    ∀ φ : FreePairs.Output F ι₁ ι₂ ι₃ → ℝ, Test P a b c φ (exp (q*n)) →
    |count A B D d a b c φ S w (height n) R v -
      main P A B D d a b c s t u φ (height n) v| ≤ exp (-r*n)

def Uniform (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ) : Prop :=
  ∀ (d : Coeff F) (N R : ℕ), 10*N/3+1 ≤ R → ∀ (r q : ℝ), 0 ≤ r → 0 ≤ q →
    ∀ᶠ n : ℕ in atTop, Estimate P (S n) (w n) d N R n r q

variable {S₀ : ℕ → C → Finset (𝓞 F)} {w₀ : ℕ → C → 𝓞 F → ℝ}

theorem uniform (hg : ArcLaws.System F P S₀ w₀) (ht : JointRaw.Uniform F P S₀ w₀) :
    Uniform P S₀ w₀ := by
  intro d N R hR r q hr hq
  filter_upwards [hg.sieve 0 0 le_rfl le_rfl, ht d (2*R) r (q+1) hr (by positivity),
    JointRaw.absorb (FreePairs.cost F P.R) q] with n hS hraw hcost
  intro ι ι₁ ι₂ ι₃ _ _ _ _ p A B D a b c h k l m s t u v hv φ hφ
  exact compare P p A B D d a b c s t u φ (fun i x hx => (hS.1.atom i x hx).1)
    hraw hR h v hv (exp_pos _).le hcost hφ

theorem laws [Nonempty C]
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0) :
    ∃ (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ),
      ArcLaws.System F P S w ∧ JointRaw.Uniform F P S w ∧ Uniform P S w := by
  obtain ⟨S,w,hg,ht⟩ := JointRaw.laws F P h
  exact ⟨S,w,hg,ht,uniform P hg ht⟩

omit [Fintype C] in
theorem five (h : Uniform P S₀ w₀) (d : Coeff F) {r q : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q) :
    ∀ᶠ n : ℕ in atTop, Estimate P (S₀ n) (w₀ n) d 5 17 n r q :=
  h d 5 17 (by decide) r q hr hq

end PairedCount
#print axioms PairedCount.project_mem
#print axioms PairedCount.pullback
#print axioms PairedCount.condition
#print axioms PairedCount.length
#print axioms PairedCount.enumerations
#print axioms PairedCount.compare
#print axioms PairedCount.uniform
#print axioms PairedCount.laws
#print axioms PairedCount.five
