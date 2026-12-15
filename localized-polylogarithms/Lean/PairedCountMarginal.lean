import PairedCountKernel

/-!
# Conditional marginal comparison for one equation law

The ambient group partition, coefficients and signed test are fixed
when a subset is prescribed. Internally we put a group with most
prescribed labels first. This rotates neither the discrete equation
nor the ambient test. The reference value is an explicit elementary
head integral for that ordering.
-/

noncomputable section
open NumberField Finset Real Filter WeightFive.FourierCount
open scoped Classical
namespace PairedCount
open GlobalSieve TileScales PairCondition
open MainData (Coeff)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

variable {F : Type} [Field F] [NumberField F] {C : Type*} {ι : Type}
  (P : Family (Axis F) C) (p : Frame ι C)
  {S : C → Finset (𝓞 F)} {w : C → 𝓞 F → ℝ}
  {A B D T X Y Z : Finset ι} {N R n : ℕ} {M r q H : ℝ}

theorem scaled_mem (hs : ∀ j, ∀ x ∈ S j,
      AmbientTile.scaled (RingOfIntegers.basis F) H x ∈ P.Z j)
    {v : ι → 𝓞 F} (hv : p.Supported S v) :
    block P p (JointPaired.scale H v) := by
  intro i
  obtain ⟨x,hx,y,hy,h⟩ := hv i
  exact ⟨_,hs _ _ hx,_,hs _ _ hy,(FreePairs.pair_scaled F H x y).trans
    (congrArg (AmbientTile.scaled (RingOfIntegers.basis F) (H^2)) h)⟩

variable [DecidableEq ι] [Fintype ι]

def FullTest (ψ : (ι → FreePairs.Vec F) → ℝ) (M : ℝ) : Prop :=
  (∀ x, block P p x → |ψ x| ≤ M) ∧
  (∀ x, block P p x → ∀ y, block P p y → |ψ x - ψ y| ≤ M * dist x y)

omit [Fintype ι] in
theorem glue_block {v : ι → FreePairs.Vec F} (hv : block P p v)
    {x : FreePairs.Output F X Y Z}
    (hx : x ∈ region P (cut p X) (cut p Y) (cut p Z)) :
    block P p (glue v x.1 x.2.1 x.2.2) := by
  intro i
  unfold glue
  split_ifs with h₁ h₂ h₃
  · exact hx.1 ⟨i,h₁⟩
  · exact hx.2.1 ⟨i,h₂⟩
  · exact hx.2.2 ⟨i,h₃⟩
  · exact hv i

theorem glue_dist (v : ι → FreePairs.Vec F)
    (x y : FreePairs.Output F X Y Z) :
    dist (glue v x.1 x.2.1 x.2.2) (glue v y.1 y.2.1 y.2.2) ≤ dist x y := by
  refine (dist_pi_le_iff dist_nonneg).mpr fun i => ?_
  have hh : max (dist x.2.1 y.2.1) (dist x.2.2 y.2.2) ≤ dist x y := le_max_right _ _
  unfold glue
  split_ifs with h₁ h₂ h₃
  · exact (dist_le_pi_dist x.1 y.1 ⟨i,h₁⟩).trans (le_max_left _ _)
  · exact (dist_le_pi_dist x.2.1 y.2.1 ⟨i,h₂⟩).trans ((le_max_left _ _).trans hh)
  · exact (dist_le_pi_dist x.2.2 y.2.2 ⟨i,h₃⟩).trans ((le_max_right _ _).trans hh)
  · rw [dist_self]; exact dist_nonneg

theorem insertTest_ok (X Y Z : Finset ι) {v : ι → 𝓞 F}
    (hv : block P p (JointPaired.scale H v)) (ψ : (ι → FreePairs.Vec F) → ℝ)
    (hM : 0 ≤ M) (hψ : FullTest P p ψ M) :
    Test P (cut p X) (cut p Y) (cut p Z) (insertTest H X Y Z v ψ) M := by
  refine ⟨fun x hx => hψ.1 _ (glue_block P p hv hx),fun x hx y hy => ?_⟩
  exact (hψ.2 _ (glue_block P p hv hx) _ (glue_block P p hv hy)).trans
    (mul_le_mul_of_nonneg_left (glue_dist _ x y) hM)

omit [Fintype ι] in
def ordering (hU : A.card = R) (small : T.card < R) :
    ↥(A \ T) ⊕ ↥(A \ T) ≃ Option (Fin (PairedOne.tail R (A ∩ T).card)) :=
  PairLabels.split (by
    have hh := card_inter_add_card_sdiff A T
    have he : (A ∩ T).card ≤ T.card := card_le_card inter_subset_right
    rw [Fintype.card_coe]
    unfold PairedOne.tail
    omega)

def ordered (H : ℝ) (d : Coeff F) (g : Groups A B D R) (small : T.card < R)
    (v : ι → 𝓞 F) (ψ : (ι → FreePairs.Vec F) → ℝ) : ℝ :=
  main P (A ∩ T) (B ∩ T) (D ∩ T) d
    (cut p (A \ T)) (cut p (B \ T)) (cut p (D \ T))
    (ordering g.cardA small) (ordering g.cardB small) (ordering g.cardD small)
    (insertTest H (A \ T) (B \ T) (D \ T) v ψ) H v

theorem ordered_bound (hw : ∀ i, ∀ a ∈ S i, 0 < w i a)
    (d : Coeff F) (ht : Estimate P S w d N R n r q) (g : Groups A B D R)
    (small : T.card < R) (hT : T.card ≤ 2*N)
    (hB : (B ∩ T).card ≤ (A ∩ T).card) (hD : (D ∩ T).card ≤ (A ∩ T).card)
    {v : ι → 𝓞 F} (hv : v ∈ p.support S) (hv' : block P p (JointPaired.scale (height n) v))
    (ψ : (ι → FreePairs.Vec F) → ℝ) (hψ : FullTest P p ψ (exp (q*n))) :
    |kernel p S w (height n) R d A B D T v ψ -
      ordered P p (height n) d g small v ψ| ≤ exp (-r*n) := by
  rw [kernel_eq p S w (height n) R d hw g T hv ψ]
  exact ht p _ _ _ _ _ _ (g.config p hT hB hD)
    (ordering g.cardA small) (ordering g.cardB small) (ordering g.cardD small)
    v hv _ (insertTest_ok P p _ _ _ hv' ψ (exp_pos _).le hψ)

def rotate (d : Coeff F) : Coeff F where
  a := d.b
  b := d.c
  c := d.a
  ne := by rw [mul_comm _ d.a,← mul_assoc]; exact d.ne
  ab := d.bc
  ac := d.ab.symm
  bc := d.ac.symm
  two p hp := by rw [mul_comm _ d.a,← mul_assoc]; exact d.two p hp

def Groups.rotate (g : Groups A B D R) : Groups B D A R where
  ab := g.bd
  ad := g.ab.symm
  bd := g.ad.symm
  all := by rw [union_comm _ A,← union_assoc,g.all]
  cardA := g.cardB
  cardB := g.cardD
  cardD := g.cardA

theorem kernel_rotate (S : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ)
    (H : ℝ) (R : ℕ) (d : Coeff F) (A B D T : Finset ι)
    (v : ι → 𝓞 F) (ψ : (ι → FreePairs.Vec F) → ℝ) :
    kernel p S w H R d A B D T v ψ =
    kernel p S w H R (rotate d) B D A T v ψ := by
  have he (z : ι → 𝓞 F) : equation d A B D z ↔ equation (rotate d) B D A z := by
    unfold equation
    dsimp only [rotate]
    rw [add_comm _ (d.a * _),← add_assoc]
  simp only [kernel,solution,he]

def reference (H : ℝ) (d : Coeff F) (g : Groups A B D R) (small : T.card < R)
    (v : ι → 𝓞 F) (ψ : (ι → FreePairs.Vec F) → ℝ) : ℝ :=
  if (B ∩ T).card ≤ (A ∩ T).card ∧ (D ∩ T).card ≤ (A ∩ T).card then
    ordered P p H d g small v ψ
  else if (D ∩ T).card ≤ (B ∩ T).card then
    ordered P p H (rotate d) g.rotate small v ψ
  else ordered P p H (rotate (rotate d)) g.rotate.rotate small v ψ

theorem marginal (hw : ∀ i, ∀ a ∈ S i, 0 < w i a)
    (d : Coeff F) (h₁ : Estimate P S w d N R n r q)
    (h₂ : Estimate P S w (rotate d) N R n r q)
    (h₃ : Estimate P S w (rotate (rotate d)) N R n r q)
    (g : Groups A B D R) (small : T.card < R) (hT : T.card ≤ 2*N)
    {v : ι → 𝓞 F} (hv : v ∈ p.support S) (hv' : block P p (JointPaired.scale (height n) v))
    (ψ : (ι → FreePairs.Vec F) → ℝ) (hψ : FullTest P p ψ (exp (q*n))) :
    |kernel p S w (height n) R d A B D T v ψ -
      reference P p (height n) d g small v ψ| ≤ exp (-r*n) := by
  unfold reference
  split_ifs with ha hb
  · exact ordered_bound P p hw d h₁ g small hT ha.1 ha.2 hv hv' ψ hψ
  · rw [kernel_rotate p _ _ _ _ d]
    exact ordered_bound P p hw _ h₂ g.rotate small hT hb (by omega) hv hv' ψ hψ
  · rw [kernel_rotate p _ _ _ _ d,kernel_rotate p _ _ _ _ (rotate d)]
    exact ordered_bound P p hw _ h₃ g.rotate.rotate small hT (by omega) (by omega) hv hv' ψ hψ

end PairedCount
#print axioms PairedCount.scaled_mem
#print axioms PairedCount.glue_block
#print axioms PairedCount.glue_dist
#print axioms PairedCount.insertTest_ok
#print axioms PairedCount.ordered_bound
#print axioms PairedCount.kernel_rotate
#print axioms PairedCount.marginal
