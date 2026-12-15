import BelowMajor
import ProductBilinear

/-!
# Exact splitting of a free polynomial into two product sums

A test may couple the labels within each group of a partition. Only
its factorization across the two groups matters. In particular, a
product of individual tests admits any prescribed split of the free
length. All hypotheses on the factors are confined to the original
compact supports, including in the presence of repeated labels.
-/
noncomputable section
open NumberField Finset WeightFive.FourierCount
open scoped Classical
namespace BlockSplit
open GluingScreen MainData GlobalSieve BelowMajor

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

variable {F : Type} [Field F] [NumberField F] {C : Type*} [Fintype C]
    {k u v n : ℕ} {S : C → Finset (𝓞 F)} {w : C → 𝓞 F → ℝ}

section Reindex
variable {I : Type*} [Fintype I]

private theorem group_prod {M : Type*} [CommMonoid M] (e : Fin u ⊕ Fin v ≃ I) (f : I → M) :
    (∏ r, f r) = (∏ r, f (e (.inl r))) * (∏ r, f (e (.inr r))) :=
  (e.prod_comp f).symm.trans (Fintype.prod_sum_type _)

private def regroup (A : Type*) (e : Fin u ⊕ Fin v ≃ I) :
    (I → A) ≃ (Fin u → A) × (Fin v → A) :=
  (e.symm.arrowCongr (Equiv.refl A)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

/-- It suffices to identify the mask on tuples in the assigned supports.
A tuple outside them has zero mass. -/
theorem polynomial (S : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ) (i : Fin n → C)
    (a : 𝓞 F) (M : (Fin n → ↥(sites S)) → ℂ) (e : Fin u ⊕ Fin v ≃ Fin n)
    (X : (Fin u → ↥(sites S)) → ℂ) (Y : (Fin v → ↥(sites S)) → ℂ)
    (hm : ∀ p : Fin n → ↥(sites S), (∀ r, (p r).val ∈ S (i r)) →
      M p = X (fun r => p (e (.inl r))) * Y (fun r => p (e (.inr r)))) :
    BelowThreshold.polynomial S w i a M = ProductBilinear.sum S w
      (fun r => i (e (.inl r))) (fun r => i (e (.inr r))) a X Y := by
  funext α
  unfold BelowThreshold.polynomial poly ProductBilinear.sum
  refine Fintype.sum_equiv (regroup _ e) _ _ ?_
  intro p
  have ht : ((∏ r, extend S w (i r) (p r) : ℝ) : ℂ) * M p =
      ((∏ r, extend S w (i r) (p r) : ℝ) : ℂ) *
        (X (fun r => p (e (.inl r))) * Y (fun r => p (e (.inr r)))) := by
    by_cases hp : ∀ r, (p r).val ∈ S (i r)
    · rw [hm p hp]
    obtain ⟨r,hr⟩ := not_forall.mp hp
    have hz : (∏ r, extend S w (i r) (p r)) = 0 :=
      prod_eq_zero (mem_univ r) (if_neg hr)
    rw [hz, Complex.ofReal_zero, zero_mul, zero_mul]
  dsimp only
  rw [ht,group_prod e (fun r => extend S w (i r) (p r)),group_prod e (fun r => (p r).val),
    Complex.ofReal_mul, ← mul_assoc a, mul_mul_mul_comm]
  rfl

end Reindex

variable {P : Family (Axis F) C} {T : Finset C} {L H W cap B ε : ℝ}

/-- A test which factors on the compact supports, one function for
each occurrence of a label. -/
def Product (x : Test F P k T L) : Prop :=
  ∃ f : Option (Fin k) → (Axis F → ℝ) → ℂ,
    (∀ r, ∀ y ∈ P.Z (BlockIntegral.label x.i x.j r), ‖f r y‖ ≤ 1) ∧
    ∀ y, (∀ r, y r ∈ P.Z (BlockIntegral.label x.i x.j r)) →
      x.Z y = ∏ r, f r (y r)

/-- A test factoring across a specified partition. Neither function
needs to factor any further. -/
def Factors (x : Test F P k T L) (e : Fin u ⊕ Fin v ≃ Option (Fin k)) : Prop :=
  ∃ (f : (Fin u → Axis F → ℝ) → ℂ) (g : (Fin v → Axis F → ℝ) → ℂ),
    ∀ y, (∀ r, y r ∈ P.Z (BlockIntegral.label x.i x.j r)) →
      ‖f (fun r => y (e (.inl r)))‖ ≤ 1 ∧
      ‖g (fun r => y (e (.inr r)))‖ ≤ 1 ∧
      x.Z y = f (fun r => y (e (.inl r))) * g (fun r => y (e (.inr r)))

theorem Product.factors {x : Test F P k T L} (hx : Product x)
    (e : Fin u ⊕ Fin v ≃ Option (Fin k)) : Factors x e := by
  obtain ⟨f,hf,he⟩ := hx
  refine ⟨fun y => ∏ r, f (e (.inl r)) (y r), fun y => ∏ r, f (e (.inr r)) (y r), ?_⟩
  intro y hy
  refine ⟨?_,?_,(he y hy).trans (group_prod e (fun r => f r (y r)))⟩
  · rw [norm_prod]
    exact prod_le_one (fun _ _ => norm_nonneg _) (fun r _ => hf _ _ (hy (e (.inl r))))
  · rw [norm_prod]
    exact prod_le_one (fun _ _ => norm_nonneg _) (fun r _ => hf _ _ (hy (e (.inr r))))

private theorem mask_on (S : C → Finset (𝓞 F)) (H : ℝ) (x : Test F P k T L)
    (p : Fin (k+1) → ↥(sites S))
    (hp : ∀ r, (p r).val ∈ S (labels (draw S H x) r)) :
    mask (draw S H x) p = x.Z (fun r =>
      AmbientTile.scaled (RingOfIntegers.basis F) H (p ((finSuccEquiv k).symm r)).val) := by
  have h0 : (p 0).val ∈ S x.i := by
    simpa only [labels, Fin.cons_zero, draw, BlockIntegral.block] using hp 0
  have ht (r : Fin k) : (Fin.tail p r).val ∈ S (x.j r) := by
    simpa only [labels, Fin.cons_succ, draw, BlockIntegral.block, Fin.tail] using hp r.succ
  simp only [mask, draw, BlockIntegral.block, dif_pos h0, if_pos ht]
  apply congrArg x.Z
  funext r
  cases r with
  | none => rw [finSuccEquiv_symm_none]; rfl
  | some r => rw [finSuccEquiv_symm_some]; rfl

private def bounded (z : ℂ) := if ‖z‖ ≤ 1 then z else 0

private theorem bounded_norm (z : ℂ) : ‖bounded z‖ ≤ 1 := by
  unfold bounded
  split
  · assumption
  · simp

private theorem label_eq (S : C → Finset (𝓞 F)) (H : ℝ) (x : Test F P k T L)
    (r : Option (Fin k)) :
    labels (draw S H x) ((finSuccEquiv k).symm r) = BlockIntegral.label x.i x.j r := by
  cases r with
  | none => rw [finSuccEquiv_symm_none, labels, Fin.cons_zero]; rfl
  | some r => rw [finSuccEquiv_symm_some, labels, Fin.cons_succ]; rfl

/-- A prescribed two-block factorization gives an exact bilinear
representation of the torus polynomial at all frequencies at once. -/
theorem of_factors
    (G : Discrete (RingOfIntegers.basis F) P H W cap B ε S w)
    (x : Test F P k T L) (e : Fin u ⊕ Fin v ≃ Option (Fin k)) (hx : Factors x e) (a : 𝓞 F) :
    ∃ (i : Fin u → C) (j : Fin v → C)
      (X : (Fin u → ↥(sites S)) → ℂ) (Y : (Fin v → ↥(sites S)) → ℂ),
      (∀ p, ‖X p‖ ≤ 1) ∧ (∀ p, ‖Y p‖ ≤ 1) ∧
      TorusSum.polynomial (draw S H x) w a = ProductBilinear.sum S w i j a X Y := by
  obtain ⟨f,g,hfg⟩ := hx
  let E := e.trans (finSuccEquiv k).symm
  let i := labels (draw S H x)
  let sample := fun z : ↥(sites S) => AmbientTile.scaled (RingOfIntegers.basis F) H z.val
  let X := fun p : Fin u → ↥(sites S) => bounded (f (fun r => sample (p r)))
  let Y := fun p : Fin v → ↥(sites S) => bounded (g (fun r => sample (p r)))
  refine ⟨fun r => i (E (.inl r)),fun r => i (E (.inr r)), X,Y,
    fun _ => bounded_norm _,fun _ => bounded_norm _,?_⟩
  rw [BelowMajor.reindex]
  refine polynomial S w i a _ E X Y ?_
  intro p hp
  let y := fun r : Option (Fin k) => sample (p ((finSuccEquiv k).symm r))
  have hy (r : Option (Fin k)) : y r ∈ P.Z (BlockIntegral.label x.i x.j r) := by
    rw [← label_eq S H x r]
    exact (G.valid _ _ (hp ((finSuccEquiv k).symm r))).2.2
  obtain ⟨hf,hg,he⟩ := hfg y hy
  rw [mask_on S H x p hp]
  change x.Z y = bounded (f (fun r => y (e (.inl r)))) * bounded (g (fun r => y (e (.inr r))))
  rw [he,bounded,bounded,if_pos hf,if_pos hg]

/-- The free length can be divided arbitrarily for a product test.
Both masks are bounded even on the full common alphabet. -/
theorem split
    (G : Discrete (RingOfIntegers.basis F) P H W cap B ε S w)
    (x : Test F P k T L) (hx : Product x) (huv : u+v = k+1) (a : 𝓞 F) :
    ∃ (i : Fin u → C) (j : Fin v → C)
      (X : (Fin u → ↥(sites S)) → ℂ) (Y : (Fin v → ↥(sites S)) → ℂ),
      (∀ p, ‖X p‖ ≤ 1) ∧ (∀ p, ‖Y p‖ ≤ 1) ∧
      TorusSum.polynomial (draw S H x) w a = ProductBilinear.sum S w i j a X Y := by
  let e : Fin u ⊕ Fin v ≃ Option (Fin k) := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin, huv])
  exact of_factors G x e (hx.factors e) a

end BlockSplit
#print axioms BlockSplit.polynomial
#print axioms BlockSplit.Product.factors
#print axioms BlockSplit.of_factors
#print axioms BlockSplit.split
