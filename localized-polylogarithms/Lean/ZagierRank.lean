import ZagierSeparation
import ZagierReduction
import ZagierReference

/-!
# Integral rank before the top regulator comparison

Only the lower weights require a rationality comparison. The cycles are
integral from the outset and have zero boundary in the recursive group.
At weight two there are no lower-weight assumptions.
-/
noncomputable section
open NumberField Module PeriodCriterion DirectSymbol
open scoped Classical TensorProduct
namespace ZagierIntegral
open ZagierComparison
set_option maxHeartbeats 6100000
set_option synthInstance.maxHeartbeats 390000
set_option maxRecDepth 4000
variable (F : Type) [Field F] [NumberField F] (v : Values F) (i : ℕ)
    {η : ℝ} (hη : 0 < η)

/-- Exterior and tensor symbols use all nondegenerate arguments. The
values outside the window are parameters, since the convergent series
used here is only evaluated inside the window. -/
def Agrees (η : ℝ) : Prop :=
  ∀ j, j ≤ i → ∀ a, region F η a → v j a = periods F (j+2) a

theorem affine_logs (S : Labels i → Finset (𝓞 F)) (hs : Valid F i S) :
    (∃ (c : Additive Fˣ) (u : ∀ l, ↥(S l) → Additive Fˣ),
       ∀ x : Solution F i S η, logZ F (1-arg F i S η x) = c + ∑ l, u l (x.val l)) ∧
    (∃ (c : Additive Fˣ) (u : ∀ l, ↥(S l) → Additive Fˣ),
       ∀ x : Solution F i S η, logZ F (arg F i S η x) = c + ∑ l, u l (x.val l)) := by
  let ℓ := AddMonoidHom.id (Additive Fˣ)
  let p := (G i).logContribution S ℓ
  have he (x : Solution F i S η) :=
    (G i).log_affine S ℓ x.val (fun j => hs.2.1 j _ (x.val j).property) x.property.1
  refine ⟨⟨(offset ℓ).1,fun j z => (p j z).1,?_⟩,⟨(offset ℓ).2,fun j z => (p j z).2,?_⟩⟩
  · intro x
    simpa only [Prod.fst_add,Prod.fst_sum] using congrArg Prod.fst (he x)
  · intro x
    simpa only [Prod.snd_add,Prod.snd_sum] using congrArg Prod.snd (he x)

theorem grid_rank (hind : Independence F i hη) (hv : Agrees F v i η)
    (hr : ∀ j, j < i → RationalPeriods F v j) :
    ∃ (S : Labels i → Finset (𝓞 F)), Valid F i S ∧
      ∃ z : Place F (i+2) → Solution F i S η → ℤ,
        (∀ j, Cycle F v i (arg F i S η) (z j)) ∧
        (matrix F (i+2) (arg F i S η) z).det ≠ 0 := by
  obtain ⟨S,hS,res⟩ := finite_restriction F i hη (positive_of_independence F i hη hind)
  let a := arg F i S η
  let t : ∀ j, ↥(S j) := fun j => ⟨_,(hS.1 j).choose_spec⟩
  let d := fun x => raw F v i (a x)
  let w := fun x => periods F (i+2) (a x)
  have ha (x) : a x ≠ 0 ∧ a x ≠ 1 := ZagierSpan.excludes F x.property.2
  obtain ⟨hq,hp⟩ := affine_logs F i (η:=η) S hS
  have h : ∀ L : Dual ℝ (Reg F i), ∀ g : D F v i →+ ℝ, (∀ x, L (w x) = g (d x)) → L = 0 := by
    intro L g he
    apply unique_top F i (fun x : Solution F i S η => x.val) a res t L
    change ZagierLabels.Rep _ _ _ (fun x => L (w x))
    simp_rw [he]
    exact boundary_rep F v i (fun x : Solution F i S η => x.val) a ha
      (fun j hj x => hv j hj _ x.property.2) hq hp hr i le_rfl g
  let p := (ZagierBasis.combine w).comp (ZagierBasis.combine d).ker.subtype
  obtain ⟨z,hz⟩ := ZagierBasis.independent p (ZagierBasis.cycle_separation d w h)
  refine ⟨S,hS,fun j => (z j).val,fun j => (z j).property,?_⟩
  change (Matrix.of fun l j => ∑ x, ((z j).val x : ℝ) * w x l).det ≠ 0
  rw [← ZagierBasis.cycle_det w (fun j => (z j).val)]
  exact hz

/-- A reference regulator, with no assumption that the image of the
cycle lift spans, or even that the lift is injective. -/
structure Reference where
  K : Type
  [addK : AddCommGroup K]
  [modK : Module ℚ K]
  k : Basis (Place F (i+2)) ℚ K
  r : (ℝ ⊗[ℚ] K) ≃ₗ[ℝ] Reg F i
  lift : (δ F v i).ker →+ K
  compatibility : ∀ x : (δ F v i).ker,
      r ((1:ℝ) ⊗ₜ[ℚ] lift x) = ((i+1).factorial : ℝ) • π F v i x.val

attribute [instance] Reference.addK Reference.modK

omit [NumberField F] in
theorem Reference.rational (R : Reference F v i) : RationalPeriods F v i :=
  ⟨_,ZagierReference.integral F v i R.k R.r R.lift R.compatibility⟩

end ZagierIntegral
#print axioms ZagierIntegral.affine_logs
#print axioms ZagierIntegral.grid_rank
#print axioms ZagierIntegral.Reference.rational
