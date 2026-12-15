import ZagierLocalBoundary
import ZagierFinal

/-!
# Integral cycles from local rationality in strictly lower weights

The analytic grid lands in the archimedean window, so the vanishing
test uses only the restrictions of additive functions to symbols there.
The integral differential and its target are unchanged.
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

include hη
theorem local_grid (hv : Agrees F v i η)
    (hr : ∀ j, j < i → LocalRational F v η j) :
    ∃ (S : Labels i → Finset (𝓞 F)), Valid F i S ∧
      ∃ z : Place F (i+2) → Solution F i S η → ℤ,
        (∀ j, Cycle F v i (arg F i S η) (z j)) ∧
        (matrix F (i+2) (arg F i S η) z).det ≠ 0 := by
  obtain ⟨S,hS,res⟩ := finite_grid F i hη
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
    exact boundary_rep_local F v i (fun x : Solution F i S η => x.val) a ha
      (fun j hj x => hv j hj _ x.property.2) hq hp η (fun x => x.property.2) hr i le_rfl g
  let p := (ZagierBasis.combine w).comp (ZagierBasis.combine d).ker.subtype
  obtain ⟨z,hz⟩ := ZagierBasis.independent p (ZagierBasis.cycle_separation d w h)
  refine ⟨S,hS,fun j => (z j).val,fun j => (z j).property,?_⟩
  change (Matrix.of fun l j => ∑ x, ((z j).val x : ℝ) * w x l).det ≠ 0
  rw [← ZagierBasis.cycle_det w (fun j => (z j).val)]
  exact hz

theorem local_rank (hv : Agrees F v i η)
    (hr : ∀ j, j < i → LocalRational F v η j) :
    ∃ w : Place F (i+2) → FormalZ F, (∀ j, sumBoundary F v i (w j) = 0) ∧
      (∀ j, Supported F η (w j)) ∧
      (basis F i).det (fun j => classicalColumn F i (w j)) ≠ 0 := by
  obtain ⟨S,_,z,hz,hd⟩ := local_grid F v i hη hv hr
  obtain ⟨w,hw,hn,he⟩ := formal_output F v i (arg F i S η)
    (fun x => ZagierSpan.excludes F x.property.2)
    (fun x => hv i le_rfl _ x.property.2)
    (η := η) (fun x => x.property.2) z hz
  refine ⟨w,hw,hn,?_⟩
  have heq : (fun j => sumPeriods F v i (w j)) = (fun j => classicalColumn F i (w j)) :=
    funext fun j => classical_eq F v i hv _ (hn j)
  rw [← heq]
  exact he.symm ▸ hd

end ZagierIntegral
#print axioms ZagierIntegral.local_grid
#print axioms ZagierIntegral.local_rank
