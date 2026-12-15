import SourceTargets
import ZagierWedgeTransfer

/-!
# Recovering the actual comparison premise from a skew bottom boundary

A compatible regulator formula with finitely generated image for a skew
pairing can also be used as the comparison input. The transfer doubles
the integral classes and halves their rational images. This does not use
inversion as an integral relation in the ordinary exterior square.
-/
noncomputable section
open scoped Classical TensorProduct
open NumberField PeriodCriterion ZagierIntegral ZagierReference
namespace BBDR.Published
set_option maxHeartbeats 5300000
set_option synthInstance.maxHeartbeats 430000
set_option synthInstance.maxSize 950
set_option maxRecDepth 4300

variable (F : Type) [Field F] (i : ℕ)
    {E : Type} [AddCommGroup E] [Module ℚ E]
    (r : E →ₗ[ℚ] target F i)

theorem comparison_primitive_iff :
    ComparisonExists F standard i r ↔
      ∃ ψ : ↥(Primitives F (globalValues F) i) →+ E, ψ.range.FG ∧
        ∀ z, selected F i r (ψ z) =
          ((i+1).factorial : ℝ) • π F (globalValues F) i z.val := by
  let e := (quotientEquiv F standard i).symm.trans (equiv F i)
  have he (z : Cycle F i) :
      e (quotientEquiv F standard i (mk F i z)) = equiv F i (mk F i z) := by
    simp only [e,AddEquiv.trans_apply,AddEquiv.symm_apply_apply]
  constructor
  · rintro ⟨g,hg,h⟩
    refine ⟨g.comp e.symm.toAddMonoidHom,?_,?_⟩
    · have hrg : (g.comp e.symm.toAddMonoidHom).range = g.range := by
        ext y
        constructor
        · rintro ⟨x,rfl⟩
          exact ⟨e.symm x,rfl⟩
        · rintro ⟨x,rfl⟩
          exact ⟨e x,by simp⟩
      rwa [hrg]
    · intro x
      obtain ⟨t,rfl⟩ := (equiv F i).surjective x
      obtain ⟨z,rfl⟩ := mk_surjective F i t
      rw [period_equiv,period_mk,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
        ← he,e.symm_apply_apply]
      exact (diagram_iff F standard i r g).mp h z
  · rintro ⟨ψ,hfg,h⟩
    refine ⟨ψ.comp e.toAddMonoidHom,?_,(diagram_iff F standard i r _).mpr ?_⟩
    · have hrg : (ψ.comp e.toAddMonoidHom).range = ψ.range := by
        ext y
        constructor
        · rintro ⟨x,rfl⟩
          exact ⟨e x,rfl⟩
        · rintro ⟨x,rfl⟩
          exact ⟨e.symm x,by simp⟩
      rwa [hrg]
    · intro z
      change selected F i r (ψ (e (quotientEquiv F standard i (mk F i z)))) = _
      rw [he,h,period_equiv,period_mk]

variable {W : Type} [AddCommGroup W]
    (p : Additive Fˣ →ₗ[ℤ] Additive Fˣ →ₗ[ℤ] W)

def skewComparison : Prop :=
  ∃ g : ↥(packet F p i).δ.ker →+ E, g.range.FG ∧
    ∀ x, selected F i r (g x) = ((i+1).factorial:ℝ) • (packet F p i).π x.val

theorem comparison_of_skew (hs : ∀ x y, p x y + p y x = 0)
    (h : skewComparison F i r p) : ComparisonExists F standard i r := by
  obtain ⟨g,hg,hc⟩ := h
  obtain ⟨ψ,hψ,hfg,_⟩ := from_skew F p i g (selected F i r) hc hs
  exact (comparison_primitive_iff F i r).mpr ⟨ψ,hfg hg,hψ⟩

theorem comparison_of_modified
    (hm : ∀ x : Fˣ, p (Additive.ofMul (-x)) (Additive.ofMul x) = 0)
    (h : skewComparison F i r p) : ComparisonExists F standard i r :=
  comparison_of_skew F i r p (ZagierWedgeCheck.skew_of_modified F p hm) h

variable [NumberField F] (A : ℕ → Type) [∀ n, AddCommGroup (A n)]
    (ρ : ∀ j, A (j+2) →+ target F j)

/-- Alternative comparison convention. The conclusion is expressed
on the ordinary integral quotient, for the same rational regulator. -/
theorem zagier_of_skew
    (hs : ∀ x y, p x y + p y x = 0)
    (hb : ∀ j, IntegralBorel F j (ρ j))
    (hc : ∀ j, skewComparison F j (rationalRegulator F j (ρ j)) p) :
    NumberFieldAudit.Zagier F A ρ :=
  source_zagier F A ρ hb fun j => comparison_of_skew F j _ p hs (hc j)

end BBDR.Published
#print axioms BBDR.Published.comparison_primitive_iff
#print axioms BBDR.Published.comparison_of_skew
#print axioms BBDR.Published.comparison_of_modified
#print axioms BBDR.Published.zagier_of_skew
