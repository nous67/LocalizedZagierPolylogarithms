import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finite.Prod
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Tauto

/-!
# Generic ratios for the decomposition in KRS I, Proposition 7.5

The denominator tuple may have repeated entries. Equality of slopes
is unavoidable when the two edges agree up to reversing orientation.
All other collisions lie in finitely many proper linear kernels.
-/

noncomputable section
open scoped Classical
namespace SourceRatios

variable {ι F : Type*} [Field F]

def difference (i j : ι) : Module.Dual F (ι → F) :=
  LinearMap.proj (R:=F) (φ:=fun _ => F) i - LinearMap.proj (R:=F) (φ:=fun _ => F) j

def slope (y : ι → F) (i j : ι) : Module.Dual F (ι → F) :=
  (y i - y j)⁻¹ • difference i j

theorem slope_apply (y x : ι → F) (i j : ι) :
    slope y i j x = (x i - x j) / (y i - y j) := by
  change (y i - y j)⁻¹ * (x i - x j) = _
  rw [div_eq_mul_inv,mul_comm]

theorem reverse (y x : ι → F) (i j : ι) :
    (x j - x i) / (y j - y i) = (x i - x j) / (y i - y j) := by
  rw [← neg_sub (x i) (x j),← neg_sub (y i) (y j),neg_div_neg_eq]

private theorem separates (y : ι → F) (i j k l : ι) (hij : y i ≠ y j) (_hkl : y k ≠ y l)
    (h : ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k))) :
    ∃ x : ι → F, (slope y i j - slope y k l) x ≠ 0 := by
  have hn : i ≠ j := fun e => hij (congrArg y e)
  have h₀ : y i - y j ≠ 0 := sub_ne_zero.mpr hij
  have hex : (i ≠ k ∧ i ≠ l) ∨ (j ≠ k ∧ j ≠ l) := by
    by_contra he
    have ha : i = k ∨ i = l := by tauto
    have hb : j = k ∨ j = l := by tauto
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · exact hn (ha.trans hb.symm)
    · exact h (.inl ⟨ha,hb⟩)
    · exact h (.inr ⟨ha,hb⟩)
    · exact hn (ha.trans hb.symm)
  rcases hex with ⟨hk,hl⟩ | ⟨hk,hl⟩
  · refine ⟨fun z => if z = i then 1 else 0,?_⟩
    simp [slope_apply,hn.symm,hk.symm,hl.symm,h₀]
  · refine ⟨fun z => if z = j then 1 else 0,?_⟩
    simp [slope_apply,hn,hk.symm,hl.symm,h₀]

variable [Finite ι] [Infinite F]

theorem generic (y : ι → F) :
    ∃ x : ι → F, Function.Injective x ∧
      ∀ i j k l : ι, y i ≠ y j → y k ≠ y l →
        (x i - x j) / (y i - y j) = (x k - x l) / (y k - y l) →
        (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  let D := {p : ι × ι // p.1 ≠ p.2}
  let S := {p : (ι × ι) × (ι × ι) //
    y p.1.1 ≠ y p.1.2 ∧ y p.2.1 ≠ y p.2.2 ∧
      ¬ ((p.1.1 = p.2.1 ∧ p.1.2 = p.2.2) ∨ (p.1.1 = p.2.2 ∧ p.1.2 = p.2.1))}
  let test : D ⊕ S → Module.Dual F (ι → F) :=
    Sum.elim (fun p => difference p.val.1 p.val.2)
      (fun p => slope y p.val.1.1 p.val.1.2 - slope y p.val.2.1 p.val.2.2)
  have ht : ∀ a, ∃ x, test a x ≠ 0 := by
    rintro (⟨⟨i,j⟩,h⟩|⟨⟨⟨i,j⟩,k,l⟩,h₁,h₂,h₃⟩)
    · refine ⟨fun z => if z = i then 1 else 0,?_⟩
      change i ≠ j at h
      change (if i = i then (1:F) else 0) - (if j = i then 1 else 0) ≠ 0
      simp [h.symm]
    · exact separates y i j k l h₁ h₂ h₃
  obtain ⟨x,hx⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists test ht
  refine ⟨x,?_,?_⟩
  · intro i j he
    by_contra hn
    exact hx (.inl ⟨(i,j),hn⟩) (show x i - x j = 0 from sub_eq_zero.mpr he)
  · intro i j k l h₁ h₂ he
    by_contra hn
    apply hx (.inr ⟨((i,j),k,l),h₁,h₂,hn⟩)
    change (slope y i j - slope y k l) x = 0
    rw [LinearMap.sub_apply,slope_apply,slope_apply,he,sub_self]

end SourceRatios
#print axioms SourceRatios.reverse
#print axioms SourceRatios.generic
