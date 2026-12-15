import MixingTransfer
import PrimitiveOrthogonality

/-!
# From multiplicative Fourier modes to primitive characters

The residue representatives used below are units at the original modulus.
Reduction to a primitive conductor preserves their values. We never identify
the two zero extensions on a class that is a nonunit at the original modulus.
-/
noncomputable section
open Finset NumberField UnitMixing PrimitiveOrthogonality
open scoped Classical

namespace ModeLift

variable {R : Type*} [CommRing R]

def hom (χ : Mode Rˣ) : Rˣ →* ℂ where
  toFun u := χ (Additive.ofMul u)
  map_one' := χ.map_zero_eq_one
  map_mul' u v := χ.map_add_eq_mul (Additive.ofMul u) (Additive.ofMul v)

def ofMode (χ : Mode Rˣ) : MulChar R ℂ :=
  MulChar.ofUnitHom (hom χ).toHomUnits

@[simp] theorem unit (χ : Mode Rˣ) (u : Rˣ) :
    ofMode χ u.val = χ (Additive.ofMul u) := by
  rw [ofMode, MulChar.ofUnitHom_coe]
  rfl

theorem principal (χ : Mode Rˣ) : ofMode χ = 1 ↔ χ = 0 := by
  rw [MulChar.eq_one_iff, AddChar.eq_zero_iff]
  simp only [unit]
  exact ⟨fun h x => h x.toMul, fun h u => h (Additive.ofMul u)⟩

variable {I J : Ideal R} {χ : Mode (R ⧸ I)ˣ} {ψ : MulChar (R ⧸ J) ℂ} {h : I ≤ J}

theorem inducing (hψ : Factors (ofMode χ) h ψ) (u : (R ⧸ I)ˣ) :
    χ (Additive.ofMul u) = ψ (Ideal.Quotient.factor h u.val) :=
  (unit χ u).symm.trans (hψ u)

theorem inducing_mk (hψ : Factors (ofMode χ) h ψ) (x : R)
    (u : (R ⧸ I)ˣ) (hu : u.val = Ideal.Quotient.mk I x) :
    χ (Additive.ofMul u) = ψ (Ideal.Quotient.mk J x) := by
  rw [inducing hψ, hu, Ideal.Quotient.factor_mk]

theorem nontrivial (hχ : χ ≠ 0) (hψ : Factors (ofMode χ) h ψ) : ψ ≠ 1 := by
  intro hp
  apply hχ
  refine (principal χ).mp (MulChar.eq_one_iff.mpr fun u => ?_)
  rw [hψ u, hp]
  exact MulChar.one_apply (u.isUnit.map _)

theorem conductor_top [Finite (R ⧸ I)] (hp : Primitive ψ) (hψ : Factors (ofMode χ) h ψ) :
    J = ⊤ ↔ χ = 0 := by
  constructor
  · intro ht
    letI : Subsingleton (R ⧸ J) := Ideal.Quotient.subsingleton_iff.mpr ht
    refine (principal χ).mp (MulChar.eq_one_iff.mpr fun u => ?_)
    rw [hψ u, Subsingleton.elim (Ideal.Quotient.factor h u.val) 1, map_one]
  · intro he
    by_contra hn
    obtain ⟨u,_,hu⟩ := hp ⊤ (lt_top_iff_ne_top.mpr hn)
    obtain ⟨v,rfl⟩ := reduce_surjective h u
    apply hu
    change ψ (Ideal.Quotient.factor h v.val) = 1
    rw [← hψ v, (principal χ).mpr he, MulChar.one_apply_coe]

theorem numberField_conductor (F : Type*) [Field F] [NumberField F]
    {M : Ideal (𝓞 F)} (hm : M ≠ ⊥) {ξ : Mode (𝓞 F ⧸ M)ˣ} (hξ : ξ ≠ 0) :
    ∃ (D : Ideal (𝓞 F)) (hd : M ≤ D) (η : MulChar (𝓞 F ⧸ D) ℂ),
      D ≠ ⊥ ∧ D ≠ ⊤ ∧ Ideal.absNorm D ≤ Ideal.absNorm M ∧
      Primitive η ∧ η ≠ 1 ∧ Factors (ofMode ξ) hd η := by
  have hn : Ideal.absNorm M ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hm
  letI : Finite (𝓞 F ⧸ M) := (Ideal.absNorm_ne_zero_iff M).mp hn
  obtain ⟨D,⟨hd,η,hη,hfac⟩,_⟩ :=
    PrimitiveOrthogonality.numberField_conductor F M hm (ofMode ξ)
  exact ⟨D,hd,η,ne_bot_of_le_ne_bot hm hd,mt (conductor_top hη hfac).mp hξ,
    Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Ideal.absNorm_dvd_absNorm_of_le hd),
    hη, nontrivial hξ hfac,hfac⟩

section Cells
variable {Ω C G : Type*} [Fintype Ω]

/-- Joint law of the sample and its deterministic residue. -/
def residueLaw (w : Ω → ℝ) (u : Ω → G) (x : Ω) (v : G) : ℝ :=
  if u x = v then w x else 0

theorem law [Fintype G] (w : Ω → ℝ) (u : Ω → G) (hw : ∀ x, 0 ≤ w x)
    (ht : ∑ x, w x ≤ 1) : MixingTransfer.Law (residueLaw w u) := by
  constructor
  · intro x v
    exact ite_nonneg (hw x) le_rfl
  · rw [sum_comm]
    simpa only [residueLaw, sum_ite_eq, mem_univ, if_true] using ht

theorem cell_coeff [CommGroup G] [Fintype G] (w : Ω → ℝ) (u : Ω → G)
    (k : Ω → C) (c : C) (ξ : Mode G) :
    coeff (MixingTransfer.cell (residueLaw w u) k c) ξ =
      ∑ x with k x = c, (w x : ℂ) * ξ (Additive.ofMul (u x)) := by
  simp only [coeff, MixingTransfer.cell, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (u x)]
  · simp only [residueLaw, if_true]
  · intro v _ hv
    simp only [residueLaw, if_neg (Ne.symm hv), Complex.ofReal_zero, zero_mul]
  · simp

variable [Fintype (R ⧸ I)ˣ]

/-- The coefficient is the original character sum on the selected cell. -/
theorem original (w : Ω → ℝ) (x : Ω → R) (u : Ω → (R ⧸ I)ˣ)
    (hu : ∀ a, (u a).val = Ideal.Quotient.mk I (x a)) (k : Ω → C) (c : C)
    (ξ : Mode (R ⧸ I)ˣ) :
    coeff (MixingTransfer.cell (residueLaw w u) k c) ξ =
      ∑ a with k a = c, (w a : ℂ) * ofMode ξ (Ideal.Quotient.mk I (x a)) := by
  rw [cell_coeff]
  refine sum_congr rfl fun a _ => ?_
  rw [← hu a, unit]

/-- The same coefficient can be tested with the primitive inducing character. -/
theorem induced (hψ : Factors (ofMode χ) h ψ) (w : Ω → ℝ) (x : Ω → R)
    (u : Ω → (R ⧸ I)ˣ) (hu : ∀ a, (u a).val = Ideal.Quotient.mk I (x a))
    (k : Ω → C) (c : C) :
    coeff (MixingTransfer.cell (residueLaw w u) k c) χ =
      ∑ a with k a = c, (w a : ℂ) * ψ (Ideal.Quotient.mk J (x a)) := by
  rw [cell_coeff]
  refine sum_congr rfl fun a _ => ?_
  rw [inducing_mk hψ _ _ (hu a)]

end Cells
end ModeLift
#print axioms ModeLift.principal
#print axioms ModeLift.inducing_mk
#print axioms ModeLift.conductor_top
#print axioms ModeLift.numberField_conductor

#print axioms ModeLift.law
#print axioms ModeLift.original
#print axioms ModeLift.induced
