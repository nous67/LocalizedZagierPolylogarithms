import Descent
import OAI.NumberTheory.Transcendence.MixedTate.KTheory.ConstructionComplete
import OAI.NumberTheory.Transcendence.MixedTate.KTheory.BorelBound
import OAI.NumberTheory.Transcendence.MixedTate.KTheory.StableKunneth

/-!
# Rational upper bounds, with the model and all its inputs discharged

Only the part of the OpenAI assembly used for the rank bound is imported.
The degree in GroupQ is a homological degree. The weight in WeightSpace
starts at two, just as in BBDR.Published.source_zagier.
-/

noncomputable section
namespace ZagierRank
open NumberField NumberField.InfinitePlace Module
open OAI.NumberTheory.Transcendence.MixedTate.KTheory
open Stable
open scoped Classical

def model : ExactKModel := Classical.choice HasExactKModel.assemblyStep
theorem additivity : StageAdditivity := StageAdditivity.assemblyStep BarGen.assemblyStep
theorem stability : StableIso := StableIso.assemblyStep additivity
theorem bound : BorelBound := BorelBound.assemblyStep additivity

variable (F : Type) [Field F] [NumberField F]

theorem any_field (m : ℕ) (hm : 2 ≤ m) :
    Module.Finite ℚ (GroupQ model F m) ∧
    finrank ℚ (GroupQ model F m) ≤ if Even m then 0 else finrank ℚ F :=
  degree_bound model F stability bound hm

theorem even_vanish (m : ℕ) (hm : 2 ≤ m) (he : Even m) :
    Subsingleton (GroupQ model F m) := by
  obtain ⟨hf,hd⟩ := any_field F m hm
  rw [ite_eq_left he] at hd
  exact Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero hd : finrank ℚ (GroupQ model F m) = 0)

abbrev WeightSpace (i : ℕ) := GroupQ model F (2 * i + 3)
abbrev Places (i : ℕ) := {v : InfinitePlace F // Even (i+2) → v.IsComplex}

theorem upper [IsTotallyComplex F] (i : ℕ) :
    Module.Finite ℚ (WeightSpace F i) ∧
    finrank ℚ (WeightSpace F i) ≤ Fintype.card (Places F i) := by
  obtain ⟨hf,hd⟩ := model.borel F stability bound (2*i+3) (by omega)
  have odd : ¬ Even (2*i+3) := by rw [Nat.even_iff]; omega
  rw [ite_eq_right odd] at hd
  have hc : Fintype.card (Places F i) = Fintype.card (InfinitePlace F) :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv fun v _ => IsTotallyComplex.isComplex v)
  rw [hc]
  exact ⟨hf,hd⟩

theorem upper_real [IsTotallyReal F] (i : ℕ) (hi : Odd (i+2)) :
    Module.Finite ℚ (WeightSpace F i) ∧
    finrank ℚ (WeightSpace F i) ≤ Fintype.card (Places F i) := by
  obtain ⟨hf,hd⟩ := any_field F (2*i+3) (by omega)
  have odd : ¬ Even (2*i+3) := by rw [Nat.even_iff]; omega
  rw [ite_eq_right odd] at hd
  have hc : Fintype.card (Places F i) = Fintype.card (InfinitePlace F) :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ h => ((Nat.not_even_iff_odd.mpr hi) h).elim)
  have he : Fintype.card (Places F i) = finrank ℚ F := by
    rw [hc,card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyReal.finrank F,
      IsTotallyReal.nrComplexPlaces_eq_zero, Nat.add_zero]
  exact ⟨hf,hd.trans he.ge⟩

/-- The only bridge needed to transfer the degree-three bound to a rational
symbol space B is a surjective map. Its construction remains a separate problem. -/
theorem degree_three_quotient [IsTotallyComplex F] {B : Type} [AddCommGroup B] [Module ℚ B]
    (f : WeightSpace F 0 →ₗ[ℚ] B) (hs : Function.Surjective f) :
    Module.Finite ℚ B ∧ finrank ℚ B ≤ Fintype.card (Places F 0) := by
  obtain ⟨hf,hd⟩ := upper F 0
  exact ⟨Module.Finite.of_surjective f hs,(LinearMap.finrank_le_finrank_of_surjective hs).trans hd⟩

end ZagierRank
#print axioms ZagierRank.any_field
#print axioms ZagierRank.even_vanish
#print axioms ZagierRank.upper
#print axioms ZagierRank.upper_real
#print axioms ZagierRank.degree_three_quotient
