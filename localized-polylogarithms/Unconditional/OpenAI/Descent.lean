import OAI.NumberTheory.Transcendence.MixedTate.KTheory.RingsRegular
import OAI.NumberTheory.Transcendence.MixedTate.KTheory.StableWeight
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Descent of the OpenAI rank bound to arbitrary number fields

Base change to F(i) is injective for the exact-category model by transfer.
In odd degrees this proves the sharp upper bound for totally real and totally
imaginary fields. For mixed signature the conclusion here is only [F:ℚ].
The rational groups in this file are the OpenAI model, without comparison
to an integral K-group.
-/
noncomputable section
namespace ZagierRank
open NumberField NumberField.InfinitePlace Module
open OAI.NumberTheory.Transcendence.MixedTate.KTheory
open Stable

variable (M : ExactKModel) (F : Type) [Field F] [NumberField F]

abbrev GroupQ (m : ℕ) := (M.ring.obj F).H (-(m : ℤ))

theorem extension_bound (L : Type) [Field L] [NumberField L] [Algebra F L]
    [IsTotallyComplex L] (s : StableIso) (b : BorelBound) {m : ℕ} (hm : 2 ≤ m) :
    Module.Finite ℚ (GroupQ M F m) ∧
    finrank ℚ (GroupQ M F m) ≤ if Even m then 0 else Fintype.card (InfinitePlace L) := by
  obtain ⟨hf,hl⟩ := M.borel L s b m hm
  have := hf
  let f : GroupQ M F m →ₗ[ℚ] GroupQ M L m :=
    (M.invariant (-(m : ℤ))).bc (algebraMap F L)
  have h : Function.Injective f :=
    (M.invariant (-(m : ℤ))).injective_bc F L (algebraMap F L).injective
  exact ⟨Module.Finite.of_injective f h, (LinearMap.finrank_le_finrank_of_injective h).trans hl⟩

theorem totally_complex_of_sqrt {E : Type} [Field E] (x : E) (hx : x ^ 2 = -1) :
    IsTotallyComplex E where
  isComplex v := not_isReal_iff_isComplex.mp fun hv => by
    have h := congrArg (v.embedding_of_isReal hv) hx
    rw [map_pow, map_neg, map_one] at h
    have h' := sq_nonneg (v.embedding_of_isReal hv x)
    rw [h] at h'
    exact (not_le.mpr (neg_one_lt_zero : (-1 : ℝ) < 0)) h'

/-- Adjoining a square root of -1 only when needed avoids a split algebra. -/
theorem degree_bound (s : StableIso) (b : BorelBound) {m : ℕ} (hm : 2 ≤ m) :
    Module.Finite ℚ (GroupQ M F m) ∧
    finrank ℚ (GroupQ M F m) ≤ if Even m then 0 else finrank ℚ F := by
  by_cases h : IsSquare (-1 : F)
  · obtain ⟨x,hx⟩ := h
    have := totally_complex_of_sqrt x (by rw [sq,hx])
    obtain ⟨hf,hl⟩ := M.borel F s b m hm
    refine ⟨hf,hl.trans ?_⟩
    split
    · exact le_rfl
    · rw [card_eq_nrRealPlaces_add_nrComplexPlaces, ← card_add_two_mul_card_eq_rank]
      omega
  · have : Fact (¬ IsSquare (-1 : F)) := ⟨h⟩
    let L := QuadraticAlgebra F (-1) 0
    have : NumberField L := NumberField.of_module_finite F L
    have hi : (QuadraticAlgebra.omega : L) ^ 2 = -1 := by
      rw [QuadraticAlgebra.omega_pow_two_eq_add, zero_smul, add_zero, neg_smul, one_smul]
    have := totally_complex_of_sqrt _ hi
    have hd : finrank ℚ L = finrank ℚ F * 2 := by
      rw [← Module.finrank_mul_finrank ℚ F L, QuadraticAlgebra.finrank_eq_two]
    have hc : Fintype.card (InfinitePlace L) = finrank ℚ F := by
      rw [card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.nrRealPlaces_eq_zero]
      rw [IsTotallyComplex.finrank L] at hd
      omega
    simpa only [hc] using extension_bound M F L s b hm

end ZagierRank
#print axioms ZagierRank.degree_bound
