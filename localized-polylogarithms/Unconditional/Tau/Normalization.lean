import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.Tactic

/-!
# The two normalizations of the higher regulator

Here n is the actual weight. The proposed volume V can be any real number.
No lattice, regulator comparison, or K-theoretic rank assumption is used.
-/

noncomputable section
namespace ZagierBridge
open NumberField NumberField.InfinitePlace Module
open scoped Classical

variable (F : Type) [Field F] [NumberField F]

abbrev Place (n : ℕ) := {v : InfinitePlace F // Even n → v.IsComplex}

def places (n : ℕ) := Fintype.card (Place F n)

theorem places_eq (n : ℕ) : places F n =
    (if Even n then 0 else nrRealPlaces F) + nrComplexPlaces F := by
  unfold places
  split
  · rename_i h
    rw [zero_add]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun p => by simp [h])
  · rename_i h
    rw [← card_eq_nrRealPlaces_add_nrComplexPlaces]
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ he => (h he).elim)

theorem places_le (n : ℕ) : places F n ≤ finrank ℚ F := by
  rw [places_eq, ← card_add_two_mul_card_eq_rank]
  split <;> omega

/-- This is the numeric equality in BBDR.Published.IntegralBorel. -/
def ZetaVolume (n : ℕ) (V : ℝ) : Prop :=
  ∃ q : ℚ, q ≠ 0 ∧
    dedekindZeta F n * (Real.sqrt |(discr F : ℝ)| : ℂ) =
      (((q : ℝ) * Real.pi ^ (n * (finrank ℚ F - places F n)) * V : ℝ) : ℂ)

/-- A Taylor coefficient in twist n-1, measured in untwisted real coordinates. -/
def CoefficientVolume (n : ℕ) (c V : ℝ) : Prop :=
  ∃ q : ℚ, q ≠ 0 ∧ c * Real.pi ^ ((n-1) * places F n) = (q : ℝ) * V

theorem cancel_powers {n d r : ℕ} (hn : 1 ≤ n) (hr : r ≤ d) :
    Real.pi ^ ((r : ℤ) - (d : ℤ) * n) *
      Real.pi ^ ((n-1) * r) * Real.pi ^ (n * (d-r)) = 1 := by
  rw [← zpow_natCast, ← zpow_add₀ Real.pi_ne_zero, ← zpow_natCast,
    ← zpow_add₀ Real.pi_ne_zero, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn,
    Nat.cast_sub hr, Nat.cast_one]
  ring_nf
  simp

theorem volume_iff_aux {n : ℕ} (hn : 2 ≤ n) (c V : ℝ)
    (hre : ((dedekindZeta F n).re : ℂ) = dedekindZeta F n)
    (h : ∃ q : ℚ, q ≠ 0 ∧ c = (q : ℝ) * Real.sqrt (|discr F| : ℤ) *
      Real.pi ^ ((places F n : ℤ) - (finrank ℚ F : ℤ) * n) *
      (dedekindZeta F n).re) :
    ZetaVolume F n V ↔ CoefficientVolume F n c V := by
  obtain ⟨q,hq,hc⟩ := h
  rw [Int.cast_abs] at hc
  let A := Real.pi ^ (n * (finrank ℚ F - places F n))
  have hA : A ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have e : c * Real.pi ^ ((n-1) * places F n) * A =
      (q : ℝ) * ((dedekindZeta F n).re * Real.sqrt |(discr F : ℝ)|) := by
    rw [hc]
    unfold A
    linear_combination (q : ℝ) * Real.sqrt |(discr F : ℝ)| * (dedekindZeta F n).re *
      cancel_powers (n := n) (by omega) (places_le F n)
  constructor
  · rintro ⟨a,ha,he⟩
    have er := congrArg Complex.re he
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at er
    refine ⟨q*a, mul_ne_zero hq ha, mul_right_cancel₀ hA ?_⟩
    rw [e, er, Rat.cast_mul]
    unfold A
    ring
  · rintro ⟨a,ha,he⟩
    refine ⟨a/q, div_ne_zero ha hq, ?_⟩
    rw [← hre, ← Complex.ofReal_mul, Complex.ofReal_inj, Rat.cast_div]
    apply mul_left_cancel₀ hq'
    rw [← e, he]
    unfold A
    field_simp

end ZagierBridge
#print axioms ZagierBridge.volume_iff_aux
