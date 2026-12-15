import Mathlib

/-!
# Logarithmic correction terms before the inversion quotient

This is the contraction argument of de Jeu, Remark 5.2. A symbol in
weight j+1 belongs to M j. The first differential in weight two has
target V tensor M 0, with both logarithmic factors retained separately.
Every lower flat period used below is assumed to be a rational linear
functional on its own symbol space. In application M 0 is the rational
multiplicative group and the weight-one functional reads minus log norm.

The argument does not construct the symbol complexes or their regulator.
The vanishing applies to cycles before passing to the exterior boundary.
-/
noncomputable section
open scoped TensorProduct
namespace ZagierPrequotient
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 3400

structure Tower (X : Type) where
  V : Type
  [addV : AddCommGroup V]
  [modV : Module ℚ V]
  M : ℕ → Type
  [addM : ∀ j, AddCommGroup (M j)]
  [modM : ∀ j, Module ℚ (M j)]
  p : X → V
  symbol : ∀ j, X → M j
  d : ∀ j, M (j+1) →ₗ[ℚ] V ⊗[ℚ] M j
  cut : ∀ j x, d j (symbol (j+1) x) = p x ⊗ₜ[ℚ] symbol j x

attribute [instance] Tower.addV Tower.modV Tower.addM Tower.modM

namespace Tower
variable {X : Type} (T : Tower X) (l : T.V →ₗ[ℚ] ℝ)

def lower (b : ℕ) (P : T.M b →ₗ[ℚ] ℝ) : ∀ k, T.M (b+k) →ₗ[ℚ] ℝ
  | 0 => P
  | k+1 => (LinearMap.mul' ℚ ℝ).comp
      ((TensorProduct.map l (lower b P k)).comp (T.d (b+k)))

theorem lower_symbol (b : ℕ) (P : T.M b →ₗ[ℚ] ℝ) (k : ℕ) (x : X) :
    T.lower l b P k (T.symbol (b+k) x) = l (T.p x) ^ k * P (T.symbol b x) := by
  induction k with
  | zero => simp [lower]
  | succ k ih =>
    have he := congrArg ((LinearMap.mul' ℚ ℝ).comp (TensorProduct.map l (T.lower l b P k)))
      (T.cut (b+k) x)
    rw [LinearMap.comp_apply,LinearMap.comp_apply,TensorProduct.map_tmul,
      LinearMap.mul'_apply,ih,← mul_assoc,← pow_succ'] at he
    exact he

/-- H¹ condition in weight n+2 for a formal rational combination. -/
def Cycle (n : ℕ) (z : X →₀ ℚ) : Prop :=
  T.d n (∑ x ∈ z.support, z x • T.symbol (n+1) x) = 0

theorem positive (b k : ℕ) (P : T.M b →ₗ[ℚ] ℝ) (z : X →₀ ℚ)
    (hz : T.Cycle (b+k) z) :
    (∑ x ∈ z.support, z x • (l (T.p x) ^ (k+1) * P (T.symbol b x))) = 0 := by
  have he : T.lower l b P (k+1)
      (∑ x ∈ z.support, z x • T.symbol (b+(k+1)) x) = 0 := by
    let f := (LinearMap.mul' ℚ ℝ).comp (TensorProduct.map l (T.lower l b P k))
    exact (congrArg f hz).trans f.map_zero
  simpa only [map_sum,map_smul,lower_symbol] using he

theorem vanish (n d : ℕ) (hd : 0 < d) (hn : d ≤ n+1)
    (P : T.M (n+1-d) →ₗ[ℚ] ℝ) (z : X →₀ ℚ) (hz : T.Cycle n z) :
    (∑ x ∈ z.support, z x • (l (T.p x) ^ d * P (T.symbol (n+1-d) x))) = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  exact T.positive l _ k P z (by rwa [show n+1-(k+1)+k = n by omega])

theorem corrections (n : ℕ) (c : ℕ → ℝ) (P : ∀ j, T.M j →ₗ[ℚ] ℝ)
    (z : X →₀ ℚ) (hz : T.Cycle n z) :
    (∑ x ∈ z.support, z x •
      (∑ k ∈ Finset.range (n+1), c (k+1) *
        (l (T.p x) ^ (k+1) * P (n-k) (T.symbol (n-k) x)))) = 0 := by
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k hk => ?_
  have he := T.positive l (n-k) k (P (n-k)) z
    (by rwa [Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hk))])
  simp only [← Rat.cast_smul_eq_qsmul ℝ,smul_eq_mul] at he ⊢
  have ha := congrArg (c (k+1) * ·) he
  dsimp only at ha
  rw [Finset.mul_sum,mul_zero] at ha
  exact Eq.trans (Finset.sum_congr rfl (fun x _ => mul_left_comm _ (c (k+1)) _)) ha


/-- Apply the contraction when a candidate period differs from the top
flat functional by a triangular combination. The expansion is a hypothesis
on the generators used in z, with no hypothesis on the summed values. -/
theorem same_on_cycles (n : ℕ) (c : ℕ → ℝ) (P : ∀ j, T.M j →ₗ[ℚ] ℝ)
    (z : X →₀ ℚ) (hz : T.Cycle n z) (Q : X → ℝ)
    (hexp : ∀ x ∈ z.support, Q x = P (n+1) (T.symbol (n+1) x) +
       ∑ k ∈ Finset.range (n+1), c (k+1) *
         (l (T.p x) ^ (k+1) * P (n-k) (T.symbol (n-k) x))) :
    (∑ x ∈ z.support, z x • Q x) = P (n+1) (∑ x ∈ z.support, z x • T.symbol (n+1) x) := by
  rw [Finset.sum_congr rfl (fun x hx => congrArg (z x • ·) (hexp x hx))]
  simp only [smul_add,Finset.sum_add_distrib,map_sum,map_smul,T.corrections l n c P z hz,
    add_zero]

/-- At weight three the term of order one already detects a noncycle
if the two logarithmic evaluations on the symbol are nonzero. -/
theorem excluded (P : T.M 0 →ₗ[ℚ] ℝ) (a : X)
    (hl : l (T.p a) ≠ 0) (hp : P (T.symbol 0 a) ≠ 0) :
    ¬ T.Cycle 1 (Finsupp.single a 1) := by
  intro h
  have ht := T.positive l 0 1 P (Finsupp.single a 1) h
  have he : l (T.p a) ^ 2 * P (T.symbol 0 a) = 0 := by
    simpa [Finsupp.support_single_ne_zero] using ht
  exact mul_ne_zero (pow_ne_zero 2 hl) hp he

end Tower

end ZagierPrequotient
#print axioms ZagierPrequotient.Tower.positive
#print axioms ZagierPrequotient.Tower.vanish
#print axioms ZagierPrequotient.Tower.corrections
#print axioms ZagierPrequotient.Tower.same_on_cycles

