import Mathlib

/-!
# Conditional marginal bounds survive the pairing of factors

X is the elementary tuple, Y the tuple of pair products, A the frozen
elementary tuple, and B the frozen pair products. The square need only
commute. The signed measure may contain both a test and a scaling factor.
-/
open Finset
noncomputable section
namespace PairTransfer

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A]
  [DecidableEq A] [DecidableEq Y] [DecidableEq B]

def mass {U V : Type*} [Fintype U] [DecidableEq V] (p : U → V)
    (μ : U → ℝ) (v : V) := ∑ u : U, if p u = v then μ u else 0

theorem compose (p : X → A) (g : A → B) (μ : X → ℝ) (b : B) :
    mass g (mass p μ) b = mass (g ∘ p) μ b := by
  unfold mass
  simp_rw [Finset.ite_sum_zero]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (p x)]
  · simp
  · intro a _ h
    simp [Ne.symm h]
  · simp

theorem disintegrate (pair : X → Y) (freeze : X → A)
    (pairs : A → B) (frozen : Y → B)
    (h : ∀ x, frozen (pair x) = pairs (freeze x)) (μ : X → ℝ) (b : B) :
    mass frozen (mass pair μ) b =
      ∑ a ∈ univ.filter (fun a => pairs a = b), mass freeze μ a := by
  rw [compose, show frozen ∘ pair = pairs ∘ freeze from funext h, ← compose]
  simp [mass, Finset.sum_filter]

theorem push_error (pair : X → Y) (freeze : X → A)
    (pairs : A → B) (frozen : Y → B)
    (h : ∀ x, frozen (pair x) = pairs (freeze x))
    (μ ν : X → ℝ) (H : B → ℝ) (ε : ℝ)
    (he : ∀ a, |mass freeze ν a - H (pairs a) * mass freeze μ a| ≤
      ε * mass freeze μ a) (b : B) :
    |mass frozen (mass pair ν) b - H b * mass frozen (mass pair μ) b| ≤
      ε * mass frozen (mass pair μ) b := by
  rw [disintegrate pair freeze pairs frozen h ν, disintegrate pair freeze pairs frozen h μ,
      mul_sum, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha => ?_)
  have h' := he a
  rwa [(mem_filter.mp ha).2] at h'

/-- No factor depending on the reciprocal of the smallest atom occurs. -/
theorem conditional (pair : X → Y) (freeze : X → A)
    (pairs : A → B) (frozen : Y → B)
    (h : ∀ x, frozen (pair x) = pairs (freeze x))
    (μ ν : X → ℝ) (H : B → ℝ) (ε : ℝ)
    (hm : ∀ a, 0 < mass freeze μ a)
    (he : ∀ a, |mass freeze ν a / mass freeze μ a - H (pairs a)| ≤ ε)
    (b : B) (hb : 0 < mass frozen (mass pair μ) b) :
    |mass frozen (mass pair ν) b / mass frozen (mass pair μ) b - H b| ≤ ε := by
  have hw (a : A) :
      |mass freeze ν a - H (pairs a) * mass freeze μ a| ≤ ε * mass freeze μ a := by
    have h' := he a
    rwa [div_sub' (hm a).ne', mul_comm (mass freeze μ a) (H (pairs a)), abs_div, abs_of_pos (hm a), div_le_iff₀ (hm a)] at h'
  rw [div_sub' hb.ne', mul_comm (mass frozen (mass pair μ) b) (H b), abs_div, abs_of_pos hb, div_le_iff₀ hb]
  exact push_error pair freeze pairs frozen h μ ν H ε hw b

end PairTransfer
#print axioms PairTransfer.conditional
