import Mathlib

/-!
# Detecting constants by iterated valuations

L is the direct sum of the graded pieces, V its algebraic dual.
cut x u contracts the second factor of the antisymmetric cobracket of x.
The file proves the two inductions, under hypotheses displayed below.
-/
namespace RelativeDetection

variable {L A : Type*} [AddCommGroup L] [Module ℚ L]
local notation "V" => Module.Dual ℚ L

structure Data (L A : Type*) [AddCommGroup L] [Module ℚ L] where
  C : Submodule ℚ L
  W : ℕ → Submodule ℚ L
  bottom : W 0 = ⊥
  exhaustive : ∀ y, ∃ n, y ∈ W n
  cut : L →ₗ[ℚ] (Module.Dual ℚ L →ₗ[ℚ] L)
  ord : A → Module.Dual ℚ L
  lower : ∀ n y, y ∈ W (n+1) → ∀ u, cut y u ∈ W n
  skew : ∀ y (u v : Module.Dual ℚ L), u (cut y v) = -v (cut y u)
  constant : ∀ y, y ∈ C → (∀ a, ord a y = 0) ∧ (∀ u, cut y u ∈ C)
  -- Contraction of co-Jacobi when the cut against the valuation is zero.
  jacobi : ∀ y a, cut y (ord a) = 0 → ∀ u, ∃ v, cut (cut y u) (ord a) = cut y v
  -- On each image Sp_a vanishes, whereas it is the identity on constants.
  separated : ∀ y a, cut y (ord a) ∈ C → cut y (ord a) = 0
  -- Two constant tensor legs, followed by subtraction of specialization.
  rigidity : ∀ y, (∀ a, ord a y = 0) → (∀ u, cut y u ∈ C) → y ∈ C

namespace Data
variable (D : Data L A)

def step (a : A) : L →ₗ[ℚ] L where
  toFun y := D.cut y (D.ord a)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- If the first projection and every valuation contraction vanish, the
element is constant. The second induction runs on the weight of a slice. -/
theorem joint (n : ℕ) (y : L) (hy : y ∈ D.W n)
    (hord : ∀ a, D.ord a y = 0) (hcut : ∀ a, D.cut y (D.ord a) = 0) :
    y ∈ D.C := by
  induction n generalizing y with
  | zero =>
    rw [D.bottom, Submodule.mem_bot] at hy
    rw [hy]
    exact D.C.zero_mem
  | succ n ih =>
    apply D.rigidity y hord
    have slices (m : ℕ) (u : V) (hu : D.cut y u ∈ D.W m) : D.cut y u ∈ D.C := by
      induction m generalizing u with
      | zero =>
        rw [D.bottom, Submodule.mem_bot] at hu
        rw [hu]
        exact D.C.zero_mem
      | succ m inner =>
        apply ih _ (D.lower n y hy u)
        · intro a
          rw [D.skew, hcut, map_zero, neg_zero]
        · intro a
          apply D.separated
          obtain ⟨v,hv⟩ := D.jacobi y a (hcut a) u
          rw [hv]
          exact inner v (hv ▸ D.lower m _ hu (D.ord a))
    exact fun u => slices n u (D.lower n y hy u)

/-- The first letter of the list is the first contraction performed. -/
def iterate : List A → L → L
  | [], y => y
  | a :: t, y => iterate t (D.step a y)

theorem detection (y : L) :
    y ∈ D.C ↔ ∀ (t : List A) (a : A), D.ord a (D.iterate t y) = 0 := by
  constructor
  · intro hy t
    induction t generalizing y with
    | nil => exact (D.constant y hy).1
    | cons a t ih => exact ih _ ((D.constant y hy).2 (D.ord a))
  · obtain ⟨n,hn⟩ := D.exhaustive y
    induction n generalizing y with
    | zero =>
      rw [D.bottom, Submodule.mem_bot] at hn
      rw [hn]
      exact fun _ => D.C.zero_mem
    | succ n ih =>
      intro hz
      apply D.joint (n+1) y hn (hz [])
      intro a
      apply D.separated
      apply ih _ (D.lower n y hn (D.ord a))
      exact fun t => hz (a :: t)

end Data
end RelativeDetection
#print axioms RelativeDetection.Data.detection
