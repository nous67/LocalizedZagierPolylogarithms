import Mathlib

/-!
# Triangular changes of coordinates on finitely many blocks

A strictly lower triangular endomorphism annihilates one more initial
block at each iteration. The individual blocks can be infinite-dimensional.
An injective linear realization can therefore be corrected on any given
family of vectors by composing it with the inverse change of coordinates.
-/
noncomputable section
namespace GoncharovTriangular

variable {n : ℕ} {M : Fin n → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module ℝ (M i)]
    (T : Module.End ℝ (∀ i, M i))

def Strict : Prop := ∀ i x, (∀ j < i, x j = 0) → (T x) i = 0

variable (hT : Strict T)

include hT in
theorem initial (k : ℕ) (x : ∀ i, M i) (i : Fin n) (hi : i.val < k) :
    ((T ^ k) x) i = 0 := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply]
    exact hT i _ (fun j hj => ih j (lt_of_lt_of_le (Fin.lt_def.mp hj) (Nat.le_of_lt_succ hi)))

include hT in
theorem pow_zero : T ^ n = 0 := by
  exact LinearMap.ext fun x => funext fun i => initial T hT n x i i.isLt

include hT in
theorem bijective : Function.Bijective (1 + T : Module.End ℝ (∀ i, M i)) := by
  have h : IsNilpotent T := ⟨n,pow_zero T hT⟩
  exact (Module.End.isUnit_iff _).mp h.isUnit_one_add

def change : (∀ i, M i) ≃ₗ[ℝ] (∀ i, M i) :=
  LinearEquiv.ofBijective (1 + T) (bijective T hT)

@[simp] theorem change_apply (x : ∀ i, M i) : change T hT x = x + T x := rfl

@[simp] theorem recover (x : ∀ i, M i) : (change T hT).symm (x + T x) = x :=
  (change T hT).symm_apply_apply x

theorem inverse (y : ∀ i, M i) :
    (change T hT).symm y + T ((change T hT).symm y) = y :=
  (change T hT).apply_symm_apply y

variable {X : Type*} [AddCommGroup X] [Module ℝ X] (A : X →ₗ[ℝ] (∀ i, M i))

def correct : X →ₗ[ℝ] (∀ i, M i) :=
  (change T hT).symm.toLinearMap.comp A

theorem correct_injective (hA : Function.Injective A) : Function.Injective (correct T hT A) :=
  (change T hT).symm.injective.comp hA

theorem correct_apply (x : X) (y : ∀ i, M i) (h : A x = (1 + T) y) :
    correct T hT A x = y := by
  change (change T hT).symm (A x) = y
  rw [h]
  exact recover T hT y

include hT in
theorem coordinates {Y : Type*} (hA : Function.Injective A)
    (g : Y → X) (f : Y → ∀ i, M i) (h : ∀ y, A (g y) = (1 + T) (f y)) :
    ∃ B : X →ₗ[ℝ] (∀ i, M i), Function.Injective B ∧ ∀ y, B (g y) = f y :=
  ⟨correct T hT A,correct_injective T hT A hA,fun y => correct_apply T hT A _ _ (h y)⟩

end GoncharovTriangular
#print axioms GoncharovTriangular.pow_zero
#print axioms GoncharovTriangular.change
#print axioms GoncharovTriangular.recover
#print axioms GoncharovTriangular.inverse
#print axioms GoncharovTriangular.coordinates
