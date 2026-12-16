import CenterError

/-! Realize the additive dual of a finite residue ring as a module, so
the three-factor inequality applies to the actual shifted characters. -/
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 1600000

namespace ArithmeticLocalization.Frequency
variable {R : Type*} [CommRing R]

local instance shifts : Module R (Additive (AddChar R ℂ)) where
  smul r x := Additive.ofMul (x.toMul.mulShift r)
  one_smul x := congrArg Additive.ofMul (AddChar.mulShift_one x.toMul)
  mul_smul r s x := by
    change Additive.ofMul (x.toMul.mulShift (r*s)) =
      Additive.ofMul ((x.toMul.mulShift s).mulShift r)
    rw [AddChar.mulShift_mulShift, mul_comm r]
  smul_zero r := by
    change Additive.ofMul ((1 : AddChar R ℂ).mulShift r) = Additive.ofMul 1
    rfl
  smul_add r x y := by
    change Additive.ofMul ((x.toMul * y.toMul).mulShift r) =
      Additive.ofMul (x.toMul.mulShift r * y.toMul.mulShift r)
    rfl
  add_smul r s x := congrArg Additive.ofMul (AddChar.mulShift_mul x.toMul r s).symm
  zero_smul x := congrArg Additive.ofMul (AddChar.mulShift_zero x.toMul)

def project (s : Finset (AddChar R ℂ)) (a : R) :=
  s.image (fun θ => θ.mulShift a)

def triple (s : Finset (AddChar R ℂ)) (a b c : R) (u v w : AddChar R ℂ → ℂ) :=
  ∑ θ ∈ s, u (θ.mulShift a) * v (θ.mulShift b) * w (θ.mulShift c)

def input (s : Finset (AddChar R ℂ)) (a : R) (u u₀ : AddChar R ℂ → ℂ) (A D : ℝ) :=
  (∑ θ ∈ project s a, ‖u₀ θ‖^2) ≤ A^2 ∧
  (∑ θ ∈ project s a, ‖u θ - u₀ θ‖^2) ≤ D^2

private theorem estimate {s : Finset (AddChar R ℂ)} {a : R} {u u₀ : AddChar R ℂ → ℂ}
    {A D : ℝ} (h : input s a u u₀ A D) :
    Centers.Estimate (s.image Additive.ofMul) a (u ∘ Additive.toMul)
      (u₀ ∘ Additive.toMul) A D := by
  have he : (s.image Additive.ofMul).image (a • ·) = (project s a).image Additive.ofMul := by
    rw [image_image, project, image_image]
    rfl
  constructor
  · rw [Centers.energy, he, sum_image Additive.ofMul.injective.injOn]
    exact h.1
  · rw [Centers.energy, he, sum_image Additive.ofMul.injective.injOn]
    exact h.2

private theorem triple_eq (s : Finset (AddChar R ℂ)) (a b c : R)
    (u v w : AddChar R ℂ → ℂ) :
    triple s a b c u v w = ∑ x ∈ s.image Additive.ofMul,
      Centers.term a b c (u ∘ Additive.toMul) (v ∘ Additive.toMul) (w ∘ Additive.toMul) x := by
  rw [sum_image Additive.ofMul.injective.injOn]
  rfl

theorem replace {s : Finset (AddChar R ℂ)} {a b c : R} {u v w u₀ v₀ w₀ : AddChar R ℂ → ℂ}
    {A D : ℝ} (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (hd : 0 ≤ D) (h : D ≤ A) (hu : input s a u u₀ A D)
    (hv : input s b v v₀ A D) (hw : input s c w w₀ A D) :
    ‖triple s a b c u v w - triple s a b c u₀ v₀ w₀‖ ≤ 7 * A^2 * D := by
  rw [triple_eq, triple_eq]
  exact Centers.replacement hab hac hbc hd h (estimate hu) (estimate hv) (estimate hw)

end ArithmeticLocalization.Frequency
#print axioms ArithmeticLocalization.Frequency.replace
