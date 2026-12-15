import BernsteinCount
import BernsteinSmooth
import ProductTests

/-!
# A cube for the three free blocks

Each coordinate is clipped to a common interval before rescaling. A Bernstein
atom on the resulting cube is a product of three tests, with one factor per
occurrence in each group. The Lipschitz loss is uniform over the grid.
-/
noncomputable section
open Finset
open scoped Classical unitInterval
namespace JointCube

abbrev Block (ι : Type) (k : ℕ) := Option (Fin k) → ι → ℝ
abbrev Dim (ι : Type) (k l m : ℕ) :=
  (Option (Fin k) × ι) ⊕ (Option (Fin l) × ι) ⊕ (Option (Fin m) × ι)
abbrev Box (ι : Type) (k l m : ℕ) := Dim ι k l m → Set.Icc (0:ℝ) 1

def coord (R u : ℝ) : I :=
  ⟨max 0 (min 1 ((u / max 1 R + 1) / 2)),
    le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

variable {ι : Type} {k l m : ℕ}

def encode (R : ℝ) (x : Block ι k) (y : Block ι l) (z : Block ι m) : Box ι k l m :=
  Sum.elim (fun e => coord R (x e.1 e.2))
    (Sum.elim (fun e => coord R (y e.1 e.2)) (fun e => coord R (z e.1 e.2)))

def proj (ι : Type) (k l m : ℕ) (i : Dim ι k l m) : C(Box ι k l m,I) :=
  ⟨fun v => v i,continuous_apply _⟩

def Good [Fintype ι] (n : ℕ) (ψ : Option (Fin k) → (ι → ℝ) → ℝ) : Prop :=
  (∀ i u, |ψ i u| ≤ 1) ∧
  ∀ i u v, |ψ i u - ψ i v| ≤ 2*(n:ℝ)*Fintype.card ι * dist u v

theorem continuous_coord (R : ℝ) : Continuous (coord R) := by
  unfold coord
  fun_prop

theorem continuous_encode (ι : Type) (k l m : ℕ) (R : ℝ) :
    Continuous fun q : Block ι k × Block ι l × Block ι m =>
      encode R q.1 q.2.1 q.2.2 := by
  apply continuous_pi
  rintro (i|j|v) <;> exact (continuous_coord R).comp (by fun_prop)

theorem coord_lip (R u v : ℝ) :
    |(coord R u : ℝ) - (coord R v : ℝ)| ≤ |u-v| := by
  let q := max 1 R
  have hq : 1 ≤ q := le_max_left _ _
  have hq' : 0 < q := zero_lt_one.trans_le hq
  unfold coord
  dsimp only
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · simp
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · simp
  change |(u/q+1)/2-(v/q+1)/2| ≤ |u-v|
  rw [← sub_div, add_sub_add_right_eq_sub, ← sub_div, abs_div, abs_div,
    abs_of_pos hq', abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (div_le_self (by positivity) (by norm_num)).trans (div_le_self (abs_nonneg _) hq)

theorem bernstein_lip (n : ℕ) (a : Fin (n+1)) (x y : I) :
    |bernstein n a x - bernstein n a y| ≤ 2*(n:ℝ)*|(x:ℝ)-(y:ℝ)| := by
  let p := bernsteinPolynomial ℝ n a.val
  have hd (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1) :
      ‖deriv (fun z => p.eval z) z‖ ≤ 2*(n:ℝ) := by
    rw [Polynomial.deriv,Real.norm_eq_abs]
    simpa only [Function.iterate_one, pow_one] using
      BernsteinSmooth.derivative_bound n a 1 hz
  have hh := (convex_Icc (𝕜 := ℝ) (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (f := fun z => p.eval z) (fun _ _ => p.differentiableAt) hd y.property x.property
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at hh
  exact hh

variable [Fintype ι]

def single (R : ℝ) (n : ℕ) (a : Option (Fin k) × ι → Fin (n+1))
    (i : Option (Fin k)) (u : ι → ℝ) : ℝ :=
  ∏ j, bernstein n (a (i,j)) (coord R (u j))

theorem good_single (R : ℝ) (n : ℕ) (a : Option (Fin k) × ι → Fin (n+1)) :
    Good n (single R n a) := by
  have hw (i : Option (Fin k)) (u : ι → ℝ) (j : ι) :
      |bernstein n (a (i,j)) (coord R (u j))| ≤ 1 :=
    BernsteinSmooth.basis_bound n _ (coord R (u j)).property
  constructor
  · intro i u
    rw [single, Finset.abs_prod]
    exact prod_le_one (fun _ _ => abs_nonneg _) (fun j _ => hw i u j)
  intro i u v
  let f := fun j => (bernstein n (a (i,j)) (coord R (u j)) : ℂ)
  let g := fun j => (bernstein n (a (i,j)) (coord R (v j)) : ℂ)
  have diff := ProductTests.difference (ι := ι) univ (f:=f) (g:=g)
    (by intro j; rw [show f j = _ from rfl, Complex.norm_real,Real.norm_eq_abs]; exact hw i u j)
    (by intro j; rw [show g j = _ from rfl, Complex.norm_real,Real.norm_eq_abs]; exact hw i v j)
  simp only [f,g,← Complex.ofReal_prod,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at diff
  refine diff.trans ?_
  calc
    _ ≤ ∑ _ : ι, 2*(n:ℝ) * dist u v := by
      refine sum_le_sum fun j _ => (bernstein_lip n _ _ _).trans ?_
      refine mul_le_mul_of_nonneg_left ((coord_lip R (u j) (v j)).trans ?_) (by positivity)
      rw [← Real.dist_eq]
      exact dist_le_pi_dist u v j
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul]; ring

theorem factor (R : ℝ) (n : ℕ) (a : BernsteinCount.Grid (Dim ι k l m) n) :
    ∃ (ψ : Option (Fin k) → (ι → ℝ) → ℝ)
      (φ : Option (Fin l) → (ι → ℝ) → ℝ)
      (χ : Option (Fin m) → (ι → ℝ) → ℝ),
      Good n ψ ∧ Good n φ ∧ Good n χ ∧
      ∀ (x : Block ι k) (y : Block ι l) (z : Block ι m),
        BernsteinCount.atom (proj ι k l m) n a (encode R x y z) =
          (∏ i, ψ i (x i)) * (∏ i, φ i (y i)) * (∏ i, χ i (z i)) := by
  let a₁ := fun e => a (.inl e)
  let a₂ := fun e => a (.inr (.inl e))
  let a₃ := fun e => a (.inr (.inr e))
  refine ⟨_,_,_,good_single R n a₁,good_single R n a₂,good_single R n a₃,?_⟩
  intro x y z
  change (∏ i : Dim ι k l m, bernstein n (a i) (encode R x y z i)) = _
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type,
      Fintype.prod_prod_type, Fintype.prod_prod_type, Fintype.prod_prod_type, mul_assoc]
  rfl

end JointCube

#print axioms JointCube.continuous_coord
#print axioms JointCube.continuous_encode
#print axioms JointCube.coord_lip
#print axioms JointCube.bernstein_lip
#print axioms JointCube.good_single
#print axioms JointCube.factor
