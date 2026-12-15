import SliceTopCorrection

/-!
# Real neighborhoods, complex conjugate coordinates and the three totals

The free real coordinates vary in an arbitrary neighborhood of zero.
At each complex place a pair of real coordinates is replaced by z and
its conjugate. For the coefficient polynomials we implement the inverse
change separately on all three faces.
-/
noncomputable section
open MvPolynomial
open scoped Classical Topology
namespace SliceTop
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000

variable {R B J S I A : Type*} {N : ℕ}

theorem determines_real [Fintype J] {T : Set (J → ℝ)} (hT : T ∈ 𝓝 0) :
    Determines ((fun t j => (t j : ℂ)) '' T) := by
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hT
  let s := Metric.ball (0:ℝ) ε
  have hs : s.Infinite := by
    rw [show s = _ from Real.ball_eq_Ioo 0 ε]
    exact Set.Ioo_infinite (by linarith)
  intro P hP
  apply determines_box (fun _ => Complex.ofReal '' s)
    (fun _ => hs.image Complex.ofReal_injective.injOn)
  intro x hx
  choose u hu hu' using fun j => hx j (Set.mem_univ _)
  apply hP
  refine ⟨u,hsub ?_,funext hu'⟩
  rw [ball_pi _ hε]
  exact fun j _ => hu j

theorem bind_injective_of_surjective (f : S → MvPolynomial J ℂ)
    (hs : Function.Surjective (fun x i => eval x (f i))) : Function.Injective (bind₁ f) := by
  intro P Q h
  apply MvPolynomial.funext
  intro x
  obtain ⟨y,rfl⟩ := hs x
  change eval (eval y ∘ f) P = eval (eval y ∘ f) Q
  rw [eval_assoc,eval_assoc]
  exact congrArg (eval y) h

abbrev Axis (R B : Type*) := R ⊕ B × Bool

def splitPoly : Axis R B → MvPolynomial (Axis R B) ℂ
  | .inl j => X (.inl j)
  | .inr (j,false) => X (.inr (j,false)) + C Complex.I * X (.inr (j,true))
  | .inr (j,true) => X (.inr (j,false)) - C Complex.I * X (.inr (j,true))

def splitTotal (t : Axis R B → ℝ) (i : Axis R B) : ℂ :=
  eval (fun j => (t j : ℂ)) (splitPoly i)

theorem split_injective : Function.Injective (bind₁ (splitPoly (R := R) (B := B))) := by
  apply bind_injective_of_surjective
  intro x
  let y : Axis R B → ℂ
    | .inl j => x (.inl j)
    | .inr (j,false) => (x (.inr (j,false)) + x (.inr (j,true))) / 2
    | .inr (j,true) => (x (.inr (j,false)) - x (.inr (j,true))) / (2 * Complex.I)
  refine ⟨y,?_⟩
  funext i
  rcases i with j|⟨j,_|_⟩
  · simp [splitPoly,y]
  · simp only [splitPoly,map_add,map_mul,eval_C,eval_X,y]
    field_simp
    ring
  · simp only [splitPoly,map_sub,map_mul,eval_C,eval_X,y]
    field_simp
    ring

theorem determines_split [Fintype R] [Fintype B]
    {T : Set (Axis R B → ℝ)} (hT : T ∈ 𝓝 0) : Determines (splitTotal '' T) := by
  have h := (determines_real hT).change splitPoly split_injective
  rw [Set.image_image] at h
  exact h

def mergePoly : Axis R B × Face → Totals (Axis R B) ℂ
  | (.inl j,s) => X (.inl j,s)
  | (.inr (j,false),s) => C (2:ℂ)⁻¹ * (X (.inr (j,false),s) + X (.inr (j,true),s))
  | (.inr (j,true),s) => C (2 * Complex.I)⁻¹ * (X (.inr (j,false),s) - X (.inr (j,true),s))

theorem merge_injective : Function.Injective (bind₁ (mergePoly (R := R) (B := B))) := by
  apply bind_injective_of_surjective
  intro x
  let y : Axis R B × Face → ℂ
    | (.inl j,s) => x (.inl j,s)
    | (.inr (j,false),s) => x (.inr (j,false),s) + Complex.I * x (.inr (j,true),s)
    | (.inr (j,true),s) => x (.inr (j,false),s) - Complex.I * x (.inr (j,true),s)
  refine ⟨y,?_⟩
  funext i
  rcases i with ⟨j|⟨j,_|_⟩,s⟩
  · simp [mergePoly,y]
  · simp only [mergePoly,map_add,map_mul,eval_C,eval_X,y]
    field_simp
    ring
  · simp only [mergePoly,map_sub,map_mul,eval_C,eval_X,y]
    field_simp
    ring

def place : R ⊕ B → Place (Axis R B)
  | .inl i => ⟨.inl i,none⟩
  | .inr i => ⟨.inr (i,false),some (.inr (i,true))⟩

theorem place_injective : Function.Injective (fun i : R ⊕ B => (place i).main) := by
  rintro (i|i) (j|j) h <;> simp [place] at h ⊢ <;> exact h

theorem place_disjoint (i j : R ⊕ B) : (place i).other ≠ some (place j).main := by
  cases i <;> cases j <;> simp [place]

end SliceTop
#print axioms SliceTop.determines_real
#print axioms SliceTop.determines_split
#print axioms SliceTop.merge_injective
#print axioms SliceTop.place_injective
#print axioms SliceTop.place_disjoint
