import LocalizationGrid

/-!
The fixed-cutoff implication in Theorem 1.1. A grid can depend on a
small set of primes. We need its low-order restriction property on
the solutions, never a point satisfying all the prescribed equations.
-/
noncomputable section
open MvPolynomial
open scoped Classical
namespace ArithmeticLocalization
variable {ι A J R Ω δ : Type} {n : ℕ}

/-- The sample index records both the archimedean point and its valuations. -/
structure Samples (ι A J R : Type) where
  z : A → Point ι
  obs : A → (J → ℝ) →ₗ[ℝ] (R → ℝ)

def Samples.Kills (D : Samples ι A J R) (P : J → Poly ι) :=
  ∀ a, D.obs a (fun j => eval (D.z a) (P j)) = 0

/-- The full product and its selected solutions. The solution condition
is encoded by the two maps from E. The product coordinates need not
have the same alphabets, since a common finite alphabet may be mapped
onto each one. -/
structure Grid (D : Samples ι A J R) (n : ℕ) where
  I : Type
  B : Type
  E : Type
  pos : E → (I → B)
  sample : E → A
  weight : (I → B) → Point ι
  agree : ∀ e, weight (pos e) = D.z (sample e)
  additive : ∀ j, Low 1 (fun m => weight m j)
  restrict : ∀ f : J → (I → B) → ℝ, (∀ j, Low n (f j)) →
    (∀ e, D.obs (sample e) (fun j => f j (pos e)) = 0) → ∀ j m, f j m = 0

def seeds (D : Samples ι A J R) (n : ℕ) : Set (Point ι) :=
  {z | ∃ (G : Grid D n) (m : G.I → G.B), G.weight m = z}

/-- These are the geometric and analytic inputs. The same outside point
must work along every prescribed direction on one face. -/
def Covers (D : Samples ι A J R) (s : Finset ι) (n : ℕ) :=
  ∀ t : Finset ι, t.card ≤ n →
    ∃ y : ι → ℝ × ℝ, (∀ i, allowed s i (y i)) ∧
      ∀ x : ι → ℝ × ℝ, (∀ i, allowed s i (x i)) →
        (∀ i ∉ t, x i = y i) → Reach n (seeds D n) (flatten x)

def Exact (D : Samples ι A J R) (s : Finset ι) (n : ℕ) :=
  ∀ P : J → Poly ι, (∀ j, (P j).totalDegree ≤ n) →
    (D.Kills P ↔ ∀ j, P j ∈ relations s)

/-- The two directions of the cubic kernel identity. -/
theorem exact_of_grids [Fintype ι] {D : Samples ι A J R} {s : Finset ι}
    (hz : ∀ a, locus s (D.z a)) (hc : Covers D s n) :
    Exact D s n := by
  intro P hp
  constructor
  · intro hk j
    have hseed : ∀ z ∈ seeds D n, eval z (P j) = 0 := by
      rintro _ ⟨G,m,rfl⟩
      apply G.restrict (fun l u => eval (G.weight u) (P l))
        (fun l => low_substitution _ (hp l) _ G.additive) _ j m
      intro e
      simp only [G.agree]
      exact hk (G.sample e)
    apply cubic_of_faces s _ (hp j)
    intro t ht
    obtain ⟨y,hy,h⟩ := hc t ht
    exact ⟨y,hy,fun x hx e => (h x hx e).zero _ (hp j) hseed⟩
  · intro h a
    have he : (fun j => eval (D.z a) (P j)) = 0 :=
      funext fun j => eval_zero (hz a) (h j)
    rw [he,map_zero]

theorem substitute_degree (p : MvPolynomial δ ℝ) (v : δ → Poly ι)
    (h : ∀ j, (v j).totalDegree ≤ 1) :
    (eval₂Hom C v p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [eval₂Hom_monomial]
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C,zero_add,Finsupp.prod]
  refine (totalDegree_finset_prod ..).trans (le_trans ?_ (le_totalDegree hd))
  exact Finset.sum_le_sum fun i _ => (totalDegree_pow ..).trans
    ((Nat.mul_le_mul_left _ (h i)).trans (by simp))

theorem substitute_eval (v : δ → Poly ι) (z : Point ι) (p : MvPolynomial δ ℝ) :
    eval z (eval₂Hom C v p) = eval (fun j => eval z (v j)) p := by
  have h : (eval z).comp (eval₂Hom C v) = eval (fun j => eval z (v j)) := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp
  exact DFunLike.congr_fun h p

def Pass (M : Ω → (J → ℝ) →ₗ[ℝ] (R → ℝ)) (logs : Ω → δ → ℝ) (n : ℕ) :=
  ∀ Q : J → MvPolynomial δ ℝ, (∀ j, (Q j).totalDegree ≤ n) →
    (∀ x, M x (fun j => eval (logs x) (Q j)) = 0) → ∀ j, Q j = 0

/-- Surjectivity is only required on the union of local lines. In the
paper this is supplied by the unit directions and two distinct primes. -/
theorem criterion [Fintype ι] (D : Samples ι A J R) (s : Finset ι)
    (M : Ω → (J → ℝ) →ₗ[ℝ] (R → ℝ)) (logs : Ω → δ → ℝ) (x : A → Ω)
    (v : δ → Poly ι) (hv : ∀ j, (v j).totalDegree ≤ 1)
    (hM : ∀ a, D.obs a = M (x a))
    (hlog : ∀ a j, eval (D.z a) (v j) = logs (x a) j)
    (hs : ∀ w : δ → ℝ, ∃ z, locus s z ∧ ∀ j, eval z (v j) = w j)
    (hz : ∀ a, locus s (D.z a))
    (hg : Pass M logs n → Covers D s n) :
    Pass M logs n ↔ Exact D s n := by
  refine ⟨fun hp => exact_of_grids hz (hg hp),?_⟩
  intro he Q hq hzero
  let P (j : J) := eval₂Hom C v (Q j)
  have hp : D.Kills P := by
    intro a
    simpa only [P,hM,substitute_eval,hlog] using hzero (x a)
  have hi := (he P (fun j => (substitute_degree _ v hv).trans (hq j))).mp hp
  intro j
  apply MvPolynomial.funext
  intro w
  obtain ⟨z,hz',hw⟩ := hs w
  have h := eval_zero hz' (hi j)
  simpa only [P,substitute_eval,hw,map_zero] using h

end ArithmeticLocalization
#print axioms ArithmeticLocalization.exact_of_grids
#print axioms ArithmeticLocalization.criterion
