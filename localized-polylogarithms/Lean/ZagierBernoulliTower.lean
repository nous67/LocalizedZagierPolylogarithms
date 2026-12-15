import ZagierBernoulliExpansion
import ZagierModified

/-! The formal Bernoulli correction on a tower of modified symbols. -/

noncomputable section
open Finset PeriodCriterion ZagierPrequotient

namespace ZagierBernoulli

/-- The complex values may be chosen independently at each argument. The hypotheses
record agreement of the two projections with the target and the flat symbols.
In particular, no power series outside its disk of convergence is used.
The tower index j corresponds to weight j+1. -/
theorem tower_expansion {X : Type} (T : Tower X)
    (n : ℕ) (l : T.V →ₗ[ℚ] ℝ) (P : ∀ j, T.M j →ₗ[ℚ] ℝ) (Q : X → ℝ)
    (L : X → ℕ → ℂ)
    (hq : ∀ x, Q x = component (n+2) (transform b (l (T.p x)) (L x) (n+2)))
    (hp : ∀ x j, j ≤ n+1 → P j (T.symbol j x) =
        component (j+1) (transform e (l (T.p x)) (L x) (j+1))) :
    T.expansion n l (fun j => (c j : ℝ)) P Q := by
  intro x
  exact point_expansion n (l (T.p x)) (fun j => P j (T.symbol j x))
    (Q x) (L x) (hq x) (hp x)

#print axioms tower_expansion
end ZagierBernoulli
