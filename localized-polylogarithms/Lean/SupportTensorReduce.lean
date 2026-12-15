import SupportTensorTelescope
import SupportTensorExternal
import SupportPolynomialProjection

/-!
# One complete reduction of a support

Every summand remains an explicit sum of continuous coefficients times
multivariate polynomials. The new coefficients each lose one label.
All identities hold pointwise on the full open cube.
-/
noncomputable section
open Finset Filter Metric SupportDifference
open scoped Classical Topology
namespace SupportTensor
set_option maxHeartbeats 1400000

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Nonempty J]
    {T : Finset I} {r : ℝ} {M : ℕ} {f : Space I J → ℝ}

theorem Piece.reduce_axes (hf : Piece T r f) (hr : 0 < r) (h : Local T (M+1) r f) :
    ∃ g : I → Space I J → ℝ, (∀ i ∈ T, Piece (T.erase i) r (g i)) ∧
      ∀ x ∈ ball 0 r, f x = ∑ i ∈ T, g i x :=
  hf.reduce_with hr h (fun v hn i _ _ hg => hg.tensor v i hr hn)

theorem Piece.reduce (hf : Piece T r f) (hr : 0 < r)
    (h : ∀ x ∈ ball 0 r, ∀ᶠ p : Space I J × Space I J in 𝓝 (x,0),
      product (pureMoves T p.2 (M+1)) f p.1 = 0) :
    ∃ g : I → Space I J → ℝ, (∀ i ∈ T, Piece (T.erase i) r (g i)) ∧
      ∀ x ∈ ball 0 r, f x = ∑ i ∈ T, g i x :=
  hf.reduce_axes hr (Local.of_all h)

theorem Piece.reduce_order (hf : Piece T r f) (hr : 0 < r) (hM : 0 < M)
    (h : ∀ x ∈ ball 0 r, ∀ᶠ p : Space I J × Space I J in 𝓝 (x,0),
      product (pureMoves T p.2 M) f p.1 = 0) :
    ∃ g : I → Space I J → ℝ, (∀ i ∈ T, Piece (T.erase i) r (g i)) ∧
      ∀ x ∈ ball 0 r, f x = ∑ i ∈ T, g i x := by
  cases M with
  | zero => exact False.elim (by omega)
  | succ n => exact hf.reduce hr h

end SupportTensor
#print axioms SupportTensor.Piece.reduce_axes
#print axioms SupportTensor.Piece.reduce
#print axioms SupportTensor.Piece.reduce_order
