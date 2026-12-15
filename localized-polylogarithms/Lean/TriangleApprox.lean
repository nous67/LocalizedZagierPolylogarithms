import TriangleSum
import ConductorFiber

/-!
# Trilinear comparison without any bound on fiber size

For coprime coefficients the three reduced characters satisfy
TriangleSum.Separates. This is uniform in both the conductor and
the subset of characters. No bound on any single frequency is needed.
-/
noncomputable section
open NumberField Finset
open scoped Classical
namespace TriangleApprox

variable {Ω A B C : Type*} {s : Finset Ω} {a : Ω → A} {b : Ω → B} {c : Ω → C}
  {E δ : ℝ}

structure Control (T : Finset A) (f g : A → ℂ) (E δ : ℝ) : Prop where
  orig : (∑ u ∈ T, ‖f u‖ ^ 2) ≤ E
  main : (∑ u ∈ T, ‖g u‖ ^ 2) ≤ E
  err : (∑ u ∈ T, ‖f u - g u‖ ^ 2) ≤ δ ^ 2

theorem triple (h : TriangleSum.Separates s a b c) (f : A → ℂ) (g : B → ℂ) (k : C → ℂ)
    {U V W : ℝ} (hf : (∑ x ∈ s.image a, ‖f x‖ ^ 2) ≤ U)
    (hg : (∑ x ∈ s.image b, ‖g x‖ ^ 2) ≤ V) (hk : (∑ x ∈ s.image c, ‖k x‖ ^ 2) ≤ W)
    {r : ℝ} (hr : 0 ≤ r) (hprod : U*V*W ≤ r^2) :
    (∑ x ∈ s, ‖f (a x) * g (b x) * k (c x)‖) ≤ r := by
  refine (sq_le_sq₀ (by positivity) hr).mp ?_
  simp only [norm_mul]
  apply (TriangleSum.bound s a b c h (fun x => ‖f x‖) (fun y => ‖g y‖) (fun z => ‖k z‖)).trans
  have hu : 0 ≤ U := le_trans (by positivity) hf
  have hv : 0 ≤ V := le_trans (by positivity) hg
  exact le_trans (mul_le_mul (mul_le_mul hf hg (by positivity) hu) hk
    (by positivity) (by positivity)) hprod

theorem compare (h : TriangleSum.Separates s a b c) (hE : 0 ≤ E) (hδ : 0 ≤ δ)
    {f f' : A → ℂ} {g g' : B → ℂ} {k k' : C → ℂ}
    (hf : Control (s.image a) f f' E δ) (hg : Control (s.image b) g g' E δ)
    (hk : Control (s.image c) k k' E δ) :
    (∑ x ∈ s, ‖f (a x) * g (b x) * k (c x) - f' (a x) * g' (b x) * k' (c x)‖)
       ≤ 3 * E * δ := by
  have h₁ := triple h (fun x => f x - f' x) g k hf.err hg.orig hk.orig
    (show 0 ≤ E*δ by positivity) (by apply le_of_eq; ring)
  have h₂ := triple h f' (fun x => g x - g' x) k hf.main hg.err hk.orig
    (show 0 ≤ E*δ by positivity) (by apply le_of_eq; ring)
  have h₃ := triple h f' g' (fun x => k x - k' x) hf.main hg.main hk.err
    (show 0 ≤ E*δ by positivity) (by apply le_of_eq; ring)
  rw [show 3*E*δ = E*δ + E*δ + E*δ by ring]
  refine le_trans ?_ (add_le_add (add_le_add h₁ h₂) h₃)
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [show f (a x)*g (b x)*k (c x) - f' (a x)*g' (b x)*k' (c x) =
    (f (a x)-f' (a x))*g (b x)*k (c x) +
    f' (a x)*(g (b x)-g' (b x))*k (c x) +
    f' (a x)*g' (b x)*(k (c x)-k' (c x)) by ring]
  exact (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)

open ConductorImage
variable {F : Type} [Field F] {q r u v : Ideal (𝓞 F)}
    {x y z : 𝓞 F}

theorem arithmetic (hx : q = (q ⊔ Ideal.span {x}) * r)
    (hy : q = (q ⊔ Ideal.span {y}) * u) (hz : q = (q ⊔ Ideal.span {z}) * v)
    (hxy : IsCoprime x y) (hxz : IsCoprime x z) (hyz : IsCoprime y z)
    (T : Finset (AddChar (𝓞 F ⧸ q) ℂ)) :
    TriangleSum.Separates T (descend x hx) (descend y hy) (descend z hz) := by
  intro _ _ _ _ _ _ _ _
  exact ConductorFiber.triangle_descend hx hy hz hxy hxz hyz

end TriangleApprox
#print axioms TriangleApprox.triple
#print axioms TriangleApprox.compare
#print axioms TriangleApprox.arithmetic
