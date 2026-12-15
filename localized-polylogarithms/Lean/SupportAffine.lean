import Mathlib

/-!
# Linear functions from local increments on a ball

Only differentiability at the origin is needed. A local increment law
transports that derivative to every point of the ball.
-/
noncomputable section
open Finset Metric Filter
open scoped Topology Classical
namespace SupportAffine

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (f : E → ℝ)

include hr in
theorem linear (h0 : f 0 = 0) (hd : DifferentiableAt ℝ f 0)
    (ha : ∀ x ∈ ball (0:E) r, ∀ b ∈ ball (0:E) r, x+b ∈ ball (0:E) r → f (x+b) = f x + f b) :
    ∀ x ∈ ball (0:E) r, f x = fderiv ℝ f 0 x := by
  let L := fderiv ℝ f 0
  have H (x) (hx : x ∈ ball (0:E) r) : HasFDerivAt f L x := by
    have h₁ : HasFDerivAt f L (x-x) := by rw [sub_self]; exact hd.hasFDerivAt
    have h₂ : HasFDerivAt (fun y => y-x) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).sub_const x
    have h₃ : HasFDerivAt (fun y => f x + f (y-x)) L x :=
      (h₁.comp (f := fun y => y-x) x h₂).const_add (f x)
    apply h₃.congr_of_eventuallyEq
    have hv : ∀ᶠ y in 𝓝 x, y-x ∈ ball (0:E) r :=
      h₂.continuousAt.eventually (isOpen_ball.eventually_mem (by simpa using hr))
    filter_upwards [hv,isOpen_ball.eventually_mem hx] with y hy hy'
    simpa only [add_sub_cancel] using ha x hx (y-x) hy (by simpa using hy')
  have he : Set.EqOn f L (ball (0:E) r) :=
    isOpen_ball.eqOn_of_fderiv_eq (convex_ball _ _).isPreconnected
      (fun x hx => (H x hx).differentiableAt.differentiableWithinAt)
      L.differentiable.differentiableOn (fun x hx => (H x hx).fderiv.trans L.hasFDerivAt.fderiv.symm)
      (mem_ball_self hr) (h0.trans L.map_zero.symm)
  exact fun _ hx => he hx

variable {I : Type} {T : Finset I} (g : I → E → ℝ)

include hr in
theorem common (h0 : ∀ i, g i 0 = 0) (hd : ∀ i, DifferentiableAt ℝ (g i) 0)
    (hpair : ∀ i ∈ T, ∃ l ∈ T, i ≠ l)
    (ha : ∀ i ∈ T, ∀ l ∈ T, i ≠ l → ∀ x ∈ ball (0:E) r, ∀ b ∈ ball (0:E) r,
      x+b ∈ ball (0:E) r → g i (x+b) = g i x + g l b) :
    ∃ L : E →L[ℝ] ℝ, ∀ i ∈ T, ∀ v ∈ ball (0:E) r, g i v = L v := by
  rcases T.eq_empty_or_nonempty with ht|⟨i,hi⟩
  · exact ⟨0,by simp [ht]⟩
  have he (l) (hl : l ∈ T) (v) (hv : v ∈ ball (0:E) r) : g l v = g i v := by
    by_cases h : i = l
    · rw [h]
    simpa only [zero_add,h0] using (ha i hi l hl h 0 (mem_ball_self hr) v hv (by simpa using hv)).symm
  obtain ⟨l,hl,hne⟩ := hpair i hi
  have hadd (x) (hx : x ∈ ball (0:E) r) (b) (hb : b ∈ ball (0:E) r) (hs : x+b ∈ ball (0:E) r) :
      g i (x+b) = g i x + g i b := by rw [ha i hi l hl hne x hx b hb hs, he l hl b hb]
  exact ⟨_,fun j hj v hv => (he j hj v hv).trans (linear hr (g i) (h0 i) (hd i) hadd v hv)⟩

end SupportAffine
#print axioms SupportAffine.linear
#print axioms SupportAffine.common
