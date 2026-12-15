import SupportTensorUniform
import SupportInterpolation

/-!
# Elimination of mixed finite differences by interpolation

The hypothesis only needs shifts along one chosen real axis in each
active label, with independent sufficiently small step sizes. The
conclusion is pointwise on the original open cube.
-/
noncomputable section
open Finset Filter Metric SupportDifference
open scoped Classical Topology
namespace SupportTensor
set_option maxHeartbeats 1900000

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {M : ℕ} (v : Fin (M+1) → ℝ) (hv : Function.Injective v) {r s : ℝ}
    {f : Space I J → ℝ}

include hv in
theorem scalar_eq (hs : 0 < s) (hn : ∀ a, v a ∈ Set.Ioo (-s) s) (i : I) (j : J)
    (hf : ContinuousOn f (ball 0 s))
    (hd : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ ball 0 s, (delta (jump i j t) ^ (M+1)) f x = 0)
    (x : Space I J) (hx : x ∈ ball 0 s) : f x = scalar v i j f x := by
  let g := fun t => f (replace i j x t)
  have hc : ContinuousOn g (Set.Ioo (-s) s) :=
    hf.comp ((replace_cont i j).comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun _ ht => replace_mem i j hs hx ht)
  have h (y : ℝ) (hy : y ∈ Set.Ioo (-s) s) :
      ∀ᶠ p : ℝ × ℝ in 𝓝 (y,0), (fwdDiff p.2)^[M+1] g p.1 = 0 := by
    filter_upwards [(continuous_snd.tendsto (y,(0:ℝ))).eventually hd,
      (continuous_fst.tendsto (y,(0:ℝ))).eventually (isOpen_Ioo.mem_nhds hy)] with p hp hp'
    unfold g
    rw [fwd_replace]
    exact hp _ (replace_mem i j hs hx hp')
  have hh := SupportInterpolation.interpolate hs hc h v hv hn (x i j) ((cube hs x).mp hx i j)
  unfold g at hh
  rw [replace_self] at hh
  exact hh

include hv in
theorem Small.remove (hs : 0 < s) (hn : ∀ a, v a ∈ Set.Ioo (-s) s)
    (hsr : s < r) (hf : ContinuousOn f (ball 0 r))
    (i : I) (l : List I) (hi : i ∉ l)
    (h : Small (i::l) (M+1) s f) : Small l (M+1) s (f - tensor v i f) := by
  intro a
  filter_upwards [Small.tail l (M+1) a i hi h,steps_cont l (M+1) a hf hsr] with b hb hc
  intro x hx
  have he := tensor_eq v i hs hn (product (steps l (M+1) a b) f)
    (fun j => scalar_eq v hv hs hn i j hc (hb j)) x hx
  have H := tensor_product v i _ (steps_other i l hi (M+1) a b)
  rw [map_sub,← Module.End.mul_apply,H.eq,Module.End.mul_apply,Pi.sub_apply,sub_eq_zero]
  exact he

variable [Nonempty J]

include hv in
theorem Small.vanish (hs : 0 < s) (hn : ∀ a, v a ∈ Set.Ioo (-s) s)
    (hsr : s < r) (hf : ContinuousOn f (ball 0 r))
    (l : List I) (hl : l.Nodup) (h : Small l (M+1) s f) :
    ∀ x ∈ ball 0 s, remainder v l f x = 0 := by
  induction l generalizing f with
  | nil =>
    obtain ⟨b,hb⟩ := (h (fun _ => Classical.arbitrary J)).exists
    exact hb
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have hn' (a) : v a ∈ Set.Ioo (-r) r :=
      abs_lt.mp ((abs_lt.mpr (hn a)).trans hsr)
    exact ih (hf.sub (tensor_cont v i (hs.trans hsr) hn' hf)) hl
      (Small.remove v hv hs hn hsr hf i l hi h)

def Local (T : Finset I) (n : ℕ) (r : ℝ) (f : Space I J → ℝ) : Prop :=
  ∀ x ∈ ball 0 r, ∀ a : I → J, ∀ᶠ p : Space I J × (I → ℝ) in 𝓝 (x,0),
    product (pureMoves T (fun i => Pi.single (a i) (p.2 i)) n) f p.1 = 0

include hv in
theorem vanish (hr : 0 < r) (hn : ∀ a, v a ∈ Set.Ioo (-r) r)
    (hf : ContinuousOn f (ball 0 r)) (T : Finset I) (h : Local T (M+1) r f) :
    ∀ x ∈ ball 0 r, remainder v T.toList f x = 0 := by
  intro x hx
  obtain ⟨a,ha⟩ := Finite.exists_max (fun a => |v a|)
  obtain ⟨s,hl,hsr⟩ := exists_between
    (max_lt hr (max_lt (mem_ball_zero_iff.mp hx) (abs_lt.mpr (hn a))))
  obtain ⟨hs,hx'⟩ := max_lt_iff.mp hl
  obtain ⟨hxs,hvs⟩ := max_lt_iff.mp hx'
  have hn' (b) : v b ∈ Set.Ioo (-s) s := abs_lt.mp ((ha b).trans_lt hvs)
  refine Small.vanish v hv hs hn' hsr hf T.toList T.nodup_toList ?_ x
    (mem_ball_zero_iff.mpr hxs)
  intro c
  exact uniform (p:=fun y b => product (steps T.toList (M+1) c b) f y = 0)
    hsr (fun y hy => h y hy c)

omit [Nonempty J] in
theorem Local.of_all {T : Finset I}
    (h : ∀ x ∈ ball 0 r, ∀ᶠ p : Space I J × Space I J in 𝓝 (x,0),
      product (pureMoves T p.2 M) f p.1 = 0) : Local T M r f := by
  intro x hx a
  let w : Space I J × (I → ℝ) → Space I J × Space I J := fun p =>
    (p.1, fun i => Pi.single (a i) (p.2 i))
  have hc : Continuous w := by
    apply continuous_fst.prodMk
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    by_cases hj : j = a i
    · subst j; simp only [Pi.single_eq_same]; fun_prop
    · simp only [Pi.single_eq_of_ne hj]; exact continuous_const
  have ht : Tendsto w (𝓝 (x,0)) (𝓝 (x,0)) := by
    simpa only [w,Pi.zero_apply,Pi.single_zero] using hc.tendsto (x,0)
  exact ht.eventually (h x hx)

include hv in
theorem vanish_all (hr : 0 < r) (hn : ∀ a, v a ∈ Set.Ioo (-r) r)
    (hf : ContinuousOn f (ball 0 r)) (T : Finset I)
    (h : ∀ x ∈ ball 0 r, ∀ᶠ p : Space I J × Space I J in 𝓝 (x,0),
      product (pureMoves T p.2 (M+1)) f p.1 = 0) :
    ∀ x ∈ ball 0 r, remainder v T.toList f x = 0 := by
  exact vanish v hv hr hn hf T (Local.of_all h)

end SupportTensor
#print axioms SupportTensor.Small.remove
#print axioms SupportTensor.vanish
#print axioms SupportTensor.vanish_all
