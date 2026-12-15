import SupportTensor

/-!
# Uniformity on every smaller cube

A mixed difference probes only finitely many translates. Continuity
on the original open cube gives continuity of each small-step difference
on the smaller cube. Local vanishing likewise becomes uniform there.
-/
noncomputable section
open Finset Filter Metric SupportDifference
open scoped Classical Topology
namespace SupportTensor
set_option maxHeartbeats 1600000

section Tubes
variable {E B : Type} [NormedAddCommGroup E] [ProperSpace E]
    [TopologicalSpace B] [Zero B] {r s : ℝ}

theorem uniform {p : E → B → Prop} (hs : s < r)
    (h : ∀ x ∈ ball (0:E) r, ∀ᶠ z : E × B in 𝓝 (x,0), p z.1 z.2) :
    ∀ᶠ b in 𝓝 (0:B), ∀ x ∈ ball (0:E) s, p x b := by
  have hh : ∀ᶠ z : B × E in 𝓝 (0:B) ×ˢ 𝓝ˢ (closedBall (0:E) s), p z.2 z.1 := by
    apply (isCompact_closedBall _ _).mem_prod_nhdsSet_of_forall
    intro x hx
    rw [← nhds_prod_eq]
    exact (continuous_swap.tendsto (0,x)).eventually (h x (closedBall_subset_ball hs hx))
  filter_upwards [hh.curry] with b hb
  exact fun x hx => hb.self_of_nhdsSet x (ball_subset_closedBall hx)

omit [ProperSpace E] in
theorem shift_cont {w : B → E} (hw : Continuous w) (h0 : w 0 = 0) {g : B → E → ℝ}
    {x : E} (h : ∀ᶠ z : E × B in 𝓝 (x,0), ContinuousAt (g z.2) z.1) :
    ∀ᶠ z : E × B in 𝓝 (x,0), ContinuousAt (delta (w z.2) (g z.2)) z.1 := by
  let q := fun z : E × B => (z.1 + w z.2,z.2)
  have hc : Continuous q :=
    (continuous_fst.add (hw.comp continuous_snd)).prodMk continuous_snd
  have H : Tendsto q (𝓝 (x,0)) (𝓝 (x,0)) := by
    simpa only [q,h0,add_zero] using hc.tendsto (x,0)
  filter_upwards [h,H.eventually h] with z hz hz'
  exact (hz'.comp (f:=fun y => y + w z.2) (continuousAt_id.add continuousAt_const)).sub hz

omit [ProperSpace E] in
theorem power_cont {w : B → E} (hw : Continuous w) (h0 : w 0 = 0) {g : B → E → ℝ}
    {x : E} (h : ∀ᶠ z : E × B in 𝓝 (x,0), ContinuousAt (g z.2) z.1) (n : ℕ) :
    ∀ᶠ z : E × B in 𝓝 (x,0), ContinuousAt ((delta (w z.2) ^ n) (g z.2)) z.1 := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    simp only [pow_succ',Module.End.mul_apply]
    exact shift_cont (g:=fun b => (delta (w b) ^ n) (g b)) hw h0 ih
end Tubes

variable {I J : Type} [DecidableEq I] [DecidableEq J] {M : ℕ} {r s : ℝ}

def jump (i : I) (j : J) (t : ℝ) : Space I J := Pi.single i (Pi.single j t)
def steps (l : List I) (n : ℕ) (a : I → J) (b : I → ℝ) :=
  l.flatMap fun i => List.replicate n (jump i (a i) (b i))

theorem jump_zero (i : I) (j : J) : jump i j 0 = 0 := by simp [jump]

theorem jump_cont (i : I) (j : J) : Continuous (fun b : I → ℝ => jump i j (b i)) := by
  apply continuous_pi
  intro l
  by_cases hl : l = i
  · subst l
    apply continuous_pi
    intro k
    by_cases hk : k = j
    · subst k; simp [jump]; exact continuous_apply _
    · simp [jump,hk]; exact continuous_const
  · simp [jump,hl]; exact continuous_const

theorem steps_cons (i : I) (l : List I) (n : ℕ) (a : I → J) (b : I → ℝ) :
    product (steps (i::l) n a b) =
      delta (jump i (a i) (b i)) ^ n * product (steps l n a b) := by
  rw [steps,List.flatMap_cons,product_append,product_replicate]
  rfl

theorem steps_other (i : I) (l : List I) (hi : i ∉ l) (n : ℕ) (a : I → J) (b : I → ℝ) :
    ∀ w ∈ steps l n a b, w i = 0 := by
  intro w hw
  obtain ⟨k,hk,hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hw
  exact Pi.single_eq_of_ne (show i ≠ k from fun h => hi (h ▸ hk)) _

theorem steps_update (i : I) (l : List I) (hi : i ∉ l) (n : ℕ) (a : I → J) (b : I → ℝ)
    (j : J) (t : ℝ) :
    steps l n (Function.update a i j) (Function.update b i t) = steps l n a b := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    rw [List.mem_cons,not_or] at hi
    unfold steps at *
    rw [List.flatMap_cons,List.flatMap_cons,Function.update_of_ne (Ne.symm hi.1),
      Function.update_of_ne (Ne.symm hi.1),ih hi.2]

variable [Fintype I] [Fintype J]

def Small (l : List I) (n : ℕ) (s : ℝ) (f : Space I J → ℝ) : Prop :=
  ∀ a : I → J, ∀ᶠ b : I → ℝ in 𝓝 0, ∀ x ∈ ball 0 s, product (steps l n a b) f x = 0

theorem steps_cont (l : List I) (n : ℕ) (a : I → J) {f : Space I J → ℝ}
    (hf : ContinuousOn f (ball 0 r)) (hs : s < r) :
    ∀ᶠ b : I → ℝ in 𝓝 0, ContinuousOn (product (steps l n a b) f) (ball 0 s) := by
  have H (x : Space I J) (hx : x ∈ ball 0 r) :
      ∀ᶠ z : Space I J × (I → ℝ) in 𝓝 (x,0),
        ContinuousAt (product (steps l n a z.2) f) z.1 := by
    induction l with
    | nil =>
      filter_upwards [continuous_fst.continuousAt (isOpen_ball.mem_nhds hx)] with z hz
      exact hf.continuousAt (isOpen_ball.mem_nhds hz)
    | cons i l ih =>
      simp only [steps_cons,Module.End.mul_apply]
      exact power_cont (g:=fun b => product (steps l n a b) f)
        (jump_cont i (a i)) (jump_zero _ _) ih n
  filter_upwards [uniform (p:=fun x b => ContinuousAt (product (steps l n a b) f) x) hs H] with b hb
  exact fun x hx => (hb x hx).continuousWithinAt

theorem Small.tail (l : List I) (n : ℕ) (a : I → J) {f : Space I J → ℝ}
    (i : I) (hi : i ∉ l) (h : Small (i::l) n s f) :
    ∀ᶠ b : I → ℝ in 𝓝 0, ∀ j : J, ∀ᶠ t : ℝ in 𝓝 0,
      ∀ x ∈ ball 0 s, (delta (jump i j t) ^ n) (product (steps l n a b) f) x = 0 := by
  rw [eventually_all]
  intro j
  let u := fun p : (I → ℝ) × ℝ => Function.update p.1 i p.2
  have hc : Continuous u := by
    apply continuous_pi
    intro k
    by_cases hki : k = i
    · subst k; simp only [u,Function.update_self]; exact continuous_snd
    · simp only [u,Function.update_of_ne hki]; fun_prop
  have ht : Tendsto u (𝓝 (0,0)) (𝓝 0) := by simpa [u] using hc.tendsto (0,0)
  rw [nhds_prod_eq] at ht
  filter_upwards [(ht.eventually (h (Function.update a i j))).curry] with b hb
  filter_upwards [hb] with t ht'
  simpa only [u,steps_cons,Function.update_self,steps_update i l hi,Module.End.mul_apply] using ht'

end SupportTensor
#print axioms SupportTensor.steps_cont
#print axioms SupportTensor.Small.tail
