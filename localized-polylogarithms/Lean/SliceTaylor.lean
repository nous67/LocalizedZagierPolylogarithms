import Mathlib

/-!
# Mixed derivatives and elimination of one arbitrary label

E models smooth functions on a product of open cubes. For each label i
and point x we use the segment from the origin in that label to x.
P i is the Taylor operator of degree m on that segment, and D i b is
the directional derivative of order m+1 along the fixed direction b.
The analytic data of the model are explicit hypotheses. The mixed
derivative argument uses the one-variable Lagrange remainder.
-/
noncomputable section
open Set
namespace SliceTaylor
variable {I X B E : Type} [AddCommGroup E] [Module ℝ E]
  (P : I → Module.End ℝ E) (D : I → B → Module.End ℝ E)

def remainder : List I → E → E
  | [], f => f
  | i::l, f => remainder l f - P i (remainder l f)

def mixed (b : I → B) : List I → E → E
  | [], f => f
  | i::l, f => mixed b l (D i (b i) f)

theorem mixed_congr (l : List I) (b b' : I → B) (h : ∀ i ∈ l, b i = b' i) (f : E) :
    mixed D b l f = mixed D b' l f := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    rw [mixed,mixed,h i List.mem_cons_self]
    exact ih (fun j hj => h j (List.mem_cons_of_mem i hj)) _

theorem commute (h : ∀ i j, i ≠ j → ∀ b f, D i b (P j f) = P j (D i b f))
    (l : List I) (i : I) (hi : i ∉ l) (b : B) (f : E) :
    D i b (remainder P l f) = remainder P l (D i b f) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.mem_cons,not_or] at hi
    rw [remainder,remainder,map_sub,h i j hi.1,ih hi.2]

/-- The analytic hypotheses only involve one label at a time, except
for the commutation of a derivative with a different Taylor operator. -/
structure Model (m : ℕ) (ev : E → X → ℝ) (path : I → X → ℝ → X) (dir : I → X → B) : Prop where
  faithful : Function.Injective ev
  endpoint : ∀ i x, path i x 1 = x
  smooth : ∀ i x f, ContDiffOn ℝ (m+1) (ev f ∘ path i x) (Icc 0 1)
  taylor : ∀ i x f, ev (P i f) x = taylorWithinEval (ev f ∘ path i x) m (Icc 0 1) 0 1
  derivative : ∀ i x f t, t ∈ Ioo (0:ℝ) 1 →
    iteratedDeriv (m+1) (ev f ∘ path i x) t = ev (D i (dir i x) f) (path i x t)
  zero : ∀ x, ev 0 x = 0
  swap : ∀ i j, i ≠ j → ∀ b f, D i b (P j f) = P j (D i b f)

variable {P D} {m : ℕ} {ev : E → X → ℝ} {path : I → X → ℝ → X} {dir : I → X → B}
    (M : Model P D m ev path dir)
include M

theorem Model.exact_one (i : I) (f : E) (h : ∀ b, D i b f = 0) : f = P i f := by
  apply M.faithful
  funext x
  obtain ⟨t,ht,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv zero_lt_one (M.smooth i x f)
  rw [M.derivative i x f t ht,h,M.zero,zero_mul,zero_div,Function.comp_apply,M.endpoint] at he
  rw [M.taylor]
  exact sub_eq_zero.mp he

theorem Model.vanish (l : List I) (hn : l.Nodup) (f : E)
    (h : ∀ b, mixed D b l f = 0) [Nonempty B] : remainder P l f = 0 := by
  classical
  induction l generalizing f with
  | nil => exact h (fun _ => Classical.arbitrary B)
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hn
    rw [remainder,sub_eq_zero]
    apply M.exact_one
    intro b
    rw [commute P D M.swap l i hi]
    apply ih hl
    intro c
    have he := h (Function.update c i b)
    rw [mixed,Function.update_self] at he
    rw [← mixed_congr D l (Function.update c i b) c _ (D i b f)]
    · exact he
    · intro j hj
      exact Function.update_of_ne (by rintro rfl; contradiction) _ _

/-- Every summand in the resulting finite linear combination belongs
to the image of a Taylor operator in at least one of the active labels. -/
theorem Model.reduce [Nonempty B] (l : List I) (hn : l.Nodup) (f : E)
    (h : ∀ b, mixed D b l f = 0) :
    f ∈ ⨆ i ∈ l, LinearMap.range (P i) := by
  have aux (t : List I) (ht : ∀ i ∈ t, i ∈ l) :
      f - remainder P t f ∈ ⨆ i ∈ l, LinearMap.range (P i) := by
    induction t with
    | nil => simp only [remainder,sub_self,Submodule.zero_mem]
    | cons i t ih =>
      rw [remainder,sub_sub_eq_add_sub,add_sub_right_comm]
      apply Submodule.add_mem
      · exact ih fun j hj => ht j (List.mem_cons_of_mem i hj)
      · have hi : LinearMap.range (P i) ≤ ⨆ j ∈ l, LinearMap.range (P j) :=
          le_iSup_of_le i (le_iSup_of_le (ht i List.mem_cons_self) le_rfl)
        exact hi ⟨_,rfl⟩
  simpa only [M.vanish l hn f h,sub_zero] using aux l (fun _ => id)

end SliceTaylor
#print axioms SliceTaylor.Model.exact_one
#print axioms SliceTaylor.Model.vanish
#print axioms SliceTaylor.Model.reduce
