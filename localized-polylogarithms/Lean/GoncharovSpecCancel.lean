import GoncharovSpecMap

/-!
# Cancellation of exceptional specialization terms

An arc reducing to a constant reappears with its endpoints exchanged as
the other child of a cut based at its final position. The two contributions
have opposite signs. This argument uses occurrences, including repeated
field elements, and does not assume that all subarcs have good reduction.
-/
noncomputable section
open CyclicSum
open scoped TensorProduct
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 2100000
variable {X Y V : Type*}

theorem split_last (L : List X) (f : List X → List X → ℚ) :
    split L f = f [] L + mark L (fun a y b => f (a++[y]) b) := by
  induction L generalizing f with
  | nil => simp [split,mark]
  | cons x xs ih =>
    rw [split,ih,mark]
    rfl

theorem split_first (L : List X) (f : List X → List X → ℚ) :
    split L f = f L [] + mark L (fun a y b => f a (y::b)) := by
  induction L generalizing f with
  | nil => simp [split,mark]
  | cons x xs ih =>
    rw [split,ih,mark]
    exact add_left_comm _ _ _

theorem exchange (L : List X) (E : List X → List X → ℚ)
    (hz : ∀ x b, E [x] b = 0)
    (he : ∀ x a y b, E (x::(a++[y])) (x::b) = E (y::x::a) (y::b)) :
    part L E = part L (fun a b => E b a) := by
  simp only [part,split_last,hz,zero_add]
  rw [root_pair L (fun x a y b => E (x::(a++[y])) (x::b))]
  simp only [he]
  congr 1
  funext x w
  have h := split_first w (fun a b => E (x::b) (x::a))
  rw [hz,zero_add,split_last] at h
  exact h.symm

theorem mark_ext (L : List X) (f g : List X → X → List X → ℚ)
    (h : ∀ a x b, a ++ x::b = L → f a x b = g a x b) : mark L f = mark L g := by
  induction L generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    rw [mark,mark,h [] x xs rfl]
    exact congrArg (_ + ·) (ih _ _ fun a y b he => h (x::a) y b (congrArg (x::·) he))

theorem split_ext (L : List X) (f g : List X → List X → ℚ)
    (h : ∀ a b, a ++ b = L → f a b = g a b) : split L f = split L g := by
  induction L generalizing f g with
  | nil => exact h [] [] rfl
  | cons x xs ih =>
    rw [split,split,h [] _ rfl]
    exact congrArg (_ + ·) (ih _ _ fun a b he => h (x::a) b (congrArg (x::·) he))

theorem part_ext (L : List X) (f g : List X → List X → ℚ)
    (h : ∀ x a b, (∀ z, z ∈ L ↔ z ∈ x::(a++b)) → f (x::a) (x::b) = g (x::a) (x::b)) :
    part L f = part L g := by
  refine mark_ext L _ _ fun u x v hL => split_ext (v++u) _ _ fun a b he => ?_
  apply h x a b
  intro z
  rw [← hL,he]
  simp only [List.mem_append,List.mem_cons]
  tauto

variable [AddCommGroup V] [Module ℚ V]
  (p : Module.Dual ℚ (V ⊗[ℚ] V))

def alt (x y : V) := p (x ⊗ₜ[ℚ] y - y ⊗ₜ[ℚ] x)

/-- The difference between a specialization and naive reduction is
supported on arcs with constant reduction. -/
theorem cancel (L : List X) (d : X → Y) (f g : List X → V)
    (hz : ∀ x, f [x] = g [x])
    (he : ∀ A, ¬ Flat A d → f A = g A)
    (hr : ∀ A j, f (A.rotate j) = f A)
    (hr' : ∀ A j, g (A.rotate j) = g A)
    (hs : ∀ x y b, d x = d y → g (x::b) = g (y::b))
    (hn : ¬ Flat L d) :
    part L (fun a b => alt p (f a) (f b)) = part L (fun a b => alt p (g a) (g b)) := by
  let E := fun a b => alt p (f a - g a) (g b)
  have hE : part L E = part L (fun a b => E b a) := by
    apply exchange
    · intro x b
      simp [E,hz,alt]
    · intro x a y b
      have hcyc (u : List X → V) (hu : ∀ A j, u (A.rotate j) = u A) :
          u (y::x::a) = u (x::(a++[y])) := by
        simpa only [List.rotate_cons_succ,List.rotate_zero,List.cons_append] using
          (hu (y::x::a) 1).symm
      simp only [E,hcyc f hr,hcyc g hr']
      by_cases ha : Flat (x::(a++[y])) d
      · rw [hs x y b (ha x (by simp) y (by simp))]
      · rw [he _ ha]
        simp [alt]
  have h₁ : part L (fun a b => alt p (f a) (f b)) =
      part L (fun a b => alt p (g a) (g b) + E a b - E b a) := by
    apply part_ext
    intro x a b hall
    have h : ¬ Flat (x::a) d ∨ ¬ Flat (x::b) d := by
      by_contra! hp
      apply hn
      have hx (z : X) (hz : z ∈ L) : d z = d x := by
        have hh := (hall z).mp hz
        simp only [List.mem_cons,List.mem_append] at hh
        rcases hh with rfl | hh | hh
        · rfl
        · exact hp.1 _ (by simp [hh]) _ (by simp)
        · exact hp.2 _ (by simp [hh]) _ (by simp)
      exact fun z hz w hw => (hx z hz).trans (hx w hw).symm
    rcases h with h | h <;> simp only [E,he _ h,alt,TensorProduct.sub_tmul,
      TensorProduct.tmul_sub,map_sub] <;> ring
  rw [h₁,part_sub,part_add,hE,add_sub_cancel_right]

end GoncharovCut.Presentation.Spec
#print axioms GoncharovCut.Presentation.Spec.exchange
#print axioms GoncharovCut.Presentation.Spec.cancel
