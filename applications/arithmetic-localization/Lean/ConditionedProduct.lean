import PositionSystem

/-! Realize a conditional draw in the counting formula by the
position product used in the proof of (30). -/

noncomputable section
open NumberField Finset
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
namespace ArithmeticLocalization.Condition
open Frequency
variable {F I : Type} [Field F] [NumberField F] [Fintype I]

namespace System
variable (u : System I F) (p : I → Prop) (w : u.Samples)

def block : Block F where
  ι := u.Samples
  prob := u.mass
  nonneg x := prod_nonneg fun _ _ => (u.pos _ _).le
  total := by unfold mass; rw [← Fintype.prod_sum u.ν];simp [u.prob]
  event := u.event p w
  possible := by rw [u.event_mass p w]; exact prod_pos fun _ _ => u.pos _ _
  full x := ∏ i, u.z i (x i)
  fixed := ∏ i : Subtype p, u.z i.val (w i.val)
  free x := ∏ i : {j // ¬p j}, u.z i.val (u.omitFixed p w x i)
  split := u.split p w u.z

omit [NumberField F] in
theorem conditional (x : ↥(u.event p w)) :
    (u.block p w).cond x = u.freeMass p (u.omitFixed p w x) := by
  change (∏ i, u.ν i (x.val i)) / ∑ y ∈ u.event p w, u.mass y = _
  rw [u.event_mass p w,u.split p w]
  exact mul_div_cancel_left₀ _ (show u.partialMass p w ≠ 0 from
    (prod_pos (fun _ _ => u.pos _ _)).ne')

variable (t : ∀ i, u.A i → ℝ)

def weighted (i : I) : Draw F :=
  ⟨u.A i, u.z i,fun x => (u.ν i x : ℂ) * (t i x : ℂ)⟩

def mask (x : ↥(u.event p w)) := ∏ i : {j // ¬p j}, t i.val (u.omitFixed p w x i)

omit [NumberField F] in
theorem representation :
    Factors.Represents ((u.block p w).test (u.mask p w t))
      (Factors.sub (u.weighted t) (fun j => ¬p j)) := by
  refine ⟨u.omitFixed p w,fun _ => rfl,?_⟩
  intro x
  change ((((u.block p w).cond x * u.mask p w t x : ℝ)) : ℂ) =
    ∏ i : {j // ¬p j}, ((u.ν i.val (u.omitFixed p w x i)) : ℂ) *
      (t i.val (u.omitFixed p w x i) : ℂ)
  rw [u.conditional p w,freeMass,mask,Complex.ofReal_mul,Complex.ofReal_prod,
    Complex.ofReal_prod,prod_mul_distrib]

end System
end ArithmeticLocalization.Condition
#print axioms ArithmeticLocalization.Condition.System.conditional
#print axioms ArithmeticLocalization.Condition.System.representation
