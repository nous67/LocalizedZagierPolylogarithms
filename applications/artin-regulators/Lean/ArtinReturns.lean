import ArtinWalk
import ArtinRecurrence
import ArtinCommon

/-!
Odd returns for all algebraic arguments in characteristic zero.
Apply the two orthogonality conditions to w = 1/(a-1). Every pair
of steps brings in one additional factor of w, which can be absorbed
by the common projective scale of the walk.
-/
open Filter Module
open scoped Classical
noncomputable section
namespace ArtinRegulators.Squares
set_option maxHeartbeats 1500000
variable {F : Type} [Field F] [CharZero F]

open Moment

theorem even_path {a w A B : F} {k : ℕ} (hw : (a-1)*w = 1)
    (h : Paths a (2*k+2) A B) (c : ℚ) (hc : c ≠ 0) :
    Paths a (2*k+3) (w*B) (w*B+(c:F)*A) := by
  have hw' : w ≠ 0 := right_ne_zero_of_mul_eq_one hw
  have e : w * (B + (a-1)*c*A) = w*B + (c:F)*A := by
    linear_combination (c:F)*A * hw
  rw [← e]
  exact (h.next c hc).scale hw'

theorem path_pairs {a w : F} {g : Dual ℚ F} (hw : (a-1)*w = 1) (hr : Regular g w)
    (k : ℕ) (hk : k < degree w) :
    ∃ A B : F, Paths a (2*k+2) A B ∧ Orth g w 1 k A ∧ Orth g w w k B := by
  induction k with
  | zero => exact ⟨1,1,start a,initial ..,initial ..⟩
  | succ k ih =>
    obtain ⟨A,B,hp,ha,hb⟩ := ih (by omega)
    obtain ⟨c,hc,he⟩ := advance_even hr (by omega) ha hb
    obtain ⟨d,hd,ho⟩ := advance_odd hr hk hb he
    have h := (even_path hw hp c hc).next d hd
    rw [show (a-1)*(d:F)*(w*B) = (d:F)*B by linear_combination (d:F)*B * hw] at h
    rw [show 2*(k+1)+2 = 2*k+3+1 by omega]
    exact ⟨_,_,h,he,ho⟩

/-- The returning list has length exactly 2d+1, where d is the
degree of the reciprocal of a-1. -/
theorem odd_walk {a w : F} (hw : (a-1)*w = 1) (hi : IsIntegral ℚ w) :
    ∃ rs : List ℚ, 0 ∉ rs ∧ rs.length = 2*degree w + 1 ∧ (walk a rs).1 = 0 := by
  obtain ⟨g,hr⟩ := regular (right_ne_zero_of_mul_eq_one hw)
  have hd : 0 < degree w := minpoly.natDegree_pos hi
  let k := degree w - 1
  have hk : k < degree w := by unfold k; omega
  obtain ⟨A,B,hp,ha,hb⟩ := path_pairs hw hr k hk
  obtain ⟨c,hc,he⟩ := advance_even hr hk ha hb
  have hp' := even_path hw hp c hc
  rw [he.close (by unfold k; omega) hi hr] at hp'
  obtain ⟨t,rs,s,hz,hl,eq⟩ := Filter.Eventually.exists hp'
  exact ⟨rs,hz,by unfold k at hl; omega,by rw [eq]; simp⟩

theorem returns [NumberField F] (a : F) (ha : a ≠ 1) : Returns a := by
  obtain ⟨rs,hz,hl,he⟩ := odd_walk (mul_inv_cancel₀ (sub_ne_zero.mpr ha))
    (IsIntegral.of_finite ℚ _)
  exact ⟨rs,hz,by omega,he⟩

variable {V : Type} [AddCommGroup V] [Module ℚ V]

theorem square_span_number_field [NumberField F] {z : F → V} (h : Rules z)
    (hspan : Submodule.span ℚ (Set.range z) = ⊤) :
    Submodule.span ℚ (Set.range fun x : F => z (x^2)) = ⊤ :=
  square_span h hspan (fun a _ ha => returns a ha)

end ArtinRegulators.Squares
#print axioms ArtinRegulators.Squares.odd_walk
#print axioms ArtinRegulators.Squares.returns
#print axioms ArtinRegulators.Squares.square_span_number_field
