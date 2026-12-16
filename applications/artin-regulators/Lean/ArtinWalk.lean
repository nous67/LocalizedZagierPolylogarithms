import ArtinSquares

/-! Convert nonzero rational recurrence coefficients to the steps
of §4. Carry a cofinite set of possible final parameters. The pair
(A,B) records the previous and current normalized numerator. -/
open Filter Module
open scoped Classical
noncomputable section
namespace ArtinRegulators.Squares
set_option maxHeartbeats 1500000
variable {F : Type} [Field F] [CharZero F]

variable {a A B : F} {n : ℕ}

def Paths (a : F) (n : ℕ) (A B : F) : Prop :=
  ∀ᶠ t : ℚ in cofinite, ∃ (rs : List ℚ) (s : F),
    0 ∉ rs ∧ rs.length = n ∧ walk a rs = (s*B,s*(B+(a-1)*t*A))

theorem generic : ∀ᶠ t : ℚ in cofinite, t ≠ 0 ∧ t ≠ 1 := by
  apply eventually_cofinite.mpr
  exact (Set.finite_singleton 0 |>.insert 1).subset (by intro t; simp; tauto)

theorem start (a : F) : Paths a 2 1 1 := by
  unfold Paths
  filter_upwards [generic] with t ht
  have hn := sub_ne_zero.mpr (Ne.symm ht.2)
  have hn' : (1: F) - (t:F) ≠ 0 := by exact_mod_cast hn
  refine ⟨[t/(1-t),1],(1-(t:F))⁻¹,by simp [Ne.symm (div_ne_zero ht.1 hn)],rfl,?_⟩
  simp only [walk, List.foldr_cons,List.foldr_nil,step]
  push_cast
  apply Prod.ext <;> dsimp <;> field_simp <;> ring

theorem Paths.next (h : Paths a n A B) (c : ℚ) (hc : c ≠ 0) :
    Paths a (n+1) B (B+(a-1)*c*A) := by
  have hi : Function.Injective (fun t : ℚ => c/(1-t)) := by
    intro x y e
    dsimp only at e
    rw [div_eq_mul_inv,div_eq_mul_inv] at e
    have e' : 1-x = 1-y := inv_injective (mul_left_cancel₀ hc e)
    linarith
  unfold Paths at h ⊢
  filter_upwards [generic,hi.tendsto_cofinite.eventually h] with t ht hv
  obtain ⟨rs,s,hz,hl,hw⟩ := hv
  have hn := sub_ne_zero.mpr (Ne.symm ht.2)
  have hn' : (1: F) - (t:F) ≠ 0 := by exact_mod_cast hn
  refine ⟨t/(1-t)::rs,s/(1-(t:F)),by simp [hz,Ne.symm (div_ne_zero ht.1 hn)],by simp [hl],?_⟩
  rw [walk_cons,hw,step]
  push_cast
  apply Prod.ext <;> dsimp <;> field_simp <;> ring

omit [CharZero F] in
theorem Paths.scale (h : Paths a n A B) {w : F} (hw : w ≠ 0) :
    Paths a n (w*A) (w*B) := by
  unfold Paths at h ⊢
  filter_upwards [h] with t ht
  obtain ⟨rs,s,hz,hl,he⟩ := ht
  exact ⟨rs,s/w,hz,hl,by rw [he]; apply Prod.ext <;> dsimp <;> field_simp⟩

omit [CharZero F] in
theorem Paths.finish (h : Paths a n A 0) (hn : n % 2 = 1) : Returns a := by
  obtain ⟨t,rs,s,hz,hl,he⟩ := Filter.Eventually.exists h
  exact ⟨rs,hz,hl ▸ hn,by rw [he]; simp⟩

end ArtinRegulators.Squares
#print axioms ArtinRegulators.Squares.start
#print axioms ArtinRegulators.Squares.Paths.next
#print axioms ArtinRegulators.Squares.Paths.finish
