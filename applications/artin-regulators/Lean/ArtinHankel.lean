import ArtinMoments

/-! Simultaneously avoid all singular moment matrices by restricting
their determinants to rational affine lines. -/
open Filter Module
open scoped Classical
noncomputable section
namespace ArtinRegulators.Squares
set_option maxHeartbeats 1500000
variable {F : Type} [Field F] [CharZero F]

namespace Moment
open Polynomial Matrix

def blend (g h : Dual ℚ F) (t : ℚ) : Dual ℚ F := (1-t) • g + t • h

theorem along (g h : Dual ℚ F) (w v : F) (k : ℕ)
    (he : (gram g w v k).det ≠ 0 ∨ (gram h w v k).det ≠ 0) :
    ∀ᶠ t : ℚ in cofinite, (gram (blend g h t) w v k).det ≠ 0 := by
  let P : Matrix (Fin k) (Fin k) ℚ[X] := Matrix.of fun i j =>
    (1-X) * C (gram g w v k i j) + X * C (gram h w v k i j)
  have hp (t : ℚ) : P.det.eval t = (gram (blend g h t) w v k).det := by
    change evalRingHom t P.det = _
    rw [RingHom.map_det]
    apply congrArg Matrix.det
    ext i j
    change (P i j).eval t = _
    simp [P,gram,blend]
    exact mul_comm _ _
  have hn : P.det ≠ 0 := by
    intro hz
    rcases he with e|e
    · exact e (by simpa [blend,hz] using (hp 0).symm)
    · exact e (by simpa [blend,hz] using (hp 1).symm)
  apply eventually_cofinite.mpr
  refine (finite_setOf_isRoot hn).subset ?_
  intro t ht
  change P.det.eval t = 0
  rw [hp]
  exact not_ne_iff.mp ht

theorem jointly {I : Type} (s : Finset I) (w : F) (v : I → F) (k : I → ℕ)
    (h : ∀ i, ∃ g : Dual ℚ F, (gram g w (v i) (k i)).det ≠ 0) :
    ∃ g : Dual ℚ F, ∀ i ∈ s, (gram g w (v i) (k i)).det ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨g,hg⟩ := ih
    obtain ⟨f,hf⟩ := h i
    have e : ∀ᶠ t : ℚ in cofinite, ∀ j ∈ insert i s,
        (gram (blend g f t) w (v j) (k j)).det ≠ 0 := by
      apply (eventually_all_finset _).mpr
      intro j hj
      apply along
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact Or.inr hf
      · exact Or.inl (hg j hj)
    obtain ⟨t,ht⟩ := e.exists
    exact ⟨_,ht⟩

def Regular (g : Dual ℚ F) (w : F) : Prop :=
  ∀ k < degree w, (gram g w 1 (k+1)).det ≠ 0 ∧ (gram g w w (k+1)).det ≠ 0

theorem regular {w : F} (hw : w ≠ 0) : ∃ g : Dual ℚ F, Regular g w := by
  let I := Bool × Fin (degree w)
  let v : I → F := fun i => if i.1 then w else 1
  have he (i : I) : ∃ g : Dual ℚ F, (gram g w (v i) (i.2.val+1)).det ≠ 0 :=
    witness i.2.isLt (by unfold v; split <;> simp [hw])
  obtain ⟨g,hg⟩ := jointly Finset.univ w v (fun i => i.2.val+1) he
  exact ⟨g,fun k hk => ⟨hg (false,⟨k,hk⟩) (Finset.mem_univ _),
    hg (true,⟨k,hk⟩) (Finset.mem_univ _)⟩⟩

theorem detect {w v x : F} {k : ℕ} {g : Dual ℚ F} (h : (gram g w v k).det ≠ 0)
    (hx : x ∈ powers w k) (he : ∀ i < k, g (v * (w^i*x)) = 0) : x = 0 := by
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hx
  have hc : gram g w v k *ᵥ c = 0 := by
    funext i
    have e := he i.val i.isLt
    simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,← mul_assoc] at e
    simp only [Matrix.mulVec,dotProduct,gram,Matrix.of_apply,pow_add,Pi.zero_apply]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) e
    rw [smul_eq_mul,mul_comm,← mul_assoc]
  rw [Matrix.eq_zero_of_mulVec_eq_zero h hc]
  simp

end Moment
end ArtinRegulators.Squares
#print axioms ArtinRegulators.Squares.Moment.regular
#print axioms ArtinRegulators.Squares.Moment.detect
