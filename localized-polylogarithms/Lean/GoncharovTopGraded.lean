import GoncharovLieDepth

/-!
# Surjection onto the shuffle quotient at a single depth

The image of the iterated cut on depth k+1 suffices for surjectivity.
The only kernel inclusion used for descent is the automatic vanishing
on depth k. Injectivity is equivalent to the reverse inclusion inside
the next filtration step.
-/
noncomputable section
open scoped Classical
namespace GoncharovCut.Coalgebra
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 390000
set_option synthInstance.maxSize 800
set_option maxRecDepth 3300

variable {F V I : Type*} [Field F] [AddCommGroup V] [Module ℚ V]
    [Fintype I] [DecidableEq I] (B : Coalgebra F V) (hi : iSupIndep B.weights)
    (wt : I → ℕ) (n k : ℕ)
    (h : Submodule.map (B.iterated hi wt n k) (B.D n (k+1)) = B.words wt n (k+1))

/-- The cut descended to the graded piece with values in the space of
bracket evaluations. -/
def gradedValues : B.gr n k →ₗ[ℚ] Shuffle.values wt n (k+1) B.K :=
  ((B.D n k).comap (B.D n (k+1)).subtype).liftQ
    (((B.iterated hi wt n k).domRestrict (B.D n (k+1))).codRestrict _
      (fun x => h.le ⟨x.val,x.property,rfl⟩))
    (by
      intro x hx
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      exact LinearMap.mem_ker.mp (B.upper wt _ (B.weights n) n (B.tests_graded hi wt) k hx))

def gradedMap : B.gr n k →ₗ[ℚ] Shuffle.model wt n (k+1) B.K :=
  (Shuffle.realize wt n (k+1) B.K (Nat.succ_pos k)).symm.toLinearMap.comp
    (B.gradedValues hi wt n k h)

theorem gradedMap_eval (x : B.D n (k+1)) :
    Shuffle.evaluate wt n (k+1) B.K (Nat.succ_pos k)
      (B.gradedMap hi wt n k h (Submodule.Quotient.mk x)) =
        B.iterated hi wt n k x.val := by
  simp only [gradedMap,Shuffle.evaluate,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  rfl

theorem gradedMap_surjective : Function.Surjective (B.gradedMap hi wt n k h) := by
  intro y
  have hy : Shuffle.evaluate wt n (k+1) B.K (Nat.succ_pos k) y ∈ B.words wt n (k+1) :=
    (Shuffle.realize wt n (k+1) B.K (Nat.succ_pos k) y).property
  obtain ⟨x,hx,he⟩ := h.ge hy
  let z : B.D n (k+1) := ⟨x,hx⟩
  refine ⟨Submodule.Quotient.mk z,
    Shuffle.faithful wt n (k+1) B.K (Nat.succ_pos k) ?_⟩
  rw [B.gradedMap_eval hi wt n k h z]
  exact he

include h in
theorem gradedSurjection :
    ∃ e : B.gr n k →ₗ[ℚ] Shuffle.model wt n (k+1) B.K, Function.Surjective e ∧
      ∀ x : B.D n (k+1), Shuffle.evaluate wt n (k+1) B.K (Nat.succ_pos k)
        (e (Submodule.Quotient.mk x)) = B.iterated hi wt n k x.val :=
  ⟨B.gradedMap hi wt n k h,B.gradedMap_surjective hi wt n k h,B.gradedMap_eval hi wt n k h⟩

theorem graded_injective_iff (e : B.gr n k →ₗ[ℚ] Shuffle.model wt n (k+1) B.K)
    (he : ∀ x : B.D n (k+1), Shuffle.evaluate wt n (k+1) B.K (Nat.succ_pos k)
      (e (Submodule.Quotient.mk x)) = B.iterated hi wt n k x.val) :
    Function.Injective e ↔
      B.D n k = LinearMap.ker (B.iterated hi wt n k) ⊓ B.D n (k+1) := by
  constructor
  · intro hinj
    refine le_antisymm (le_inf (B.upper wt _ _ n (B.tests_graded hi wt) k)
      (B.monotone_depth _ n (Nat.le_succ k))) ?_
    intro x hx
    let z : B.D n (k+1) := ⟨x,hx.2⟩
    have hz : (Submodule.Quotient.mk z : B.gr n k) = 0 := by
      apply hinj
      apply Shuffle.faithful wt n (k+1) B.K (Nat.succ_pos k)
      rw [he z,map_zero,map_zero]
      exact LinearMap.mem_ker.mp hx.1
    have hm : z ∈ (B.D n k).comap (B.D n (k+1)).subtype := (Submodule.Quotient.mk_eq_zero _).mp hz
    exact hm
  · intro hker
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨x,rfl⟩ := ((B.D n k).comap (B.D n (k+1)).subtype).mkQ_surjective z
    change e (Submodule.Quotient.mk x) = 0 at hz
    have hx : x.val ∈ LinearMap.ker (B.iterated hi wt n k) := by
      rw [LinearMap.mem_ker,← he x,hz,map_zero]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hker.ge ⟨hx,x.property⟩)

end GoncharovCut.Coalgebra
open GoncharovCut.Coalgebra
#print axioms gradedSurjection
#print axioms graded_injective_iff
