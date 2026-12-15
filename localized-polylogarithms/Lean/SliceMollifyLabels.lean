import SliceMollifySquare
import PairWeakComponent
import FiniteANOVAFrozen

/-!
# One common mollifier for all live supports on a frozen slice

The active variables retain the exact subtype indexing of the log
representative. This includes terms with empty active support. The
space of integration, Haar measure and bump do not depend on the term.
-/
noncomputable section
open MeasureTheory Filter Metric Function NumberField Finset
open DirectBox DirectLabels FiniteANOVA SliceShift
open scoped Classical Topology Convolution ContDiff
namespace SliceMollify
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 350

variable {m k N : ℕ} (e : Fin k ↪ Fin m) (s : Finset (Fin m))

abbrev Active := {i // e i ∈ s}

def activeEquiv : Active e s ≃ ↥(s \ fixedSet e) :=
  Equiv.ofBijective
    (fun i : Active e s => ⟨e i,mem_sdiff.mpr ⟨i.property,free_not_fixed e i⟩⟩) (by
    constructor
    · intro x y h
      exact Subtype.ext (e.injective (congrArg Subtype.val h))
    · rintro ⟨j,hj⟩
      obtain ⟨hs,hf⟩ := mem_sdiff.mp hj
      have he : j ∈ univ.map e := by
        by_contra hn
        exact hf (mem_sdiff.mpr ⟨mem_univ _,hn⟩)
      obtain ⟨i,_,rfl⟩ := mem_map.mp he
      exact ⟨⟨i,hs⟩,rfl⟩)

variable (G : Groups (Fin m) (4*N+2)) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]

def activeProject :
    ↥(shifts G (fixedSet e) E) →L[ℝ] (Active e s → E) where
  toFun := fun u i => u.val (e i)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  cont := continuous_pi fun i => (continuous_apply (e i.val)).comp continuous_subtype_val

theorem active_bound (u : shifts G (fixedSet e) E) : ‖activeProject e s G u‖ ≤ ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun i => norm_le_pi_norm u.val (e i)

theorem active_split (hs : fixedSet e ⊆ s) (hn : s.card ≤ N) :
    ∃ L : (Active e s → E) →L[ℝ] ↥(shifts G (fixedSet e) E),
      RightInverse L (activeProject e s G) := by
  have hd : Disjoint (fixedSet e) (s \ fixedSet e) :=
    disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁
  let t := s \ fixedSet e
  have ht : (fixedSet e).card + t.card ≤ N := by
    rw [show t = _ from rfl,card_sdiff_of_subset hs]
    have := card_le_card hs
    omega
  have hN : letI : DecidableEq (Fin m) := fun a b => Classical.propDecidable (a = b)
            (fixedSet e ∪ t).card ≤ N := by
    letI : DecidableEq (Fin m) := fun a b => Classical.propDecidable (a = b)
    rw [card_union_of_disjoint hd]
    exact ht
  let R : (Active e s → E) →L[ℝ] (↥(s \ fixedSet e) → E) :=
    { toFun := fun z i => z ((activeEquiv e s).symm i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_pi fun _ => continuous_apply _ }
  refine ⟨(SliceShift.lift G _ _ hd hN).comp R,fun z => funext fun i => ?_⟩
  have he := congrFun (SliceShift.right_inverse G _ _ hd hN (R z)) (activeEquiv e s i)
  exact he.trans (congrArg z ((activeEquiv e s).symm_apply_apply i))

theorem coord_ball (F : Type) [Field F] [NumberField F] (I : Type) [Fintype I] :
    coordOpen F I = ball 0 1 := by
  ext x
  rw [coordOpen,Set.mem_univ_pi,mem_ball_zero_iff,pi_norm_lt_iff zero_lt_one]
  simp only [mem_ball_zero_iff]

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]
  (μ : Measure ↥(shifts G (fixedSet e) E)) [μ.IsAddHaarMeasure]

def term (ε : ℝ) (hε : 0 < ε) (g : (Active e s → E) → ℝ) :=
  average (activeProject e s G) μ (kernel ε hε) g

theorem smooth_term (hs : fixedSet e ⊆ s) (hn : s.card ≤ N)
    {ε : ℝ} (hε : 0 < ε) {g : (Active e s → E) → ℝ}
    (hg : ∀ K ⊆ ball (0 : Active e s → E) 1, IsCompact K → MemLp g 2 (volume.restrict K)) :
    ContDiffOn ℝ ∞ (term e s G μ ε hε g) (ball 0 (1 - ε)) ∧
    ∀ y ∈ ball (0 : Active e s → E) (1 - ε),
      Integrable (fun u => (kernel ε hε).normed μ u * g (y - activeProject e s G u)) μ := by
  obtain ⟨L,hL⟩ := active_split e s G (E := E) hs hn
  unfold term
  exact local_smooth (activeProject e s G (E := E)) L hL (active_bound e s G (E := E))
    μ volume hε hg

end SliceMollify
#print axioms SliceMollify.smooth_term
