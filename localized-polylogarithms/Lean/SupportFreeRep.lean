import SupportFree
import SupportInductionRep
import ZagierSmooth

/-!
# Coefficients in the free logarithmic coordinates

The active labels of a term are precisely its support minus the frozen
labels. Flattening each vector preserves the sup norm. Consequently a
smooth term gives a continuous coefficient on the full contracted ball,
even when the support has no active labels.
-/
noncomputable section
open NumberField DirectBox Metric Finset FiniteANOVA SliceMollify
open SupportInduction SupportTensor
open SlicePeriods (flattenAll)
open scoped Classical
namespace SupportFree
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 520
set_option maxRecDepth 4200

variable (F : Type) [Field F] [NumberField F] {m k : ℕ}
    (e : Fin k ↪ Fin m) (s : Finset (Fin m))

def live : Finset (Fin k) := univ.filter fun l => e l ∈ s

theorem live_card (hs : fixedSet e ⊆ s) :
    (live e s).card = s.card - (fixedSet e).card := by
  rw [live,← Fintype.card_subtype,Fintype.card_congr (activeEquiv e s),
      Fintype.card_coe,card_sdiff_of_subset hs]

def project (x : X F k) (l : Active e s) := (flattenAll F).symm x l.val

theorem project_ball {r : ℝ} {x : X F k} (hx : x ∈ ball 0 r) :
    project F e s x ∈ ball 0 r := by
  rw [mem_ball_zero_iff] at hx ⊢
  refine lt_of_le_of_lt ?_ hx
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun l => ?_
  exact (norm_le_pi_norm ((flattenAll F).symm x) l.val).trans_eq
    ((flattenAll F).symm.norm_map x)

theorem project_piece {r : ℝ} {g : (Active e s → Coord F) → ℝ}
    (hg : ContinuousOn g (ball 0 r)) :
    Piece (live e s) r (fun x => g (project F e s x)) := by
  have hc : Continuous (project F e s) := continuous_pi fun l =>
    (continuous_apply l.val).comp (flattenAll F).symm.continuous
  refine Piece.coefficient (hg.comp hc.continuousOn
    (fun _ hx => project_ball F e s hx)) ?_
  intro x y he
  apply congrArg g
  funext l
  rw [project,project,SlicePeriods.flattenAll_symm_apply,SlicePeriods.flattenAll_symm_apply,
      he l.val (mem_filter.mpr ⟨mem_univ _,l.property⟩)]

variable {J : Type} {C : J → Type} [∀ j, Fintype (C j)]
    (S : ∀ j, C j → Finset (Fin m)) (g : ∀ j a, (Active e (S j a) → Coord F) → ℝ)

def rows (j : J) (x : X F k) := ∑ a, g j a (project F e (S j a) x)

theorem rows_rep {N : ℕ} {r : ℝ} (hl : ∀ j a, fixedSet e ⊆ S j a)
    (hn : ∀ j a, (S j a).card ≤ N)
    (hg : ∀ j a, ContinuousOn (g j a) (ball 0 r)) :
    Rep r (N - (fixedSet e).card) (rows F e S g) := by
  refine Rep.of_columns fun j => Column.of_sum univ
    (fun a => live e (S j a)) (fun a x => g j a (project F e (S j a) x))
    (fun a _ => ?_) (fun a _ => project_piece F e (S j a) (hg j a)) (fun _ _ => rfl)
  rw [live_card _ _ (hl j a)]
  exact Nat.sub_le_sub_right (hn j a) _

@[simp] theorem rows_flatten (j : J) (y : Fin k → Coord F) :
    rows F e S g j (flattenAll F y) = ∑ a, g j a (fun l => y l.val) := by
  refine sum_congr rfl fun a _ => congrArg (g j a) ?_
  funext l
  rw [project,LinearIsometryEquiv.symm_apply_apply]

end SupportFree
#print axioms SupportFree.live_card
#print axioms SupportFree.rows_rep
#print axioms SupportFree.rows_flatten
