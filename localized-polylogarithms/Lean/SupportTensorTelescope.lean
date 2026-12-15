import SupportTensorVanish
import SupportTensorPiece

/-!
# Telescoping the interpolation remainders

Each label contributes a single finite sum of explicit polynomial
pieces. The current remainder still has the original support bound,
so no projection on an already reduced term is required.
-/
noncomputable section
open Finset Filter Metric SupportDifference
open scoped Classical Topology
namespace SupportTensor
set_option maxHeartbeats 1400000

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {T : Finset I} {r : ℝ} {M : ℕ} {f : Space I J → ℝ}

theorem nodes (hr : 0 < r) (M : ℕ) :
    ∃ v : Fin (M+1) → ℝ, Function.Injective v ∧ ∀ a, v a ∈ Set.Ioo (-r) r := by
  letI := Set.Ioo.infinite (neg_lt_self hr)
  let e := Infinite.natEmbedding ↥(Set.Ioo (-r) r)
  exact ⟨fun a => (e a.val).val, fun _ _ h => Fin.ext (e.injective (Subtype.ext h)),
    fun a => (e a.val).property⟩

theorem Piece.telescope (hf : Piece T r f) (v : Fin (M+1) → ℝ)
    (hp : ∀ i ∈ T, ∀ g : Space I J → ℝ, Piece T r g → Piece (T.erase i) r (tensor v i g))
    (l : List I) (hl : ∀ i ∈ l, i ∈ T) :
    ∃ g : I → Space I J → ℝ, (∀ i ∈ T, Piece (T.erase i) r (g i)) ∧
      ∀ x, f x - remainder v l f x = ∑ i ∈ T, g i x := by
  induction l generalizing f with
  | nil =>
    exact ⟨fun _ => 0,fun _ _ => Piece.zero,by simp [remainder]⟩
  | cons i l ih =>
    have hi := hl i List.mem_cons_self
    have hi' := hp i hi f hf
    have hr := hf.sub (hi'.mono (erase_subset i T))
    obtain ⟨g,hg,he⟩ := ih hr (fun j hj => hl j (List.mem_cons_of_mem i hj))
    refine ⟨fun j => (if j = i then tensor v i f else 0) + g j,?_,?_⟩
    · intro j hj
      apply Piece.add _ (hg j hj)
      split
      · subst j; exact hi'
      · exact Piece.zero
    intro x
    simp only [Pi.add_apply,sum_add_distrib,ite_apply,Pi.zero_apply,sum_ite_eq',if_pos hi,
      ← he,remainder,Pi.sub_apply]
    ring

variable [Nonempty J]

theorem Piece.reduce_with (hf : Piece T r f) (hr : 0 < r)
    (h : Local T (M+1) r f)
    (hp : ∀ (v : Fin (M+1) → ℝ), (∀ a, v a ∈ Set.Ioo (-r) r) →
      ∀ i ∈ T, ∀ g : Space I J → ℝ, Piece T r g → Piece (T.erase i) r (tensor v i g)) :
    ∃ g : I → Space I J → ℝ, (∀ i ∈ T, Piece (T.erase i) r (g i)) ∧
      ∀ x ∈ ball 0 r, f x = ∑ i ∈ T, g i x := by
  obtain ⟨v,hv,hn⟩ := nodes hr M
  obtain ⟨g,hg,he⟩ := hf.telescope v (hp v hn) T.toList (fun _ => mem_toList.mp)
  refine ⟨g,hg,?_⟩
  intro x hx
  rw [← he,vanish v hv hr hn hf.continuousOn T h x hx,sub_zero]

end SupportTensor
#print axioms SupportTensor.Piece.telescope
#print axioms SupportTensor.Piece.reduce_with
