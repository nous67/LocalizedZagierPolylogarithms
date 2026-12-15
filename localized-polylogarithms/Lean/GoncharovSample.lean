import ZagierSpan

/-!
# A finite grid extracts a simultaneous row, even off the solution set

The argument is independent of any regulator or depth assertion. All
degrees through N may occur in one row of a single vector-valued column.
-/
noncomputable section
open Finset Module RestrictionRank
open scoped Classical
namespace GoncharovSample
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 280000

variable {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]
    {N : ℕ} {J : Type} [Fintype J]

abbrev Rows (N : ℕ) (J E V : Type*) [AddCommGroup E] [Module ℝ E]
    [AddCommGroup V] [Module ℝ V] :=
  J → ∀ i : Fin (N+1), MultilinearMap ℝ (fun _ : Fin i.val => E) V

def eval (H : Rows N J E V) (j : J) (x : E) := ∑ i, H j i (fun _ => x)

theorem extract {I : Type} [Fintype I] (α : I → Type) [∀ l, Fintype (α l)]
    {X : Type} [Fintype X] (i₀ : I)
    (W : Submodule ℝ V) (H : Rows N J E V)
    (p : ∀ l, α l → E) (c : E) (pr : X → ∀ l, α l) (tests : X → J → ℝ)
    (res : Restriction (SymbolRows.small α N) pr tests)
    (sample : ∀ x, (∑ j, tests x j • eval H j (c + ∑ l, p l (pr x l))) ∈ W)
    (t : ∀ l, α l) (j : J) : eval H j (c + ∑ l, p l (t l)) ∈ W := by
  let G := fun j (v : ∀ l, α l) => eval H j (c + ∑ l, p l (v l))
  have hs (φ : Dual ℝ V) (j : J) : (fun t => φ (G j t)) ∈ SymbolRows.small α N := by
    have he : (fun t => φ (G j t)) =
        ∑ i : Fin (N+1), fun t => φ (H j i (fun _ => c + ∑ l, p l (t l))) := by
      funext t
      simp only [G,eval,map_sum,Finset.sum_apply]
    rw [he]
    apply Submodule.sum_mem
    intro i _
    exact SymbolRows.affine α N i₀ c p (Nat.le_of_lt_succ i.isLt) (H j i) φ
  obtain ⟨a,ha⟩ := ZagierSpan.interpolate _ _ _ res G hs
    (fun x => ∑ k, tests x k • G k (pr x)) (fun _ => rfl) t (Pi.single j 1)
  have hb : ∑ k, ((Pi.single j 1 : J → ℝ) k) • G k t = G j t := by
    rw [sum_eq_single_of_mem j (mem_univ j)]
    · simp
    · intro k _ h
      rw [Pi.single_eq_of_ne h,zero_smul]
  change G j t ∈ W
  rw [← hb,← ha]
  exact W.sum_mem (fun x _ => W.smul_mem _ (sample x))

/-- One direction and one common grid for the N+1 shifts of that direction.
Different directions are allowed to use different grids. -/
structure Grid (W : Submodule ℝ V) (H : Rows N J E V) (x : E) where
  I : Type
  [fi : Fintype I]
  i₀ : I
  α : I → Type
  [fa : ∀ l, Fintype (α l)]
  t : ∀ l, α l
  p : ∀ l, α l → E
  X : Fin (N+1) → Type
  [fx : ∀ k, Fintype (X k)]
  pr : ∀ k, X k → ∀ l, α l
  tests : ∀ k, X k → J → ℝ
  res : ∀ k, Restriction (SymbolRows.small α N) (pr k) (tests k)
  sample : ∀ k y, (∑ j, tests k y j • eval H j
    (((k.val:ℝ)+1) • x + ∑ l, p l (pr k y l))) ∈ W

attribute [instance] Grid.fi Grid.fa Grid.fx

theorem Grid.row {W : Submodule ℝ V} {H : Rows N J E V} {x : E}
    (g : Grid W H x) (j : J) :
    ∃ u : E, ∀ k : Fin (N+1), eval H j (u + ((k.val:ℝ)+1) • x) ∈ W := by
  refine ⟨∑ l, g.p l (g.t l),fun k => ?_⟩
  rw [add_comm]
  exact extract g.α g.i₀ W H g.p _ (g.pr k) (g.tests k) (g.res k) (g.sample k) g.t j

end GoncharovSample
#print axioms GoncharovSample.extract
#print axioms GoncharovSample.Grid.row
