import GoncharovProduct
import GoncharovGeneration

/-!
# Affine dependence on the first logarithm

For a finite list of directions use one grid with first coordinate zero,
and one per direction with that term copied to the first coordinate.
The nodes can change with the grid. In the arithmetic construction this
allows negative exponents at the single direction put in the denominator.
-/
noncomputable section
open Finset GoncharovLeading GoncharovSample
open scoped Classical
namespace Goncharov
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4000

variable {N d m : ℕ} {E V : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup V] [Module ℝ V]

def AffineFirst (H : MultilinearMap ℝ (fun _ : Fin d => E × E) V) : Prop :=
  ∀ p : E, ∃ L : E →ₗ[ℝ] V, ∀ q, H (fun _ => (q,p)) = H (fun _ => (0,p)) + L q

def direction (v : Fin m → E) (j : Option (Fin m)) (i : Fin m) : E × E :=
  (if j = some i then v i else 0,v i)

def AffineGrids (N : ℕ) (S : Set (E × E)) : Prop :=
  ∀ q p : E, ∃ (m : ℕ) (v : Fin m → E) (a b : Fin m → ℝ),
    q = ∑ i, a i • v i ∧ p = ∑ i, b i • v i ∧
    ∀ j : Option (Fin m), ∃ t : Fin m → Fin (N+1) → ℝ, (∀ i, Function.Injective (t i)) ∧
      ∀ k : Fin m → Fin (N+1), (∑ i, t i (k i) • direction v j i) ∈ S

theorem direction_none (v : Fin m → E) (a : Fin m → ℝ) :
    (∑ i, a i • direction v none i) = (0,∑ i, a i • v i) := by
  ext <;> simp [direction,Prod.fst_sum,Prod.snd_sum]

theorem direction_some (v : Fin m → E) (a : Fin m → ℝ) (j : Fin m) :
    (∑ i, a i • direction v (some j) i) = (a j • v j,∑ i, a i • v i) := by
  ext <;> simp [direction,Prod.fst_sum,Prod.snd_sum,smul_ite]

variable (W : Submodule ℝ V) (H : MultilinearMap ℝ (fun _ : Fin d => E × E) V)
    (hd : d ≤ N) (ha : AffineFirst H)

include ha in
theorem cancel_axis (v : Fin m → E) (i : Fin m)
    (hz : ∀ c : Fin m → ℝ, H (fun _ => (0,∑ l, c l • v l)) ∈ W)
    (hi : ∀ c : Fin m → ℝ, H (fun _ => (c i • v i,∑ l, c l • v l)) ∈ W)
    (b : Fin m → ℝ) : H (fun _ => (v i,∑ l, b l • v l)) ∈ W := by
  have hne (c : Fin m → ℝ) (hc : c i ≠ 0) :
      H (fun _ => (v i,∑ l, c l • v l)) ∈ W := by
    obtain ⟨L,hL⟩ := ha (∑ l, c l • v l)
    have hh := hi c
    rw [hL,map_smul] at hh
    have hv := W.smul_mem (c i)⁻¹ ((W.add_mem_iff_right (hz c)).mp hh)
    rw [inv_smul_smul₀ hc] at hv
    rw [hL]
    exact W.add_mem (hz c) hv
  by_cases hbi : b i = 0
  · let u : E × E := (v i,∑ l, b l • v l)
    let x : E × E := (0,v i)
    have hs (k : Fin (d+1)) : H (fun _ => u + node k • x) ∈ W := by
      let c := b + Pi.single i (node k)
      have hc : c i ≠ 0 := by simp [c,hbi,node]; positivity
      have he : u + node k • x = (v i,∑ l, c l • v l) := by
        ext <;> simp [u,x,c,add_smul,sum_add_distrib,Pi.single_apply,ite_smul]
      rw [he]
      exact hne c hc
    simpa [u] using line_grid W H le_rfl u x node node_injective hs 0
  · exact hne b hbi

include hd ha in
theorem affine_grid (S : Set (E × E)) (hs : AffineGrids N S)
    (h : ∀ x ∈ S, H (fun _ => x) ∈ W) : ∀ x, H (fun _ => x) ∈ W := by
  rintro ⟨q,p⟩
  obtain ⟨m,v,a,b,rfl,rfl,grid⟩ := hs q p
  have hall (j : Option (Fin m)) (c : Fin m → ℝ) :
      H (fun _ => ∑ i, c i • direction v j i) ∈ W := by
    obtain ⟨t,ht,hk⟩ := grid j
    simpa only [zero_add] using product_grid W H hd 0 (direction v j) t ht
      (fun k => by rw [zero_add]; exact h _ (hk k)) c
  have hz (c : Fin m → ℝ) : H (fun _ => (0,∑ i, c i • v i)) ∈ W := by
    rw [← direction_none]
    exact hall none c
  obtain ⟨L,hL⟩ := ha (∑ l, b l • v l)
  rw [hL,map_sum]
  refine W.add_mem (hz b) (W.sum_mem fun i _ => ?_)
  have hv := cancel_axis W H ha v i hz (fun c => by
    rw [← direction_some]
    exact hall (some i) c) b
  rw [hL] at hv
  rw [map_smul]
  exact W.smul_mem _ ((W.add_mem_iff_right (hz b)).mp hv)

theorem determines_of_affine (F : Type) [Field F] [NumberField F] (i : ℕ)
    (ℓ : Additive Fˣ →+ E) (R : Rows (i+2) (PeriodCriterion.Index F i) (E × E) V)
    (D : Set (MainData.Coeff F))
    (hR : ∀ j r, AffineFirst (R j r))
    (hg : AffineGrids (i+2) ((fun d => MainData.Coeff.offsets d ℓ) '' D)) :
    Determines F i ℓ R D := by
  intro U j r h
  refine affine_grid U (R j r) (Nat.le_of_lt_succ r.isLt) (hR j r) _ hg ?_
  rintro _ ⟨d,hd,rfl⟩
  exact h d hd

end Goncharov
#print axioms Goncharov.cancel_axis
#print axioms Goncharov.affine_grid
#print axioms Goncharov.determines_of_affine
