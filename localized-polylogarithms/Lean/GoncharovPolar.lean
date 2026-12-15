import DirectSymbolPowers
import GoncharovLeading

/-!
# First polarization of the diagonal exterior-tensor span

The linear coefficient of the shifted generator is a sum of k single
replacements in the tensor tail and one replacement in the exterior pair.
Finite interpolation extracts that coefficient without a dimension bound.
-/
noncomputable section
open Finset DirectSymbol GoncharovLeading
open scoped Classical TensorProduct

namespace GoncharovKoszul
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 260000

variable {V Z : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup Z] [Module ℝ Z]

def B (V : Type*) [AddCommGroup V] [Module ℝ V] (k : ℕ) : Submodule ℝ (Bottom V k) :=
  Submodule.span ℝ (Set.range fun x : V × V => bottom k x.1 x.2)

private def row (k : ℕ) : Fin (k+1+1) := ⟨1,by omega⟩

private theorem extract_tail (k : ℕ) (H : MultilinearMap ℝ (fun _ : Fin k => V) Z)
    (p v : V) (m : ℕ) (hm : m ≤ 1) :
    (∑ i, weights node (row k) i • ((node i)^m • H (fun _ => p + node i • v))) =
      ∑ S : Finset (Fin k), if m + S.card = 1 then
        H (S.piecewise (fun _ => v) (fun _ => p)) else 0 := by
  simp only [expand H, Finset.smul_sum, smul_smul, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  have hs : S.card ≤ k := by simpa using S.card_le_univ
  simp only [mul_assoc, ← pow_add, ← Finset.sum_smul]
  rw [moment node node_injective (row k) (m + S.card) (by omega)]
  simp [row, ite_smul]

private theorem extract_single (k : ℕ) (H : MultilinearMap ℝ (fun _ : Fin k => V) Z)
    (p v : V) :
    (∑ i, weights node (row k) i • H (fun _ => p + node i • v)) =
      ∑ j, H (Function.update (fun _ => p) j v) := by
  have h := extract_tail k H p v 0 (by omega)
  simp only [pow_zero, one_smul, zero_add] at h
  have hf : univ.filter (fun S : Finset (Fin k) => S.card = 1) =
      univ.image (fun j : Fin k => ({j} : Finset (Fin k))) := by
    ext S
    simp [Finset.card_eq_one, eq_comm]
  rw [h, ← sum_filter, hf, sum_image]
  · simp only [piecewise_singleton]
  · intro i _ j _ hij
    simpa using hij

private theorem extract_const (k : ℕ) (H : MultilinearMap ℝ (fun _ : Fin k => V) Z)
    (p v : V) :
    (∑ i, weights node (row k) i • (node i • H (fun _ => p + node i • v))) =
      H (fun _ => p) := by
  have h := extract_tail k H p v 1 le_rfl
  simp only [pow_one] at h
  rw [h, sum_eq_single_of_mem ∅ (mem_univ _)]
  · simp
  · intro S _ hs
    have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
    exact if_neg (by omega)

private theorem wedge_shift (u p v : V) (t : ℝ) :
    exteriorPower.ιMulti ℝ 2 ![u,p + t • v] =
      exteriorPower.ιMulti ℝ 2 ![u,p] + t • exteriorPower.ιMulti ℝ 2 ![u,v] := by
  have h (x : V) : Function.update ![u,p] (1 : Fin 2) x = ![u,x] := by
    funext i
    fin_cases i <;> simp
  rw [← h (p + t • v), AlternatingMap.map_update_add, AlternatingMap.map_update_smul, h p, h v]

theorem polarization_all (k : ℕ) (u v p : V) :
    (exteriorPower.ιMulti ℝ 2 ![u,p] ⊗ₜ[ℝ] (∑ i : Fin k,
      PiTensorProduct.tprod ℝ (s := fun _ : Fin k => V) (Function.update (fun _ : Fin k => p) i v))) +
    (exteriorPower.ιMulti ℝ 2 ![u,v] ⊗ₜ[ℝ] DirectSymbol.pure k p) ∈ B V k := by
  have h : (∑ i, weights node (row k) i • bottom k u (p + node i • v)) ∈ B V k :=
    (B V k).sum_mem fun i _ => (B V k).smul_mem _
      (Submodule.subset_span ⟨(u,p + node i • v),rfl⟩)
  simp only [bottom, wedge_shift, TensorProduct.add_tmul, TensorProduct.smul_tmul,
    smul_add, ← TensorProduct.tmul_smul, Finset.sum_add_distrib, ← TensorProduct.tmul_sum] at h
  unfold DirectSymbol.pure at h ⊢
  rw [extract_single, extract_const] at h
  exact h

theorem polarization (k : ℕ) (u v p : V) :
    (exteriorPower.ιMulti ℝ 2 ![u,p] ⊗ₜ[ℝ] (∑ i : Fin (k+1),
      PiTensorProduct.tprod ℝ (s := fun _ : Fin (k+1) => V)
        (Function.update (fun _ : Fin (k+1) => p) i v))) +
    (exteriorPower.ιMulti ℝ 2 ![u,v] ⊗ₜ[ℝ] DirectSymbol.pure (k+1) p) ∈ B V (k+1) :=
  polarization_all (k+1) u v p

end GoncharovKoszul

#print axioms GoncharovKoszul.polarization_all
#print axioms GoncharovKoszul.polarization

