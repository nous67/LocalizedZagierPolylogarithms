import GoncharovSimultaneous
import DirectSymbolPowers

/-!
# The tensor rows for simultaneous generation

A bottom block is indexed by its total weight. A period block is indexed
by its test and its remaining tensor degree. Unused coordinates are zero.
The ambient product uses ordinary tensors. Only the diagonal values of
the rows are needed to describe the generated subspace.
-/

noncomputable section
open NumberField PeriodCriterion DirectSymbol GoncharovSample Finset
open scoped Classical TensorProduct
namespace GoncharovTensor

set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 450000
set_option synthInstance.maxSize 620
set_option maxRecDepth 3900

section Forms
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def bottomLinear (n : ℕ) (p : E) : E →ₗ[ℝ] Bottom E n where
  toFun q := bottom n q p
  map_add' q q' := by
    unfold bottom
    rw [AlternatingMap.map_vecCons_add, TensorProduct.add_tmul]
  map_smul' c q := by
    unfold bottom
    rw [AlternatingMap.map_vecCons_smul, TensorProduct.smul_tmul']
    rfl

def bottomAt : (r : ℕ) → MultilinearMap ℝ (fun _ : Fin r => E × E) (Bottom E (r-2))
  | 0 => 0
  | 1 => 0
  | n+2 => bottomForm n

theorem bottomAt_diag (r : ℕ) (q p : E) :
    bottomAt r (fun _ => (q,p)) = if 2 ≤ r then bottom (r-2) q p else 0 := by
  match r with
  | 0 => simp [bottomAt]
  | 1 => simp [bottomAt]
  | n+2 =>
    rw [if_pos (by omega)]
    exact bottomForm_diag n q p

end Forms

variable (F : Type) [Field F] [NumberField F] (i : ℕ)

abbrev Deg (i : ℕ) := Fin (i+2+1)
abbrev Bottoms := ∀ r : Deg i, Bottom (RealLog F) (r.val-2)
abbrev Tensors := ∀ r : Deg i, TensorPower ℝ r.val (RealLog F)
abbrev Target := Bottoms F i × (PeriodCriterion.Index F i → Tensors F i)

def base : PeriodCriterion.Index F i := Sum.inl none

def weight : PeriodCriterion.Index F i → ℕ
  | .inl none => 0
  | .inl (some ⟨m,_⟩) => m.val + 2
  | .inr _ => i+2

def putBottom (r : Deg i) : Bottom (RealLog F) (r.val-2) →ₗ[ℝ] Target F i :=
  (LinearMap.inl ℝ (Bottoms F i) _).comp
    (LinearMap.single ℝ (fun k : Deg i => Bottom (RealLog F) (k.val-2)) r)

def putTail (j : PeriodCriterion.Index F i) (r : Deg i) :
    TensorPower ℝ r.val (RealLog F) →ₗ[ℝ] Target F i :=
  (LinearMap.inr ℝ (Bottoms F i) _).comp
    ((LinearMap.single ℝ (fun _ : PeriodCriterion.Index F i => Tensors F i) j).comp
      (LinearMap.single ℝ (fun k : Deg i => TensorPower ℝ k.val (RealLog F)) r))

def rows : Rows (i+2) (PeriodCriterion.Index F i) (RealLog F × RealLog F) (Target F i) :=
  fun j r =>
    if j = base F i then (putBottom F i r).compMultilinearMap (bottomAt r.val)
    else if weight F i j + r.val ≤ i+2 then
      (putTail F i j r).compMultilinearMap (tailForm r.val)
    else 0

omit [NumberField F] in
theorem rows_diag (j : PeriodCriterion.Index F i) (r : Deg i) (q p : RealLog F) :
    rows F i j r (fun _ => (q,p)) =
      if j = base F i then putBottom F i r (if 2 ≤ r.val then bottom (r.val-2) q p else 0)
      else if weight F i j + r.val ≤ i+2 then putTail F i j r (pure r.val p) else 0 := by
  by_cases hj : j = base F i
  · simp only [rows, if_pos hj, LinearMap.compMultilinearMap_apply, bottomAt_diag]
  · simp only [rows, if_neg hj]
    split <;> simp only [LinearMap.compMultilinearMap_apply, tailForm_diag, MultilinearMap.zero_apply]

omit [NumberField F] in
theorem affine : ∀ j r, Goncharov.AffineFirst (rows F i j r) := by
  intro j r p
  by_cases hj : j = base F i
  · by_cases hr : 2 ≤ r.val
    · let L := (putBottom F i r).comp (bottomLinear (r.val-2) p)
      refine ⟨L, fun q => ?_⟩
      rw [rows_diag, rows_diag, if_pos hj, if_pos hj, if_pos hr, if_pos hr]
      change L q = L 0 + L q
      rw [map_zero, zero_add]
    · exact ⟨0, fun q => by simp only [rows_diag,if_pos hj,if_neg hr,LinearMap.zero_apply,add_zero]⟩
  · exact ⟨0, fun q => by simp only [rows_diag,if_neg hj,LinearMap.zero_apply,add_zero]⟩

theorem column_bottom (x : F) (r : Deg i) :
    (Goncharov.column F i (canonical F) (rows F i) x).1 r =
      if 2 ≤ r.val then bottom (r.val-2) (logValue (canonical F) (1-x)) (logValue (canonical F) x)
      else 0 := by
  simp only [Goncharov.column, GoncharovSample.eval, Prod.fst_sum, Prod.smul_fst,
    Finset.sum_apply, Pi.smul_apply, rows_diag]
  rw [sum_eq_single_of_mem (base F i) (mem_univ _)]
  · rw [sum_eq_single_of_mem r (mem_univ _)]
    · simp [putBottom,tests,base,coefficient]
    · intro t _ ht
      simp [putBottom, Ne.symm ht]
  · intro j _ hj
    simp only [if_neg hj]
    suffices (∑ t : Deg i, (if weight F i j + t.val ≤ i+2 then
        putTail F i j t (pure t.val (logValue (canonical F) x)) else 0).1 r) = 0 by
      rw [this,smul_zero]
    apply sum_eq_zero
    intro t _
    split <;> simp [putTail]

theorem column_tail (x : F) (j : PeriodCriterion.Index F i) (r : Deg i) :
    (Goncharov.column F i (canonical F) (rows F i) x).2 j r =
      if j ≠ base F i ∧ weight F i j + r.val ≤ i+2 then
        tests F i id x j • pure r.val (logValue (canonical F) x) else 0 := by
  simp only [Goncharov.column, GoncharovSample.eval, Prod.snd_sum, Prod.smul_snd,
    Finset.sum_apply, Pi.smul_apply, rows_diag]
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · rw [sum_eq_single_of_mem r (mem_univ _)]
    · by_cases hj : j = base F i
      · simp [hj,putBottom]
      · by_cases hr : weight F i j + r.val ≤ i+2 <;> simp [hj,hr,putTail]
    · intro t _ ht
      split_ifs <;> simp [putBottom,putTail,Ne.symm ht]
  · intro k _ hk
    apply smul_eq_zero_of_right
    apply sum_eq_zero
    intro t _
    split_ifs <;> simp [putBottom,putTail,Ne.symm hk]

end GoncharovTensor

#print axioms GoncharovTensor.rows_diag
#print axioms GoncharovTensor.affine
#print axioms GoncharovTensor.column_bottom
#print axioms GoncharovTensor.column_tail
