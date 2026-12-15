import GoncharovCutAffine

/-!
# The degree-one summand of the affine correlator presentation

The quotient by degree one is paired with the rational multiplicative
group. A length-two word denotes the logarithm of its difference, including
zero for equal vertices. A common multiplier adds its logarithm only to a
pair of distinct vertices.
-/
noncomputable section
open scoped TensorProduct Classical
namespace GoncharovCut.Presentation.Full
set_option maxHeartbeats 1300000

abbrev G (F : Type*) [Field F] := ℚ ⊗[ℤ] Additive Fˣ
variable {F : Type*} [Field F]

def log (x : F) : G F :=
  if h : x ≠ 0 then (1:ℚ) ⊗ₜ[ℤ] Additive.ofMul (Units.mk0 x h) else 0

@[simp] theorem log_zero : log (0:F) = 0 := by simp [log]

theorem log_unit (x : Fˣ) :
    log (x:F) = (1:ℚ) ⊗ₜ[ℤ] Additive.ofMul x := by
  rw [log,dif_pos x.ne_zero, show Units.mk0 (x:F) x.ne_zero = x from Units.ext rfl]

@[simp] theorem log_one : log (1:F) = 0 := by
  change log ((1 : Fˣ) : F) = 0
  rw [log_unit]
  exact TensorProduct.tmul_zero _ _

theorem log_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : log (x * y) = log x + log y := by
  rw [log,dif_pos (mul_ne_zero hx hy),log,dif_pos hx,log,dif_pos hy,
    ← TensorProduct.tmul_add,
    show Units.mk0 (x*y) (mul_ne_zero hx hy) = Units.mk0 x hx * Units.mk0 y hy from Units.ext rfl]
  rfl

@[simp] theorem log_neg_one : log (-1:F) = 0 := by
  have h : log (-1:F) + log (-1:F) = 0 := by
    rw [← log_mul (by simp) (by simp),neg_one_mul,neg_neg,log_one]
  exact (smul_eq_zero.mp (show (2:ℚ) • log (-1:F) = 0 by rw [two_smul,h])).resolve_left
    (by norm_num)

@[simp] theorem log_neg (x : F) : log (-x) = log x := by
  by_cases h : x = 0
  · simp [h]
  rw [← neg_one_mul x,log_mul (by simp) h,log_neg_one,zero_add]

theorem log_symm (x y : F) : log (x-y) = log (y-x) := by
  rw [← log_neg (x-y),neg_sub]

def line : List F → G F
  | [x,y] => log (y-x)
  | _ => 0

theorem line_ne (L : List F) (h : L.length ≠ 2) : line L = 0 := by
  match L with
  | [] | [_] | _::_::_::_ => rfl
  | [_,_] => exact (h rfl).elim

theorem line_rotate_one (L : List F) : line (L.rotate 1) = line L := by
  by_cases h : L.length = 2
  · match L with
    | [x,y] =>
      rw [List.rotate_cons_succ,List.rotate_zero]
      exact log_symm x y
    | [] | [_] | _::_::_::_ => simp at h
  · rw [line_ne _ (by rwa [List.length_rotate]),line_ne L h]

theorem line_rotate (L : List F) (j : ℕ) : line (L.rotate j) = line L := by
  induction j with
  | zero => rw [List.rotate_zero]
  | succ j ih => rw [← List.rotate_rotate,line_rotate_one,ih]

theorem line_shift (b : F) (L : List F) : line (L.map (fun x => x+b)) = line L := by
  match L with
  | [] | [_] | _::_::_::_ => rfl
  | [_,_] => simp [line]

abbrev V (W : Submodule ℚ (Free F)) := Space W × G F

variable (W : Submodule ℚ (Free F)) (ha : Arel F ≤ W)

def fullCor (L : List F) : V W := (cor W L,line L)

include ha in
theorem fullCor_pair (x y : F) : fullCor W [x,y] = (0, log (y-x)) := by
  rw [fullCor,low W ha _ (by simp)]
  rfl

include ha in
theorem fullCor_symm (x y : F) : fullCor W [x,y] = fullCor W [y,x] := by
  rw [fullCor_pair W ha,fullCor_pair W ha,log_symm]

include ha in
theorem fullCor_rotate (L : List F) (j : ℕ) : fullCor W (L.rotate j) = fullCor W L :=
  Prod.ext (cyclic W ((basic_le_Arel F).trans ha) L j) (line_rotate L j)

include ha in
theorem fullCor_shift (b : F) (L : List F) :
    fullCor W (L.map (fun x => x+b)) = fullCor W L :=
  Prod.ext (translate W ha b L) (line_shift b L)

include ha in
theorem fullCor_scale (c : Fˣ) (L : List F) (h : 3 ≤ L.length) :
    fullCor W (L.map (fun x => (c:F)*x)) = fullCor W L := by
  refine Prod.ext (scale W ((basic_le_Arel F).trans ha) c L h) ?_
  change line _ = line L
  rw [line_ne _ (by rw [List.length_map]; omega),line_ne L (by omega)]

include ha in
theorem fullCor_scale_pair (c : Fˣ) (x y : F) (h : x ≠ y) :
    fullCor W [(c:F)*x,(c:F)*y] = fullCor W [x,y] + (0,log (c:F)) := by
  rw [fullCor_pair W ha,fullCor_pair W ha,← mul_sub,log_mul c.ne_zero (sub_ne_zero.mpr h.symm),
    add_comm (log (c:F))]
  simp

include ha in
theorem fullCor_short (L : List F) (h : L.length ≤ 1) : fullCor W L = 0 := by
  rw [fullCor,low W ha L (by omega),line_ne L (by omega)]
  rfl

end GoncharovCut.Presentation.Full
#print axioms GoncharovCut.Presentation.Full.fullCor_rotate
#print axioms GoncharovCut.Presentation.Full.fullCor_scale_pair
