import SlicePolylogSeries
import SliceAnalyticChainRule

/-!
# The formal place polynomials evaluate to Zagier's corrected functions

The auxiliary coordinates at a complex place specialize to conjugate
values. At real places the hypothesis selects exactly the odd weights.
The first block of the variable assignment (the free totals t) is arbitrary.
-/

noncomputable section
open SliceTop PeriodCriterion MvPolynomial
open SliceAnalytic (point point_chain point_log)
open scoped ComplexConjugate
namespace SlicePolylog
set_option maxHeartbeats 2100000

variable {J : Type*} {N : ℕ} (t z : J → ℂ)

theorem eval_series (x : Free J ℂ N) (j : J) (r : Fin N)
    (hx : eval (Sum.elim t (point N z)) x = (Real.log ‖z j‖ : ℂ)) :
    eval (Sum.elim t (point N z)) (series x j r) = raw (r.val+2) (z j) := by
  rw [series,raw_expansion,map_add,map_sum]
  simp only [lead,eval_X,Sum.elim_inr,point_chain,Fin.val_succ]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  split
  · simp only [map_mul,map_pow,eval_C,eval_X,hx,Sum.elim_inr,point_chain]
  · exact map_zero _

theorem conj_log {u : ℂ} (h : u ∈ Complex.slitPlane) :
    Complex.log (conj u) = conj (Complex.log u) :=
  Complex.log_conj _ (Complex.arg_lt_pi_iff.mpr
    ((Complex.mem_slitPlane_iff.mp h).imp_left le_of_lt)).ne

theorem eval_logAbs (p : Place J) (hs : z p.main ∈ Complex.slitPlane)
    (hr : p.other = none → conj (z p.main) = z p.main)
    (hc : ∀ j, p.other = some j → z j = conj (z p.main)) :
    eval (Sum.elim t (point N z)) p.logAbs = (Real.log ‖z p.main‖ : ℂ) := by
  unfold Place.logAbs
  cases he : p.other with
  | none =>
    simp only [eval_X,Sum.elim_inr,point_log,← Complex.log_re]
    have h := conj_log hs
    rw [hr he] at h
    exact (Complex.conj_eq_iff_re.mp h.symm).symm
  | some j =>
    simp only [map_mul,map_add,eval_C,eval_X,Sum.elim_inr,point_log,hc j he,conj_log hs]
    rw [← Complex.log_re,Complex.re_eq_add_conj,div_eq_inv_mul]

theorem eval_corrected (p : Place J) (r : Fin N)
    (hs : z p.main ∈ Complex.slitPlane) (_hd : ‖z p.main‖ < 1)
    (hr : p.other = none → conj (z p.main) = z p.main ∧ Odd (r.val+2))
    (hc : ∀ j, p.other = some j → z j = conj (z p.main)) :
    eval (Sum.elim t (point N z)) (p.corrected r) =
      (zagier (r.val+2) (z p.main) : ℂ) := by
  have hlog := eval_logAbs (N:=N) t z p hs (fun h => (hr h).1) hc
  rw [Place.corrected,map_add,map_mul,eval_C,eval_series t z _ _ _ hlog]
  unfold Place.leading
  cases he : p.other with
  | none =>
    simp only [map_zero,add_zero,one_mul]
    exact raw_real (hr he).1 (hr he).2
  | some j =>
    have hj : eval (Sum.elim t (point N z)) p.logAbs = (Real.log ‖z j‖ : ℂ) := by
      rw [hc j he,Complex.norm_conj,hlog]
    simp only [map_mul,eval_C,eval_series t z _ j r hj,hc j he]
    exact projection_raw _ _

end SlicePolylog
#print axioms SlicePolylog.eval_series
#print axioms SlicePolylog.eval_logAbs
#print axioms SlicePolylog.eval_corrected
