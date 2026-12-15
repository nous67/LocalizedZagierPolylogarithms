import SliceFractionCompare

/-!
# The corrected polylogarithms and triangular comparison

Use one principal coordinate per place. A complex place has an additional
conjugate coordinate, disjoint from all principal coordinates. The term
with Bernoulli index zero is split off in the series. The remaining sum
uses the weight of the polylogarithm as its index, starting with Li₁.
-/
noncomputable section
open MvPolynomial Finset
open scoped Classical
namespace SliceTop
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 190000

variable {J I L : Type*} {N : ℕ}

structure Place (J : Type*) where
  main : J
  other : Option J

def correctionWeight (n : ℕ) : ℂ := 2^n * (bernoulli n : ℂ) / (n.factorial : ℂ)

/-- The coordinate at index l represents Li_{l+1}. The weight is r+2. -/
def series (x : Free J ℂ N) (j : J) (r : Fin N) : Free J ℂ N :=
  X (lead j r) + ∑ l : Fin (N+1), if l.val ≤ r.val then
    C (correctionWeight (r.val+1-l.val)) * x^(r.val+1-l.val) * X (.inr (chain j l))
    else 0

theorem series_partial {x : Free J ℂ N} {j z : J} {r t : Fin N}
    (hx : pderiv (lead z t) x = 0) (hr : r.val ≤ t.val) :
    pderiv (lead z t) (series x j r) =
      pderiv (lead z t) (X (lead j r) : Free J ℂ N) := by
  rw [series,map_add,map_sum]
  apply add_eq_left.mpr
  apply Finset.sum_eq_zero
  intro l _
  split
  · rename_i hl
    have hn : Sum.inr (chain j l) ≠ lead z t := by
      intro he
      have he' : l = t.succ := Option.some.inj (congrArg Prod.snd (Sum.inr.inj he))
      have hu : l.val = t.val + 1 := congrArg Fin.val he'
      omega
    simp [hx,pderiv_X_of_ne hn]
  · exact map_zero _

def Place.logAbs (p : Place J) : Free J ℂ N :=
  match p.other with
  | none => X (.inr (U p.main))
  | some q => C (2:ℂ)⁻¹ * (X (.inr (U p.main)) + X (.inr (U q)))

theorem Place.logAbs_partial (p : Place J) (z : J) (t : Fin N) :
    pderiv (lead z t) p.logAbs = 0 := by
  unfold logAbs
  split <;> simp [lead,U,chain]

def projection (m : ℕ) : ℂ := if Odd m then 2⁻¹ else (2 * Complex.I)⁻¹

theorem projection_ne_zero (m : ℕ) : projection m ≠ 0 := by
  unfold projection
  split <;> exact inv_ne_zero (by simp [Complex.I_ne_zero])

def Place.leading (p : Place J) (m : ℕ) : ℂ :=
  match p.other with
  | none => 1
  | some _ => projection m

theorem Place.leading_ne_zero (p : Place J) (m : ℕ) : p.leading m ≠ 0 := by
  unfold leading
  split
  · exact one_ne_zero
  · exact projection_ne_zero m

/-- Real places are used at odd weights. For a complex place these
coefficients combine the main and conjugate series as Re or Im. -/
def Place.corrected (p : Place J) (r : Fin N) : Free J ℂ N :=
  C (p.leading (r.val + 2)) * series p.logAbs p.main r +
    match p.other with
    | none => 0
    | some q => C (if Odd (r.val + 2) then projection (r.val + 2)
        else -projection (r.val + 2)) * series p.logAbs q r

theorem Place.corrected_partial (p : Place J) {z : J} {r t : Fin N}
    (hz : p.other ≠ some z) (hr : r.val ≤ t.val) :
    pderiv (lead z t) (p.corrected r) =
      C (p.leading (r.val + 2)) * pderiv (lead z t) (X (lead p.main r) : Free J ℂ N) := by
  rw [corrected,map_add,pderiv_mul,pderiv_C,zero_mul,zero_add,
    series_partial (p.logAbs_partial z t) hr]
  apply add_eq_left.mpr
  split
  · exact map_zero _
  · rename_i q hq
    have hn : lead q r ≠ lead z t := by
      intro h
      have he : q = z := congrArg Prod.fst (Sum.inr.inj h)
      exact hz (hq.trans (congrArg some he))
    rw [pderiv_mul,pderiv_C,zero_mul,zero_add,
      series_partial (p.logAbs_partial z t) hr,pderiv_X_of_ne hn,mul_zero]

theorem corrected_triangular (p : I → Place J) (r : I → Fin N)
    (hu : Function.Injective (fun i => ((p i).main,r i)))
    (hc : ∀ i j, (p i).other ≠ some (p j).main) :
    Triangular (fun i => lead (p i).main (r i)) (fun i => (r i).val)
      (fun i => (p i).corrected (r i)) := by
  constructor
  · intro i
    rw [Place.corrected_partial _ (hc i i) le_rfl,pderiv_X_self,mul_one]
    exact (map_ne_zero_iff C (C_injective _ _)).mpr ((p i).leading_ne_zero _)
  · intro j i hne hr
    have hn : lead (p i).main (r i) ≠ lead (p j).main (r j) := by
      intro h
      apply hne
      apply hu
      have h1 : (p i).main = (p j).main := congrArg Prod.fst (Sum.inr.inj h)
      exact Prod.ext h1
        (Fin.succ_injective N (Option.some.inj (congrArg Prod.snd (Sum.inr.inj h))))
    rw [Place.corrected_partial _ (hc i j) hr,pderiv_X_of_ne hn,mul_zero]

theorem Differential.corrected [Field L] [Algebra ℂ L] [CharZero L] [Fintype J] [Fintype I]
    {δ : J → Derivation ℂ L L} {w : J → L} {v : Slot J N → L} (hd : Differential δ w v)
    {T : Set (J → ℂ)} (hT : Determines T)
    (p : I → Place J) (r : I → Fin N)
    (hu : Function.Injective (fun i => ((p i).main,r i)))
    (hc : ∀ i j, (p i).other ≠ some (p j).main)
    (a b : J → ℂ) (Q : Totals J ℂ) (P : I → Totals J ℂ)
    (h : ∀ t ∈ T, aeval (values a b t v) Q +
      ∑ i, aeval (Sum.elim (algebraMap ℂ L ∘ t) v) ((p i).corrected (r i)) *
        aeval (values a b t v) (P i) = 0) :
    Q = 0 ∧ ∀ i, P i = 0 :=
  hd.compare hT (corrected_triangular p r hu hc) a b Q P h

theorem DomainDifferential.corrected [CommRing L] [IsDomain L] [Algebra ℂ L] [CharZero L] [Fintype J] [Fintype I]
    {δ : J → Derivation ℂ L L} {w : J → L} {v : Slot J N → L} (hd : DomainDifferential δ w v)
    {T : Set (J → ℂ)} (hT : Determines T)
    (p : I → Place J) (r : I → Fin N)
    (hu : Function.Injective (fun i => ((p i).main,r i)))
    (hc : ∀ i j, (p i).other ≠ some (p j).main)
    (a b : J → ℂ) (Q : Totals J ℂ) (P : I → Totals J ℂ)
    (h : ∀ t ∈ T, aeval (values a b t v) Q +
      ∑ i, aeval (Sum.elim (algebraMap ℂ L ∘ t) v) ((p i).corrected (r i)) *
        aeval (values a b t v) (P i) = 0) :
    Q = 0 ∧ ∀ i, P i = 0 :=
  hd.compare hT (corrected_triangular p r hu hc) a b Q P h

end SliceTop
#print axioms SliceTop.series_partial
#print axioms SliceTop.Place.corrected_partial
#print axioms SliceTop.corrected_triangular
#print axioms SliceTop.Differential.corrected
#print axioms SliceTop.DomainDifferential.corrected
