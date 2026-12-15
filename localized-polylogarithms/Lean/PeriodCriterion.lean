import MarginalCriterion
import SymbolRows
import IntegralCycles

/-!
# Period criterion for arbitrary fixed weight over number fields

Series, place counts and reality of Dedekind zeta are adapted from the
earlier WeightFive.Periods and WeightFive.AllZeta files. We use the open
unit disk only. The main theorem assumes the stated kernel comparison and
the regulator inputs. It does not assert that such data exist.
-/
noncomputable section
namespace PeriodCriterion
open scoped Classical TensorProduct
open Module NumberField MeasureTheory RankTower

/-- The index `n = 0` gives the linear term. -/
def term (k : ℕ) (z : ℂ) (n : ℕ) : ℂ :=
  z ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ k

def polylog (k : ℕ) (z : ℂ) : ℂ := ∑' n, term k z n

theorem summable_term (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) : Summable (term k z) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_right ‖z‖) ?_
  intro n
  rw [term, norm_div, norm_pow, norm_pow, Complex.norm_natCast, ← pow_succ]
  exact div_le_self (by positivity) (one_le_pow₀ (by simp))

theorem hasSum_polylog (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (term k z) (polylog k z) :=
  (summable_term k hz).hasSum

/-- The coefficient of the polylogarithm of order `m - j`. -/
def correction (j : ℕ) (z : ℂ) : ℝ :=
  2 ^ j * (((Polynomial.bernoulli j).eval 0 : ℚ) : ℝ) /
    (j.factorial : ℝ) * Real.log ‖z‖ ^ j

theorem correction_eq (j : ℕ) (z : ℂ) :
    correction j z = 2 ^ j * (bernoulli j : ℝ) / (j.factorial : ℝ) *
      Real.log ‖z‖ ^ j := by
  rw [correction, Polynomial.bernoulli_eval_zero]

@[simp] theorem correction_one (z : ℂ) : correction 1 z = -Real.log ‖z‖ := by
  rw [correction_eq, bernoulli_one]
  norm_num

/-- Take the real part in odd weight and the imaginary part in even weight. -/
def component (m : ℕ) (w : ℂ) : ℝ := if Even m then w.im else w.re

def zagier (m : ℕ) (z : ℂ) : ℝ :=
  component m (∑ j ∈ Finset.range m, (correction j z : ℂ) * polylog (m - j) z)

def zagierTerm (m : ℕ) (z : ℂ) (n : ℕ) : ℝ :=
  component m (∑ j ∈ Finset.range m, (correction j z : ℂ) * term (m - j) z n)

/-- The real-valued corrected series converges to the finite Bernoulli sum. -/
theorem hasSum_zagier (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (zagierTerm m z) (zagier m z) := by
  have h := hasSum_sum (s := Finset.range m) (fun j _ =>
    (hasSum_polylog (m - j) hz).mul_left (correction j z : ℂ))
  unfold zagierTerm zagier
  by_cases he : Even m
  · simpa only [component, if_pos he] using Complex.hasSum_im h
  · simpa only [component, if_neg he] using Complex.hasSum_re h

variable (F : Type*) [Field F] [NumberField F]

/-- Even weights retain only complex places. Odd weights retain all places. -/
abbrev Place (m : ℕ) := {p : InfinitePlace F // Even m → p.IsComplex}

def period (m : ℕ) (i : Place F m) (x : F) : ℝ := zagier m (i.val.embedding x)

def periods (m : ℕ) (x : F) (i : Place F m) : ℝ := period F m i x

/-- The lower multipliers comprise the constant and weights 2 through n+1. -/
abbrev Lower (n : ℕ) := Option ((j : Fin n) × Place F (j.val + 2))

def coefficient (n : ℕ) : Lower F n → F → ℝ
  | none, _ => 1
  | some ⟨j,i⟩, x => period F (j.val + 2) i x

def scale (m : ℕ) : ℝ :=
  Real.pi ^ (m * (finrank ℚ F - Fintype.card (Place F m))) /
    Real.sqrt |(NumberField.discr F : ℝ)|

theorem scale_pos (m : ℕ) : 0 < scale F m :=
  div_pos (pow_pos Real.pi_pos _) (Real.sqrt_pos_of_pos
    (abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F))))

section Counts

open NumberField.InfinitePlace

theorem card_places (m : ℕ) :
    Fintype.card (Place F m) =
      if Even m then nrComplexPlaces F else nrRealPlaces F + nrComplexPlaces F := by
  split
  · rename_i h
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun p => by simp [h])
  · rename_i h
    rw [← card_eq_nrRealPlaces_add_nrComplexPlaces]
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ he => (h he).elim)

end Counts

section Zeta
open Filter Topology
open scoped ComplexOrder

/-- In every weight at least two the complex zeta value is positive real. -/
theorem dedekind_pos (n : ℕ) : 0 < NumberField.dedekindZeta F (↑(n + 2 : ℕ)) := by
  let a : ℕ → ℂ := fun l => Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = l}
  have hn := (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT F).eventually_ne
    (Complex.ofReal_ne_zero.mpr (NumberField.dedekindZeta_residue_ne_zero F))
  have h₁ : (1 : ℝ) < ↑(n + 2 : ℕ) := by exact_mod_cast (show 1 < n+2 by omega)
  have hlt : ∀ᶠ t : ℝ in 𝓝[>] 1, t < ↑(n + 2 : ℕ) :=
    (eventually_lt_nhds h₁).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, hne⟩ := (hlt.and hn).exists
  have hs : LSeriesSummable a (t : ℂ) := by
    by_contra h
    apply hne
    have hz : NumberField.dedekindZeta F t = 0 := tsum_eq_zero_of_not_summable h
    rw [hz, mul_zero]
  have ha : 0 ≤ a := fun l => Nat.cast_nonneg _
  have ha₁ : 0 < a 1 := by simp [a, Ideal.absNorm_eq_one_iff]
  have hp := LSeries.positive ha ha₁ (x := ↑(n + 2 : ℕ))
    (hs.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_coe ht))
  simpa only [Complex.ofReal_natCast] using hp

theorem ofReal_zeta (n : ℕ) :
    ((NumberField.dedekindZeta F (↑(n + 2 : ℕ))).re : ℂ) =
      NumberField.dedekindZeta F (↑(n + 2 : ℕ)) := by
  apply Complex.ext
  · rfl
  · exact (Complex.pos_iff.mp (dedekind_pos F n)).2

end Zeta

def region (η : ℝ) (x : F) := ∀ i : InfinitePlace F,
    ‖i.embedding x - 1/2‖ < min η (1/4)

omit [NumberField F] in
theorem local_period {η : ℝ} {x : F} (h : region F η x) (m : ℕ) (i : Place F m) :
    HasSum (zagierTerm m (i.val.embedding x)) (period F m i x) := by
  apply hasSum_zagier
  have hp := (abs_lt.mp (lt_of_le_of_lt
    (abs_norm_sub_norm_le (i.val.embedding x) (1/2 : ℂ)) (h i.val))).2
  rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at hp
  linarith [min_le_right η (1/4)]

variable {X E V W₀ K₀ : Type*} [Fintype X] [AddCommGroup E] [Module ℚ E]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W₀] [Module ℝ W₀]

def lattice (e : Basis X ℚ E) : (X → ℤ) →+ E where
  toFun z := ∑ x, z x • e x
  map_zero' := by simp
  map_add' z z' := by simp [add_smul, Finset.sum_add_distrib]

theorem spans (e : Basis X ℚ E) : Submodule.span ℚ (Set.range (lattice e)) = ⊤ := by
  rw [← top_le_iff, ← e.span_eq]
  apply Submodule.span_mono
  rintro _ ⟨x,rfl⟩
  refine ⟨fun y => if y = x then 1 else 0,?_⟩
  change ∑ y, (if y = x then (1:ℤ) else 0) • e y = e x
  simp [ite_smul]

def matrix (n : ℕ) (arg : X → F) (z : Place F n → X → ℤ) :
    Matrix (Place F n) (Place F n) ℝ :=
  Matrix.of fun i j => ∑ t, (z j t : ℝ) * period F n i (arg t)

omit [NumberField F] in
theorem matrix_eq (n : ℕ) (arg : X → F) (e : Basis X ℚ E) (S : E →ₗ[ℚ] V)
    (p : (ℝ ⊗[ℚ] V) →ₗ[ℝ] W₀) (b : Basis (Place F n) ℝ W₀)
    (z : Place F n → X → ℤ)
    (hg : ∀ i t, b.coord i (p ((1:ℝ) ⊗ₜ[ℚ] S (e t))) = period F n i (arg t)) :
    b.toMatrix (fun j => p ((1:ℝ) ⊗ₜ[ℚ] S (lattice e (z j)))) = matrix F n arg z := by
  ext i j
  change b.coord i (p ((TensorProduct.mk ℚ ℝ V 1) (S (∑ t, z j t • e t)))) =
    ∑ t, (z j t : ℝ) * period F n i (arg t)
  rw [map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl ?_
  intro t _
  rw [map_zsmul, map_zsmul, map_zsmul, map_zsmul, zsmul_eq_mul, ← hg]
  rfl

def tests (i : ℕ) (arg : X → F) (x : X) : Lower F i ⊕ Place F (i+2) → ℝ :=
  Sum.elim (fun j => coefficient F i j (arg x)) (fun k => period F (i+2) k (arg x))

section Main
variable {I C A Z R Y K : Type*} [Fintype I] [Fintype C] [Fintype A] [DecidableEq A]
  [MeasurableSpace Z] [AddCommGroup R] [Module ℝ R] [AddCommGroup Y]
  [AddCommGroup K] [Module ℚ K]
  {U W : ℕ → Type*} [∀ j, AddCommGroup (U j)] [∀ j, Module ℚ (U j)]
  [∀ j, AddCommGroup (W j)] [∀ j, Module ℝ (W j)]

/-- A sufficient criterion, with no rank or independence assumption on
the proposed cycles. Index i denotes weight i+2. The comparison input
contains the continuous coercivity and small-marginal hypotheses. -/
theorem determinant (i : ℕ) (η : ℝ)
    (α : I → Type*) [∀ l, Fintype (α l)]
    [MeasurableSpace (∀ l, α l)] [MeasurableSingletonClass (∀ l, α l)]
    (i₀ : I) (t₀ : ∀ l, α l) (π : X → ∀ l, α l) (arg : X → F)
    (near : ∀ x, region F η (arg x)) (μ : Measure Z) [IsFiniteMeasure μ]
    (comparison : MarginalCriterion.Comparison (SymbolRows.small α (i+2)) π
      (tests F i arg) C A μ)
    (D : ∀ j, U (j+1) →ₗ[ℚ] U j)
    (S : ∀ j, E →ₗ[ℚ] U j)
    (P : ∀ j, (ℝ ⊗[ℚ] U (j+1)) →ₗ[ℝ] W j)
    (compat : ∀ j, j < i+1 → (D j).comp (S (j+1)) = S j)
    (sep : ∀ j, j < i+1 → ∀ u, (D j).baseChange ℝ u = 0 → P j u = 0 → u = 0)
    (e : Basis X ℚ E) (b : Basis (Place F (i+2)) ℝ (W i))
    (c : R) (p : ∀ l, α l → R)
    (d : Lower F i → ℕ) (hd : ∀ j, d j ≤ i+2)
    (B : ∀ j : Lower F i, MultilinearMap ℝ (fun _ : Fin (d j) => R)
      ((ℝ ⊗[ℚ] U 0) × (∀ l : Fin i, W l.val)))
    (lower : ∀ x, rows S P i ((1:ℝ) ⊗ₜ[ℚ] e x) =
      ∑ j, coefficient F i j (arg x) • B j (fun _ => c + ∑ l, p l (π x l)))
    (upper : ∀ k x, b.coord k (P i ((1:ℝ) ⊗ₜ[ℚ] S (i+1) (e x))) =
      period F (i+2) k (arg x))
    (δ : (X → ℤ) →+ Y)
    (hδ : ∀ z, D i (S (i+1) (lattice e z)) = 0 → (1:ℚ) ⊗ₜ[ℤ] δ z = 0)
    (ψ : δ.ker →+ K) (k : Basis (Place F (i+2)) ℚ K)
    (r : (ℝ ⊗[ℚ] K) →ₗ[ℝ] W i)
    (hreg : ∀ z : δ.ker, r ((1:ℝ) ⊗ₜ[ℚ] ψ z) = ((i+1).factorial:ℝ) •
      P i ((1:ℝ) ⊗ₜ[ℚ] S (i+1) (lattice e z.val)))
    (hborel : ∃ a : ℚ, a ≠ 0 ∧ (NumberField.dedekindZeta F (↑(i+2:ℕ))).re =
      (a:ℝ) * scale F (i+2) * b.det (fun j => r ((1:ℝ) ⊗ₜ[ℚ] k j))) :
    ∃ z : Place F (i+2) → δ.ker,
      (∀ j x, (z j).val x ≠ 0 → region F η (arg x)) ∧
      (∀ j, D i (S (i+1) (lattice e (z j).val)) = 0) ∧
      (∃ basis : Basis (Place F (i+2)) ℚ K, ∀ j, basis j = ψ (z j)) ∧
      (matrix F (i+2) arg (fun j => (z j).val)).det ≠ 0 ∧
      ∃ q : ℚ, q ≠ 0 ∧ NumberField.dedekindZeta F (↑(i+2:ℕ)) =
        (((q:ℝ) * scale F (i+2) * (matrix F (i+2) arg (fun j => (z j).val)).det : ℝ) : ℂ) := by
  let R₀ := ((ℝ ⊗[ℚ] U 0) × (∀ l : Fin i, W l.val))
  let inn := LinearMap.inl ℝ R₀ (W i)
  let out := LinearMap.inr ℝ R₀ (W i)
  let B' := fun j => inn.compMultilinearMap (B j)
  let a := fun x => (1:ℝ) ⊗ₜ[ℚ] e x
  have hr : finrank ℚ (supported D S i) = finrank ℝ (W i) := by
    refine SymbolRows.symbol_rank α D S P i i₀ t₀ compat sep π _ (MarginalCriterion.restrict
      comparison) a c p d hd B' b ?_
    intro x
    have hl := congrArg inn (lower x)
    rw [map_sum] at hl
    simp only [map_smul] at hl
    have hu := congrArg out (b.sum_repr (row S P i (a x)))
    rw [map_sum] at hu
    simp only [map_smul] at hu
    have hcoord (j : Place F (i+2)) :
        b.repr (row S P i (a x)) j = period F (i+2) j (arg x) := by
      simp only [row, a, LinearMap.comp_apply, LinearMap.baseChange_tmul]
      exact upper j x
    simp_rw [hcoord] at hu
    have hsplit : ((rows S P i).prod (row S P i)) (a x) =
        inn (rows S P i (a x)) + out (row S P i (a x)) := by
      apply Prod.ext <;> simp [inn, out]
    rw [hsplit, ← hu]
    exact congrArg₂ (· + ·) hl rfl
  obtain ⟨_,z,_,hz,hdet⟩ := IntegralCycles.of_rank (lattice e) (spans e)
    (S (i+1)) (D i) (P i) (sep i (Nat.lt_succ_self _)) b hr δ hδ
  let u : Place F (i+2) → δ.ker := fun j => ⟨z j,(hz j).2.1⟩
  let w := fun j => P i ((1:ℝ) ⊗ₜ[ℚ] S (i+1) (lattice e (z j)))
  have hw : b.det w ≠ 0 := hdet
  have hcomp : ∀ j, r ((1:ℝ) ⊗ₜ[ℚ] ψ (u j)) =
      (((i+1).factorial:ℚ):ℝ) • w j := by
    intro j
    rw [Rat.cast_natCast]
    exact hreg (u j)
  obtain ⟨hb,q,hq,hval⟩ := IntegralCycles.compare_borel k b r (fun j => ψ (u j)) w
    ((i+1).factorial:ℚ) (by positivity) hcomp hw _ _ hborel
  have he : b.det w = (matrix F (i+2) arg z).det := by
    rw [Basis.det_apply]
    exact congrArg Matrix.det (matrix_eq F (i+2) arg e (S (i+1)) (P i) b z upper)
  rw [he] at hw hval
  refine ⟨u,fun _ x _ => near x,fun j => (hz j).2.2.1,hb,hw,q,hq,?_⟩
  exact (ofReal_zeta F i).symm.trans (congrArg Complex.ofReal hval)

end Main
end PeriodCriterion

#print axioms PeriodCriterion.local_period
#print axioms PeriodCriterion.card_places
#print axioms PeriodCriterion.ofReal_zeta
#print axioms PeriodCriterion.spans
#print axioms PeriodCriterion.matrix_eq
#print axioms PeriodCriterion.determinant
