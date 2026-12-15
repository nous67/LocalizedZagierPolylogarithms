import GoncharovPeriodMap
import GoncharovPeriodSymbolsKRS

/-!
# Classical symbols in the recursively defined period comparison

Only the initial exterior symbol, one step of the logarithmic recursion,
and the scalar period in each weight are specified on classical letters.
The evaluation of every iterated row, including those outside the active
weight range, follows from the construction of the comparison map.
-/
noncomputable section
open NumberField Goncharov GoncharovCut DirectSymbol GoncharovTensor
open scoped Classical TensorProduct
namespace GoncharovPeriod
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 370000
set_option synthInstance.maxSize 690
set_option maxRecDepth 3600

variable {F V : Type} [Field F] [NumberField F] [AddCommGroup V] [Module ℚ V]
  (B : Coalgebra F V) {η : ℝ}

/-- The weight m+2 coordinate of the classical input at x. -/
def letter (m : ℕ) (x : Points F η) : U B m :=
  (1:ℝ) ⊗ₜ[ℚ] B.letter (m+2) (by omega) (asUnit x)

theorem letter_eq (i m : ℕ) (hm : m < i+1) (x : Points F η) :
    (1:ℝ) ⊗ₜ[ℚ] B.symbols i x ⟨m,hm⟩ = letter B m x := rfl

omit [NumberField F] in
private theorem pure_zero_tail (p : RealLog F) :
    DirectSymbol.pure 0 (0:RealLog F) = DirectSymbol.pure 0 p := by
  unfold DirectSymbol.pure
  exact congrArg (PiTensorProduct.tprod ℝ (s:=fun _ : Fin 0 => RealLog F))
    (funext fun i => Fin.elim0 i)

namespace Data
variable {B} (S : Data B) (i : ℕ) (η : ℝ)

/-- Pointwise input in weights 2 through i+2. No iterated rows occur here. -/
structure Evaluates : Prop where
  base : ∀ x : Points F η,
    S.base (letter B 0 x) =
      exteriorPower.ιMulti ℝ 2 ![logValue (canonical F) (1-x.val),logValue (canonical F) x.val]
  step : ∀ (m : ℕ), m < i → ∀ x : Points F η,
    S.step m (letter B (m+1) x) = letter B m x ⊗ₜ[ℝ] logValue (canonical F) x.val
  period : ∀ (m : ℕ), m ≤ i → ∀ (x : Points F η) (σ : PeriodCriterion.Place F (m+2)),
    S.period m (letter B m x) σ = normalized (m+2) (σ.val.embedding x.val)

variable (h : S.Evaluates i η)
include h

theorem T_symbols (m r : ℕ) (hmr : m+r ≤ i) (x : Points F η) :
    S.T i m r ((1:ℝ) ⊗ₜ[ℚ] B.symbols i x) =
      letter B m x ⊗ₜ[ℝ] DirectSymbol.pure r (logValue (canonical F) x.val) := by
  induction r generalizing m with
  | zero =>
    rw [S.T_zero i m (by omega),letter_eq B, pure_zero_tail (logValue (canonical F) x.val)]
  | succ r ih =>
    rw [S.T_succ,ih (m+1) (by omega),LinearMap.rTensor_tmul,h.step m (by omega),join_pure]

theorem bottom_symbols (x : Points F η) (r : Deg i) :
    (S.A i ((1:ℝ) ⊗ₜ[ℚ] B.symbols i x)).1 r = (krsColumn F i x.val).1 r := by
  rw [S.A_bottom,krs_bottom]
  by_cases hr : 2 ≤ r.val
  · rw [if_pos hr,if_pos hr,S.T_symbols i η h 0 (r.val-2) (by omega),
      LinearMap.rTensor_tmul,h.base]
    rfl
  · rw [if_neg hr,if_neg hr]

private theorem tail_symbol_at (x : Points F η) (r : Deg i) (j : PeriodCriterion.Index F i)
    (m : ℕ) (he : weight F i j = m+2) (σ : PeriodCriterion.Place F (m+2))
    (hσ : testPlace F i j = some σ.val)
    (hread : (S.A i ((1:ℝ) ⊗ₜ[ℚ] B.symbols i x)).2 j r =
      read (S.period m) _ (S.T i m r.val ((1:ℝ) ⊗ₜ[ℚ] B.symbols i x)) σ) :
    (S.A i ((1:ℝ) ⊗ₜ[ℚ] B.symbols i x)).2 j r = (krsColumn F i x.val).2 j r := by
  by_cases hw : weight F i j + r.val ≤ i+2
  · rw [hread, S.T_symbols i η h m r.val (by omega), read_tmul,
      h.period m (by omega), krs_tail_period F i _ j r σ.val hσ hw,
      lower_period_normalized F i _ j σ.val hσ, he]
  · rw [hread, S.T_oversize i m r.val (by omega), map_zero,
      krs_unused F i _ j r (fun q => hw q.2)]
    rfl

theorem tail_symbols (x : Points F η) (j : PeriodCriterion.Index F i) (r : Deg i) :
    (S.A i ((1:ℝ) ⊗ₜ[ℚ] B.symbols i x)).2 j r = (krsColumn F i x.val).2 j r := by
  rcases j with (_|⟨m,σ⟩)|σ
  · exact (S.A_base i _ r).trans (krs_unused F i x.val (GoncharovTensor.base F i) r
      (fun q => q.1 rfl)).symm
  · exact S.tail_symbol_at i η h x r _ m.val rfl σ rfl (S.A_lower i _ m σ r)
  · exact S.tail_symbol_at i η h x r _ i rfl σ rfl (S.A_upper i _ σ r)

/-- The full, cutoff-dependent comparison on the simultaneous column. -/
theorem hcol (x : Points F η) :
    S.A i ((1:ℝ) ⊗ₜ[ℚ] B.symbols i x) = krsColumn F i x.val :=
  Prod.ext (funext (S.bottom_symbols i η h x))
    (funext fun j => funext (S.tail_symbols i η h x j))

end Data
end GoncharovPeriod

#print axioms GoncharovPeriod.Data.T_symbols
#print axioms GoncharovPeriod.Data.hcol
