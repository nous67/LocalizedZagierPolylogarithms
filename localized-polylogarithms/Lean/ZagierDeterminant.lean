import ZagierSpan
import ZagierComparison
import DirectBoxFamily
import DirectSymbolPowers

/-!
# A two-part reduction of the determinant problem

For weight n = i + 2, choose actual compact exponential boxes and a
specific probability family. The remaining analytic hypothesis is
strict positivity on the explicitly defined frozen slices. The other
input identifies the recursive rational symbol spaces and the regulator.
No finite sample, lower bound, counting estimate or rank equality is
required from the caller.
-/
noncomputable section
open NumberField WeightFive.FourierCount MeasureTheory Module
open PeriodCriterion DirectLabels.Groups DirectSymbol RankTower
open scoped TensorProduct Classical
namespace ZagierComparison
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 450000
set_option maxRecDepth 3600
variable (F : Type) [Field F] [NumberField F] (i : ℕ) {η : ℝ} (hη : 0 < η)

def boxes := Classical.choose (DirectBox.family F (Labels i))

theorem boxes_spec :
    (boxes F i).Z = (fun _ => DirectBox.box F) ∧
    (∀ j, (boxes F i).Z j ⊆ ((boxes F i).μ j).support) ∧
    (∀ j, ∀ x ∈ interior ((boxes F i).Z j), 0 < (boxes F i).ρ j x) ∧
    (∀ j, ∀ y ∈ (boxes F i).Z j, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0) :=
  Classical.choose_spec (DirectBox.family F (Labels i))

/-- The remaining strict positivity question for this family. -/
def SliceProblem : Prop := Slices F i hη (boxes F i)

theorem finite_restriction (h : SliceProblem F i hη) :
    ∃ S : Labels i → Finset (𝓞 F), Valid F i S ∧
      RestrictionRank.Restriction (SymbolRows.small (fun j => ↥(S j)) (i+2))
        (fun x : Solution F i S η => x.val) (tests F i (arg F i S η)) := by
  obtain ⟨_,hs,_,hp⟩ := boxes_spec F i
  exact restriction F i hη _ hp hs h

variable (S : Labels i → Finset (𝓞 F))
  {U W : ℕ → Type} [∀ j, AddCommGroup (U j)] [∀ j, Module ℚ (U j)]
  [∀ j, AddCommGroup (W j)] [∀ j, Module ℝ (W j)]
  {Y K : Type} [AddCommGroup Y] [AddCommGroup K] [Module ℚ K]

abbrev Formal (η : ℝ) := Solution F i S η → ℚ

def generators (η : ℝ) : Basis (Solution F i S η) ℚ (Formal F i S η) :=
  Pi.basisFun ℚ _

abbrev Below (U W : ℕ → Type) [∀ j, AddCommGroup (U j)] [∀ j, Module ℚ (U j)] :=
  (ℝ ⊗[ℚ] U 0) × (∀ j : Fin i, W j.val)

/-- Algebraic inputs, with the period, wedge and tensor columns fixed.
The rank of the period map on the supplied cycles is not an input. -/
structure Regulator (η : ℝ) (U W : ℕ → Type)
    [∀ j, AddCommGroup (U j)] [∀ j, Module ℚ (U j)]
    [∀ j, AddCommGroup (W j)] [∀ j, Module ℝ (W j)]
    (Y K : Type) [AddCommGroup Y] [AddCommGroup K] [Module ℚ K] where
  D : ∀ j, U (j+1) →ₗ[ℚ] U j
  symbol : ∀ j, Formal F i S η →ₗ[ℚ] U j
  P : ∀ j, (ℝ ⊗[ℚ] U (j+1)) →ₗ[ℝ] W j
  compat : ∀ j, j < i+1 → (D j).comp (symbol (j+1)) = symbol j
  sep : ∀ j, j < i+1 → ∀ u, (D j).baseChange ℝ u = 0 → P j u = 0 → u = 0
  b : Basis (Place F (i+2)) ℝ (W i)
  low : Bottom (RealLog F) i →ₗ[ℝ] Below i U W
  mid : ∀ j : Fin i, Place F (j.val+2) →
    TensorPower ℝ (i-j.val) (RealLog F) →ₗ[ℝ] Below i U W
  lower : ∀ x, rows symbol P i ((1:ℝ) ⊗ₜ[ℚ] generators F i S η x) =
    column i low mid (arg F i S η x)
      (logValue (canonical F) (1-arg F i S η x)) (logValue (canonical F) (arg F i S η x))
  upper : ∀ j x, b.coord j (P i ((1:ℝ) ⊗ₜ[ℚ] symbol (i+1) (generators F i S η x))) =
    period F (i+2) j (arg F i S η x)
  boundary : (Solution F i S η → ℤ) →+ Y
  torsion : ∀ z, D i (symbol (i+1) (lattice (generators F i S η) z)) = 0 →
    (1:ℚ) ⊗ₜ[ℤ] boundary z = 0
  lift : boundary.ker →+ K
  k : Basis (Place F (i+2)) ℚ K
  reg : (ℝ ⊗[ℚ] K) →ₗ[ℝ] W i
  periods : ∀ z : boundary.ker, reg ((1:ℝ) ⊗ₜ[ℚ] lift z) = ((i+1).factorial:ℝ) •
    P i ((1:ℝ) ⊗ₜ[ℚ] symbol (i+1) (lattice (generators F i S η) z.val))
  borel : ∃ a : ℚ, a ≠ 0 ∧ (NumberField.dedekindZeta F (↑(i+2:ℕ))).re =
    (a:ℝ) * PeriodCriterion.scale F (i+2) * b.det (fun j => reg ((1:ℝ) ⊗ₜ[ℚ] k j))

def Conclusion (R : Regulator F i S η U W Y K) : Prop :=
  ∃ z : Place F (i+2) → R.boundary.ker,
    (∀ j x, (z j).val x ≠ 0 → PeriodCriterion.region F η (arg F i S η x)) ∧
    (∀ j, R.D i (R.symbol (i+1) (lattice (generators F i S η) (z j).val)) = 0) ∧
    (∃ basis : Basis (Place F (i+2)) ℚ K, ∀ j, basis j = R.lift (z j)) ∧
    (matrix F (i+2) (arg F i S η) (fun j => (z j).val)).det ≠ 0 ∧
    ∃ q : ℚ, q ≠ 0 ∧ NumberField.dedekindZeta F (↑(i+2:ℕ)) =
      (((q:ℝ) * PeriodCriterion.scale F (i+2) *
        (matrix F (i+2) (arg F i S η) (fun j => (z j).val)).det : ℝ) : ℂ)

theorem determinant (h : SliceProblem F i hη)
    (algebra : ∀ T : Labels i → Finset (𝓞 F), Valid F i T →
      Nonempty (Regulator F i T η U W Y K)) :
    ∃ T : Labels i → Finset (𝓞 F), Valid F i T ∧
      ∃ R : Regulator F i T η U W Y K, Conclusion F i T R := by
  letI : MeasurableSpace (𝓞 F) := ⊤
  letI : MeasurableSingletonClass (𝓞 F) := ⟨fun _ => trivial⟩
  obtain ⟨_,hs,_,hp⟩ := boxes_spec F i
  obtain ⟨T,hT,⟨comp⟩⟩ := comparison F i hη _ hp hs h
  obtain ⟨R⟩ := algebra T hT
  let u₀ : Row T := fun j => ⟨_,(hT.1 j).choose_spec⟩
  refine ⟨T,hT,R,?_⟩
  exact PeriodCriterion.determinant F (A := Code T) (C := FiniteANOVA.Supports (Labels i) (i+2))
    (X := Solution F i T η) (E := Formal F i T η) (W := W) (U := U)
    (Y := Y) (K := K) (I := Labels i) (R := RealLog F × RealLog F)
    i η (fun j => ↥(T j)) 0 u₀
    (fun x : Solution F i T η => x.val) (arg F i T η) (fun x => x.property.2)
    (Measure.pi (PairWeak.source (boxes F i))) (by convert comp using 1) R.D R.symbol R.P R.compat R.sep (generators F i T η) R.b
    (offset (canonical F)) ((G i).logContribution T (canonical F)) (degree F i) (degree_le i)
    (rowForm i R.low R.mid) (fun x => (R.lower x).trans
      ((G i).column_affine (V:=RealLog F) (Z:=Below i U W) T (canonical F) i R.low R.mid x.val
        (fun j => hT.2.1 j _ (x.val j).property) x.property.1))
    R.upper R.boundary R.torsion R.lift R.k R.reg R.periods R.borel

end ZagierComparison
#print axioms ZagierComparison.boxes_spec
#print axioms ZagierComparison.finite_restriction
#print axioms ZagierComparison.determinant
