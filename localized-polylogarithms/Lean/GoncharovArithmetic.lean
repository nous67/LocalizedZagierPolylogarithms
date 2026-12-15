import GoncharovFamily
import GoncharovLogs
import GoncharovSample

/-!
# Realizing a grid in a specified arithmetic direction

One common family of laws handles all the first N+1 powers of the
coefficient triple. The grid point and the label contributions are
independent of the power. Only the equation and the period argument vary.
-/
noncomputable section
open NumberField WeightFive.FourierCount MeasureTheory
open GlobalSieve PeriodCriterion DirectSymbol DirectLabels.Groups
open GoncharovSample GoncharovFamily
open ZagierComparison (G Labels)
open scoped Classical
namespace GoncharovArithmetic
set_option maxHeartbeats 5100000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 4500

def powers {F : Type} [Field F] [NumberField F] (i : ℕ) (d : MainData.Coeff F)
    (k : Fin (i+2+1)) : MainData.Coeff F :=
  d.power (k.val+1) (Nat.succ_pos _)

variable (F : Type) [Field F] [NumberField F] (i : ℕ) {η : ℝ} (hη : 0 < η)
    (P : Family (Axis F) (Labels i)) (d : MainData.Coeff F)
    {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]
    (ℓ : Additive Fˣ →+ E) (W : Submodule ℝ V)
    (H : Rows (i+2) (PeriodCriterion.Index F i) (E × E) V)

theorem grid
    (hcol : ∀ x : F, region F η x →
      (∑ j, tests F i id x j • eval H j (logValue ℓ (1-x), logValue ℓ x)) ∈ W)
    (hP : ∀ j, ∀ y ∈ P.Z j, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
    (hs : ∀ j, P.Z j ⊆ (P.μ j).support)
    (hp : ∀ k : Fin (i+2+1), Positive P (powers i d k) (G i) (obs F i hη (powers i d k))) :
    Nonempty (Grid W H (d.offsets ℓ)) := by
  obtain ⟨S,hS,res⟩ := restriction F i hη P (powers i d) hP hs hp
  refine ⟨{
      I := Labels i
      i₀ := 0
      α := fun j => ↥(S j)
      t := fun j => ⟨_,(hS.1 j).choose_spec⟩
      p := (G i).logContribution S ℓ
      X := fun k => Solution F i S (powers i d k) η
      pr := fun _ y => y.val
      tests := fun k => PeriodCriterion.tests F i (arg F i S (powers i d k) η)
      res := res
      sample := ?_ }⟩
  intro k y
  let a := arg F i S (powers i d k) η y
  have he : (logValue ℓ (1-a), logValue ℓ a) =
      ((k.val:ℝ)+1) • d.offsets ℓ + ∑ j, (G i).logContribution S ℓ j (y.val j) := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (G i).log_affine_power S d ℓ (k.val+1) (Nat.succ_pos _) y.val
        (fun j => hS.2.1 j _ (y.val j).property) y.property.1
  have h := hcol a y.property.2
  rw [he] at h
  exact h

end GoncharovArithmetic

#print axioms GoncharovArithmetic.powers
#print axioms GoncharovArithmetic.grid

