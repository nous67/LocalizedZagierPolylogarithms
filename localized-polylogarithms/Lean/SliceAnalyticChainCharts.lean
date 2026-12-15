import SliceAnalyticChainPlaces
import DirectRatio

/-!
# Coordinates on the arithmetic box

The analytic real coordinates are the entries of DirectBox.Coord,
with the real and imaginary components kept in consecutive slots.
The complex argument at each place is exactly the place evaluation
used to define the arithmetic ratio.
-/
noncomputable section
open NumberField DirectBox DirectLabels.Groups
open scoped Classical
namespace SlicePeriods
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 220000

variable (F : Type) [Field F] [NumberField F]

def flattenLinear : Coord F ≃ₗ[ℝ] (Axis F → ℝ) where
  toFun x
    | .inl i => x.1 i
    | .inr (i,false) => (x.2 i).1
    | .inr (i,true) => (x.2 i).2
  invFun y := (fun i => y (.inl i),fun i => (y (.inr (i,false)),y (.inr (i,true))))
  left_inv _ := rfl
  right_inv y := by funext i; rcases i with i|⟨i,_|_⟩ <;> rfl
  map_add' _ _ := by funext i; rcases i with i|⟨i,_|_⟩ <;> rfl
  map_smul' _ _ := by funext i; rcases i with i|⟨i,_|_⟩ <;> rfl

def flatten : Coord F ≃L[ℝ] (Axis F → ℝ) := (flattenLinear F).toContinuousLinearEquiv

omit [NumberField F] in
theorem args_real (y : Axis F → ℝ) (i : RPlace F) :
    args F y i.val = (y (.inl i) : ℂ) := by
  simp [args,classify,i.property,SliceTop.place,SliceTop.splitTotal,SliceTop.splitPoly]

omit [NumberField F] in
theorem args_complex (y : Axis F → ℝ) (i : CPlace F) :
    args F y i.val = (y (.inr (i,false)) : ℂ) + Complex.I * (y (.inr (i,true)) : ℂ) := by
  have hn := InfinitePlace.not_isReal_iff_isComplex.mpr i.property
  simp [args,classify,hn,SliceTop.place,SliceTop.splitTotal,SliceTop.splitPoly]

theorem args_flatten (x : Coord F) (σ : InfinitePlace F) :
    args F (flatten F x) σ = placeValue F σ (combine F x) := by
  by_cases h : σ.IsReal
  · rw [args_real F _ ⟨σ,h⟩,placeValue,dif_pos h]
    rfl
  · let i : CPlace F := ⟨σ,InfinitePlace.not_isReal_iff_isComplex.mp h⟩
    rw [args_complex F _ i,placeValue,dif_neg h]
    change ((x.2 i).1 : ℂ) + Complex.I * ((x.2 i).2 : ℂ) =
      Complex.equivRealProdCLM.symm (x.2 i)
    apply Complex.ext <;> simp

end SlicePeriods
#print axioms SlicePeriods.flatten
#print axioms SlicePeriods.args_flatten
