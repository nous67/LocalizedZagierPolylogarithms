import ZagierCovolumeCheck
import ZagierIndexRank
import ZagierRadial
import ZagierPlaceCheck

/-!
# The two external input theorems in all embedding coordinates

The comparison uses the integral cycle quotient. The lattice condition
refers only to an ambient rational basis, with no rank or finiteness
condition on the image of the symbol map. The individual special-value
identity appears in a separate proposition.
-/
noncomputable section
open Module NumberField PeriodCriterion ZagierIntegral ZagierReference
open scoped Classical TensorProduct
namespace BBDR
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 600
set_option maxRecDepth 4300
variable (F : Type) [Field F] (i : ℕ)

/-- A real coordinate of a single-valued period as in (4.2) and (4.3). -/
structure AnalyticValue (m : ℕ) where
  P : ℂ → ℝ
  cont : ContinuousOn P {z | z ≠ 0 ∧ z ≠ 1}
  disc : ∀ z, z ≠ 0 → ‖z‖ < 1 → P z = zagier m z
  inversion : ∀ z, z ≠ 0 → z ≠ 1 → P z = (-1:ℝ)^(m+1) * P z⁻¹

def canonical : AnalyticValue (i+2) where
  P := globalPeriod (i+2)
  cont := globalPeriod_continuous (by omega)
  disc _ _ h := globalPeriod_closed _ h.le
  inversion z _ _ := globalPeriod_inversion _ z

def evaluate (p : AnalyticValue (i+2)) : FormalZ F →+ All F :=
  (Finsupp.linearCombination ℤ (fun a : Args F => fun φ : F →+* ℂ =>
    p.P (φ a.val))).toAddMonoidHom

theorem evaluate_eq (p : AnalyticValue (i+2)) :
    evaluate F i p = allPeriods F i := by
  have he : (fun a : Args F => fun φ : F →+* ℂ => p.P (φ a.val)) =
      (fun a : Args F => fun φ : F →+* ℂ => globalPeriod (i+2) (φ a.val)) := by
    funext a φ
    exact (globalPeriod_unique (by omega : 1 < i+2) p.cont p.disc p.inversion
      ((map_ne_zero φ).mpr a.property.1)
      (fun h => a.property.2 (φ.injective (h.trans (map_one φ).symm)))).symm
  unfold evaluate allPeriods
  rw [he]

theorem same_relations (p : AnalyticValue (i+2)) (z : FormalZ F) :
    realize F (globalValues F) i z = 0 ↔
      sumBoundary F (globalValues F) i z = 0 ∧ evaluate F i p z = 0 := by
  rw [evaluate_eq,period_zero_iff,sumBoundary_eq,sumPeriods_eq]
  exact ⟨fun h => by rw [h,map_zero,map_zero]; exact ⟨rfl,rfl⟩,
    fun h => inj F (globalValues F) i _ h.1 h.2⟩

variable [NumberField F]

/-- The ambient lattice columns and the period comparison, from Theorems
2.2 and 4.7. Coordinates on R(i+1) are ordinary real or imaginary parts. -/
structure Input where
  K : Type
  [addK : AddCommGroup K]
  [modK : Module ℚ K]
  k : Basis (Place F (i+2)) ℚ K
  regulator : K →ₗ[ℚ] All F
  parity : ∀ y, Parity F i (regulator y)
  lattice : LinearIndependent ℝ (fun j => regulator (k j))
  poly : AnalyticValue (i+2)
  ψ : Quot F i →+ K
  formula : ∀ z : Cycle F i, regulator (ψ (mk F i z)) =
    ((i+1).factorial:ℝ) • evaluate F i poly z.val

attribute [instance] Input.addK Input.modK
variable (R : Input F i)

def Input.diagram : Zagier.Diagram F i where
  K := R.K
  k := R.k
  reg := ((project F i).restrictScalars ℚ).comp R.regulator
  independent := project_independent F i _ (fun j => R.parity (R.k j)) R.lattice
  ψ := R.ψ.comp (equiv F i).symm.toAddMonoidHom
  commutes x := by
    obtain ⟨z,rfl⟩ := onCycles_surjective F (globalValues F) i x
    change project F i (R.regulator (R.ψ ((equiv F i).symm (onCycles F (globalValues F) i z)))) = _
    rw [← equiv_mk,AddEquiv.symm_apply_apply,R.formula,evaluate_eq,map_smul,project_periods,
      equiv_mk,onCycles_period]

theorem Input.range_eq :
    (R.diagram F i).ψ.range = R.ψ.range := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨(equiv F i).symm x,rfl⟩
  · rintro ⟨x,rfl⟩
    refine ⟨equiv F i x,?_⟩
    exact congrArg R.ψ ((equiv F i).symm_apply_apply x)

def Input.volume : Prop :=
  ∃ q : ℚ, q ≠ 0 ∧
    (dedekindZeta F (↑(i+2:ℕ))).re * Real.sqrt |(NumberField.discr F : ℝ)| =
    (q:ℝ) * Real.pi ^ ((i+2) * (finrank ℚ F - Fintype.card (Place F (i+2)))) *
      |(basis F i).det (fun j => project F i (R.regulator (R.k j)))|

theorem Input.volume_iff : R.volume F i ↔ (R.diagram F i).borel F i :=
  ((R.diagram F i).borel_iff_absolute F i R.k).symm

variable (lower : ∀ j, j < i → Nonempty (Input F j))

include lower in
theorem earlier (j : ℕ) (hj : j < i) : Nonempty (Zagier.Diagram F j) :=
  ⟨(lower j hj).some.diagram F j⟩

include lower

/-- Additive rank of the image in Theorem 4.7, without a volume hypothesis. -/
theorem rank :
    finrank ℚ (ℚ ⊗[ℤ] ↥R.ψ.range) =
      if Even (i+2) then InfinitePlace.nrComplexPlaces F
      else InfinitePlace.nrRealPlaces F + InfinitePlace.nrComplexPlaces F := by
  rw [← R.range_eq F i]
  exact Zagier.image_rank F i (R.diagram F i) (earlier F i lower)

theorem localized {η : ℝ} (hη : 0 < η) :
    ∃ w : Place F (i+2) → Cycle F i,
      (∀ j x, x ∈ (w j).val.support → region F η x.val) ∧
      (∃ B : Basis (Place F (i+2)) ℚ R.K, ∀ j, B j = R.ψ (mk F i (w j))) ∧
      (basis F i).det (fun j => classicalColumn F i (w j).val) ≠ 0 := by
  obtain ⟨w,hs,⟨b,hb⟩,hd⟩ :=
    Zagier.local_primitive_basis F i (R.diagram F i) (earlier F i lower) hη
  refine ⟨w,hs,⟨b,fun j => (hb j).trans ?_⟩,hd⟩
  exact congrArg R.ψ ((equiv F i).symm_apply_apply (mk F i (w j)))

theorem determinant {η : ℝ} (hη : 0 < η) (hv : R.volume F i) :
    ClassicalConclusion F (globalValues F) i η ((R.diagram F i).comparison F i) :=
  Zagier.classical_formula F i (R.diagram F i) (earlier F i lower) hη
    ((R.volume_iff F i).mp hv)

end BBDR
#print axioms BBDR.canonical
#print axioms BBDR.evaluate_eq
#print axioms BBDR.same_relations
#print axioms BBDR.Input.diagram
#print axioms BBDR.Input.range_eq
#print axioms BBDR.Input.volume_iff
#print axioms BBDR.rank
#print axioms BBDR.localized
#print axioms BBDR.determinant
