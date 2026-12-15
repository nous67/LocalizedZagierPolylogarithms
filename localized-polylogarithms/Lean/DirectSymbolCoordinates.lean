import DirectSymbolPowers

/-!
# The concrete lower coordinates and full column

The bottom coordinate has an alternating pair and i further copies
of the logarithm. For each weight m+2 below i+2 there is one tensor
per retained infinite place. The top vector consists of the periods.
-/

noncomputable section
open NumberField PeriodCriterion Finset
open scoped Classical TensorProduct
namespace DirectSymbol
set_option maxHeartbeats 2400000

variable (F : Type) [Field F] [NumberField F] (i : ℕ)

abbrev TailRow (m : Fin i) := Place F (m.val+2) → TensorPower ℝ (i-m.val) (RealLog F)
abbrev Tails := ∀ m : Fin i, TailRow F i m
abbrev Low := Bottom (RealLog F) i × Tails F i
abbrev TopRow := Place F (i+2) → ℝ
abbrev Full := Low F i × TopRow F i

def injectBottom : Bottom (RealLog F) i →ₗ[ℝ] Low F i := LinearMap.inl ℝ _ _

def injectPeriod (m : Fin i) (σ : Place F (m.val+2)) :
    TensorPower ℝ (i-m.val) (RealLog F) →ₗ[ℝ] Low F i :=
  (LinearMap.inr ℝ _ (Tails F i)).comp ((LinearMap.single ℝ (TailRow F i) m).comp
    (LinearMap.single ℝ (fun _ : Place F (m.val+2) => TensorPower ℝ (i-m.val) (RealLog F)) σ))

def lowerVector (x : F) : Low F i :=
  let p := logValue (canonical F) x
  let q := logValue (canonical F) (1-x)
  (bottom i q p,fun m σ => period F (m.val+2) σ x • pure (i-m.val) p)

def fullVector (x : F) : Full F i := (lowerVector F i x, periods F (i+2) x)

theorem period_sum (x : F) (p : RealLog F) (m : Fin i) :
    (∑ σ : Place F (m.val+2), period F (m.val+2) σ x • injectPeriod F i m σ (pure (i-m.val) p)) =
      (LinearMap.inr ℝ (Bottom (RealLog F) i) (Tails F i))
        (LinearMap.single ℝ (TailRow F i) m
          (fun σ => period F (m.val+2) σ x • pure (i-m.val) p)) := by
  let v : TailRow F i m := fun σ => period F (m.val+2) σ x • pure (i-m.val) p
  let inn := (LinearMap.inr ℝ (Bottom (RealLog F) i) (Tails F i)).comp
    (LinearMap.single ℝ (TailRow F i) m)
  have h : ∑ σ : Place F (m.val+2),
      (LinearMap.single ℝ (fun _ : Place F (m.val+2) => TensorPower ℝ (i-m.val) (RealLog F))
        σ (v σ)) = v := by
    simp only [LinearMap.single_apply, Finset.univ_sum_single]
  have he := congrArg inn h
  rw [map_sum] at he
  simp only [v,map_smul] at he
  exact he

theorem lowerVector_eq (x : F) :
    lowerVector F i x = column i (injectBottom F i) (injectPeriod F i) x
      (logValue (canonical F) (1-x)) (logValue (canonical F) x) := by
  let p := logValue (canonical F) x
  let v : Tails F i := fun m σ => period F (m.val+2) σ x • pure (i-m.val) p
  have he : (∑ m, LinearMap.single ℝ (TailRow F i) m (v m)) = v := by
    simp only [LinearMap.single_apply, Finset.univ_sum_single]
  unfold column
  simp_rw [period_sum,← map_sum]
  change lowerVector F i x = injectBottom F i _ +
    LinearMap.inr ℝ _ (Tails F i) (∑ m, LinearMap.single ℝ (TailRow F i) m (v m))
  rw [he]
  exact Prod.ext (add_zero _).symm (zero_add _).symm

def unitVector (σ : Place F (i+2)) : TopRow F i := Pi.single σ 1

theorem top_sum (y : TopRow F i) : (∑ σ, y σ • unitVector F i σ) = y := by
  funext τ
  rw [sum_apply]
  simp [unitVector,Pi.single_apply]

end DirectSymbol
#print axioms DirectSymbol.period_sum
#print axioms DirectSymbol.lowerVector_eq
#print axioms DirectSymbol.top_sum
