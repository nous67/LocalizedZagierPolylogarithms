import GoncharovTriPeriod
import GoncharovPolyInversion

/-!
# Period relations tested on a single closed unit disc

At a fixed place the outside symbols can be reflected inside. The formal
inversion theorem and the even logarithmic corrections give exactly the
same sign. In weights two and three the period relations are theorems.
-/
noncomputable section
open scoped Classical
open Goncharov GoncharovPeriod Finset ZagierIntegral
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
set_option synthInstance.maxSize 860
set_option maxRecDepth 4100

theorem lowerLogSum_inv (j : ℕ) (c : ℕ → ℝ) (z : ℂ) :
    BBDR.lowerLogSum j c z⁻¹ = (-1:ℝ)^(j+1) * BBDR.lowerLogSum j c z := by
  rw [BBDR.lowerLogSum,BBDR.lowerLogSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨hmem,he⟩ := Finset.mem_filter.mp hk
  have hkj := (Finset.mem_Icc.mp hmem).2
  have hs : (-1:ℝ)^(j+2-k+1) = (-1:ℝ)^(j+1) := by
    calc
      _ = (-1:ℝ)^(j+2-k+1) * (-1:ℝ)^k := by rw [he.neg_one_pow,mul_one]
      _ = _ := by rw [← pow_add,show j+2-k+1+k = j+1+2 by omega,pow_add]; ring
  rw [globalPeriod_inv,norm_inv,Real.log_inv,he.neg_pow,hs]
  ring

def triangularValue (j : ℕ) (z : ℂ) : ℝ :=
  globalPeriod (j+2) z + BBDR.lowerLogSum j (BBDR.krsCoeff (j+2)) z

theorem triangularValue_inv (j : ℕ) (z : ℂ) :
    triangularValue j z⁻¹ = (-1:ℝ)^(j+1) * triangularValue j z := by
  rw [triangularValue,triangularValue,globalPeriod_inv,lowerLogSum_inv,
    show j+2+1 = j+1+2 by omega,pow_add]
  ring

variable (F : Type) [Field F] [NumberField F] (i : ℕ)

def invArg (x : Args F) : Args F :=
  ⟨x.val⁻¹,inv_ne_zero x.property.1,mt inv_eq_one.mp x.property.2⟩

theorem integralSymbol_inv (j : ℕ) (x : Args F) :
    integralSymbol F j (invArg F x) = (-1:ℚ)^(j+1) • integralSymbol F j x := by
  apply Subtype.ext
  exact formal_poly_inv_all F j x.val

variable (j : ℕ) (σ : PeriodCriterion.Place F (j+2))

abbrev ClosedArgs := { x : Args F // ‖σ.val.embedding x.val‖ ≤ 1 }

theorem closed_extends
    (f : ↥((formal F).K (j+2)) →ₗ[ℚ] ℝ)
    (hf : ∀ x : ClosedArgs F j σ,
      f (integralSymbol F j x.val) = normalized (j+2) (σ.val.embedding x.val.val))
    (x : Args F) :
    f (integralSymbol F j x) = triangularValue j (σ.val.embedding x.val) := by
  rcases le_or_gt ‖σ.val.embedding x.val‖ 1 with hx|hx
  · exact (hf ⟨x,hx⟩).trans (global_normalized _ _ hx).symm
  have hi : ‖σ.val.embedding (invArg F x).val‖ ≤ 1 := by
    rw [invArg,map_inv₀,norm_inv]
    exact inv_le_one_of_one_le₀ hx.le
  have he : f (integralSymbol F j (invArg F x)) =
      triangularValue j (σ.val.embedding (invArg F x).val) :=
    (hf ⟨_,hi⟩).trans (global_normalized _ _ hi).symm
  rw [integralSymbol_inv,map_smul,Rat.smul_def,invArg,map_inv₀,triangularValue_inv] at he
  push_cast at he
  exact mul_left_cancel₀ (by exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) he

/-- Only relations on classical symbols of weights 4 through i+2
inside one chosen closed disc are required in each coordinate. -/
def ClosedRelations : Prop :=
  ∀ j, 4 ≤ j+2 → j ≤ i → ∀ (σ : PeriodCriterion.Place F (j+2)),
    LinearMap.ker (Finsupp.linearCombination ℚ fun x : ClosedArgs F j σ =>
      integralSymbol F j x.val) ≤
    LinearMap.ker (Finsupp.linearCombination ℚ fun x : ClosedArgs F j σ =>
      normalized (j+2) (σ.val.embedding x.val.val))

theorem closed_iff_global : ClosedRelations F i ↔ GlobalTest F i := by
  constructor
  · intro h j hj
    by_cases hn : 4 ≤ j+2
    · have h' := fun σ => (relations_iff_linear _ _).mp (h j hn hj σ)
      choose f hf using h'
      exact (relations_iff_linear _ _).mpr ⟨LinearMap.pi f,
        fun x => funext fun σ => closed_extends F j σ (f σ) (hf σ) x⟩
    · exact GoncharovBW.pair_global F j (by omega)
  intro h j hn hj σ
  obtain ⟨p,hp⟩ := (global_iff F i).mp h
  refine (relations_iff_linear _ _).mpr ⟨(LinearMap.proj σ).comp (p j),fun x => ?_⟩
  exact (hp j hj x.val σ).trans (global_normalized _ _ x.property)

theorem closed_iff_values : ClosedRelations F i ↔ ∃ p : Periods F, GlobalValues F i p :=
  (closed_iff_global F i).trans (global_iff F i)

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms lowerLogSum_inv
#print axioms triangularValue_inv
#print axioms integralSymbol_inv
#print axioms closed_extends
#print axioms closed_iff_global
#print axioms closed_iff_values
