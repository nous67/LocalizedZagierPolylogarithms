import JointBoundary
import ZagierClassical

/-! Common representatives over the full window, with no prime cutoff.
The domain is a single subgroup of finite integral sums. The subgroups
in all the displayed weights use the original integral differentials. -/
open NumberField Module PeriodCriterion Goncharov ZagierIntegral ZagierReference
open scoped Classical TensorProduct
noncomputable section
namespace ArithmeticLocalization.Local
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 380000
set_option maxRecDepth 4400

abbrev Window (F : Type) [Field F] [NumberField F] (η : ℝ) :=
  Finsupp.supported ℤ ℤ {a : Args F | region F η a.val}

variable {F : Type} [Field F] [NumberField F] {i : ℕ} {η : ℝ}

def boundary (F : Type) [Field F] [NumberField F] (v : Values F) (i : ℕ) (η : ℝ) :
    Window F η →+ Boundaries F v i where
  toFun z j := sumBoundary F v j.val z.val
  map_zero' := by funext j; simp
  map_add' u w := by funext j; simp

abbrev Common (F : Type) [Field F] [NumberField F] (v : Values F) (i : ℕ) (η : ℝ) :=
  (boundary F v i η).ker

variable {v : Values F}

def atWeight (j : Wt i) : Common F v i η →+ Cycles F v j.val where
  toFun z := ⟨z.val.val,congrFun (show boundary F v i η z.val = 0 from z.property) j⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem support (z : Common F v i η) (a : Args F) (ha : a ∈ z.val.val.support) :
    region F η a.val := (Finsupp.mem_supported ℤ _).mp z.val.property ha

def test (v : Values F) (η : ℝ) (L : Forms F i) : Window F η →+ ℝ where
  toFun z := ∑ j, L j (sumPeriods F v j.val z.val)
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

theorem annihilator (hη : 0 < η) (hv : Agrees F v i η)
    (hr : ∀ j, j < i → RationalPeriods F v j)
    (L : Forms F i) (h : ∀ z : Common F v i η, test v η L z.val = 0) : L = 0 := by
  obtain ⟨g,hg⟩ := ZagierSplit.factor (boundary F v i η) (test v η L)
    (fun z hz => h ⟨z,hz⟩)
  apply joint_separation hη v hv hr L g
  intro x
  let a : Args F := ⟨x.val,ZagierSpan.excludes F x.property⟩
  let z : Window F η := ⟨Finsupp.single a 1,Finsupp.single_mem_supported _ _
    (show a ∈ {a : Args F | region F η a.val} from x.property)⟩
  simpa [z,a,test,boundary,sumPeriods,sumBoundary,Finsupp.linearCombination_single] using hg z

abbrev Comparisons (F : Type) [Field F] (v : Values F) (i : ℕ) :=
  ∀ j : Wt i, Comparison F v j.val

variable (R : Comparisons F v i)

abbrev Tuple := ∀ j, (R j).K

def images (η : ℝ) : Common F v i η →+ Tuple R where
  toFun z j := (R j).ψ (atWeight j z)
  map_zero' := by funext j; simp
  map_add' _ _ := by funext j; simp

def lift (η : ℝ) : (ℚ ⊗[ℤ] ↥(Common F v i η)) →ₗ[ℚ] Tuple R :=
  (images R η).toIntLinearMap.liftBaseChange ℚ

def evaluate (φ : Dual ℚ (Tuple R)) (j : Wt i) : (R j).K →ₗ[ℚ] ℝ :=
  (Algebra.linearMap ℚ ℝ).comp (φ.comp (LinearMap.single ℚ (fun j => (R j).K) j))

def pulled (φ : Dual ℚ (Tuple R)) : Forms F i := fun j =>
  (((j.val+1).factorial : ℝ)) •
    (((evaluate R φ j).liftBaseChange ℝ).comp (R j).r.symm.toLinearMap)

omit [NumberField F] in
theorem pulled_value (φ : Dual ℚ (Tuple R)) (j : Wt i) (x : (R j).K) :
    pulled R φ j ((R j).r ((1:ℝ) ⊗ₜ[ℚ] x)) =
      ((j.val+1).factorial : ℝ) * evaluate R φ j x := by
  simp [pulled]

omit [NumberField F] in
theorem evaluate_sum (φ : Dual ℚ (Tuple R)) (x : Tuple R) :
    ∑ j, evaluate R φ j (x j) = (φ x : ℝ) := by
  change (∑ j, (φ (Pi.single j (x j)) : ℝ)) = _
  rw [← Rat.cast_sum,← map_sum,Finset.univ_sum_single]

omit [NumberField F] in
theorem pulled_injective (φ : Dual ℚ (Tuple R)) (h : pulled R φ = 0) : φ = 0 := by
  apply LinearMap.ext
  intro x
  have e (j : Wt i) : evaluate R φ j (x j) = 0 := by
    have t := pulled_value R φ j (x j)
    rw [h,Pi.zero_apply,LinearMap.zero_apply] at t
    exact (mul_eq_zero.mp t.symm).resolve_left (by positivity)
  have hx : (φ x : ℝ) = 0 := by rw [← evaluate_sum]; simp [e]
  exact_mod_cast hx

theorem on_common (φ : Dual ℚ (Tuple R)) (z : Common F v i η) :
    test v η (pulled R φ) z.val = (φ (images R η z) : ℝ) := by
  rw [← evaluate_sum]
  change (∑ j, pulled R φ j (sumPeriods F v j.val z.val.val)) = _
  apply Finset.sum_congr rfl
  intro j _
  have e := pulled_value R φ j ((R j).ψ (atWeight j z))
  rw [(R j).reg,map_smul,smul_eq_mul] at e
  exact mul_left_cancel₀ (by positivity : ((j.val+1).factorial : ℝ) ≠ 0) e

/-- Rational simultaneous representatives in any nonempty midpoint
window. Each comparison is a single-weight one from the main project.
There is no hypothesis of simultaneous real or rational spanning. -/
theorem onto (hη : 0 < η) (hv : Agrees F v i η) :
    Function.Surjective (lift R η) := by
  apply LinearMap.range_eq_top.mp
  by_contra hn
  obtain ⟨φ,hφ,he⟩ := (LinearMap.range (lift R η)).exists_dual_map_eq_bot_of_lt_top
    (lt_top_iff_ne_top.mpr hn) inferInstance
  apply hφ
  apply pulled_injective
  apply annihilator hη hv
  · exact fun j hj => Reference.rational F v j (Comparison.ref F v j (R ⟨j,by omega⟩))
  intro z
  rw [on_common]
  have hm : φ (images R η z) ∈ (LinearMap.range (lift R η)).map φ := by
    refine ⟨_,⟨(1:ℚ) ⊗ₜ[ℤ] z,?_⟩,rfl⟩
    change (1:ℚ) • images R η z = images R η z
    rw [one_smul]
  rw [he,Submodule.mem_bot] at hm
  rw [hm,Rat.cast_zero]

/-- A single nonzero denominator suffices for all weights together. -/
theorem common_multiple (hη : 0 < η) (hv : Agrees F v i η) (x : Tuple R) :
    ∃ (n : ℤ) (z : Common F v i η), 0 < n ∧ images R η z = n • x := by
  obtain ⟨u,hu⟩ := onto R hη hv x
  obtain ⟨n,z,hn,hz⟩ := ZagierLocalization.clear u
  have e := congrArg (lift R η) hz
  rw [map_zsmul,hu] at e
  change n • x = (1:ℚ) • images R η z at e
  rw [one_smul] at e
  exact ⟨n^2,n • z,sq_pos_of_ne_zero hn,by rw [map_zsmul,← e,pow_two,mul_smul]⟩

end ArithmeticLocalization.Local
#print axioms ArithmeticLocalization.Local.annihilator
#print axioms ArithmeticLocalization.Local.on_common
#print axioms ArithmeticLocalization.Local.onto
#print axioms ArithmeticLocalization.Local.common_multiple
