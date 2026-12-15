import GoncharovFullBasic

/-! # CMRR §2.1, degree one, including coincident endpoints -/

noncomputable section
open scoped TensorProduct Classical
namespace GoncharovCut.Presentation.SourceAffine.One
open Full
set_option maxHeartbeats 3100000

variable {F : Type*} [Field F]

abbrev Pairs (F : Type*) := (F × F) →₀ ℚ

def pair (x y : F) : Pairs F := Finsupp.single (x,y) 1

inductive Relation (F : Type*) [Field F] : Pairs F → Prop where
  | A1 (x y : F) : Relation F (pair x y - pair y x)
  | A2 (x y b : F) : Relation F (pair (x+b) (y+b) - pair x y)
  | A3 (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
      Relation F (pair 0 x + pair 0 y - pair 0 (x*y))
  | A5 : Relation F (pair 0 0)
  | A6 : Relation F (pair 1 0)

def relations (F : Type*) [Field F] : Submodule ℚ (Pairs F) :=
  Submodule.span ℚ {z | Relation F z}

abbrev Q (F : Type*) [Field F] := Pairs F ⧸ relations F

def sym (x y : F) : Q F := (relations F).mkQ (pair x y)

theorem vanishes {z : Pairs F} (hz : Relation F z) : (relations F).mkQ z = 0 := by
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span hz

theorem shift (x y : F) : sym x y = sym 0 (y-x) := by
  have he := vanishes (Relation.A2 x y (-x))
  rw [map_sub,sub_eq_zero,add_neg_cancel,← sub_eq_add_neg] at he
  exact he.symm

theorem mul (x y : Fˣ) : sym 0 ((x*y:Fˣ):F) = sym 0 (x:F) + sym 0 (y:F) := by
  have he := vanishes (Relation.A3 _ _ x.ne_zero y.ne_zero)
  rw [map_sub,map_add,sub_eq_zero] at he
  exact he.symm

variable (F : Type*) [Field F]

def unitsMap : Additive Fˣ →+ Q F where
  toFun x := sym 0 (x.toMul:F)
  map_zero' := by
    have he := mul (1:Fˣ) 1
    rw [one_mul] at he
    exact add_left_cancel ((add_zero _).trans he).symm
  map_add' x y := mul x.toMul y.toMul

def fromLog : G F →ₗ[ℚ] Q F := (unitsMap F).toIntLinearMap.liftBaseChange ℚ

theorem fromLog_unit (x : Fˣ) : fromLog F (log (x:F)) = sym 0 (x:F) := by
  rw [log_unit,fromLog,LinearMap.liftBaseChange_tmul,one_smul]
  rfl

def raw : Pairs F →ₗ[ℚ] G F :=
  Finsupp.linearCombination ℚ (fun xy : F × F => log (xy.2-xy.1))

theorem raw_pair (x y : F) : raw F (pair x y) = log (y-x) := by
  rw [pair,raw,Finsupp.linearCombination_single,one_smul]

theorem compatible : relations F ≤ LinearMap.ker (raw F) := by
  apply Submodule.span_le.mpr
  intro z hz
  change Relation F z at hz
  change raw F z = 0
  cases hz with
  | A1 x y => rw [map_sub,raw_pair,raw_pair,log_symm y x,sub_self]
  | A2 x y b => rw [map_sub,raw_pair,raw_pair,add_sub_add_right_eq_sub,sub_self]
  | A3 x y hx hy => simp only [map_sub,map_add,raw_pair,sub_zero,log_mul hx hy,sub_self]
  | A5 => simp [raw_pair]
  | A6 => simp [raw_pair]

def toLog : Q F →ₗ[ℚ] G F := (relations F).liftQ (raw F) (compatible F)

theorem toLog_sym (x y : F) : toLog F (sym x y) = log (y-x) := raw_pair F x y

theorem leftInv (y : Q F) : fromLog F (toLog F y) = y := by
  obtain ⟨u,rfl⟩ := (relations F).mkQ_surjective y
  have he : ((fromLog F).comp (toLog F)).comp (relations F).mkQ = (relations F).mkQ := by
    apply Finsupp.lhom_ext'
    rintro ⟨a,b⟩
    apply LinearMap.ext_ring
    change fromLog F (toLog F (sym a b)) = sym a b
    rw [toLog_sym,shift a b]
    by_cases h : b-a = 0
    · rw [h,log_zero,map_zero]
      exact (vanishes Relation.A5).symm
    exact fromLog_unit F (Units.mk0 (b-a) h)
  exact LinearMap.congr_fun he u

theorem rightInv (y : G F) : toLog F (fromLog F y) = y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul q x =>
    have he : q ⊗ₜ[ℤ] x = q • log (x.toMul:F) := by
      rw [log_unit,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
      rfl
    rw [he,map_smul,map_smul,fromLog_unit,toLog_sym,sub_zero]

def equivalence : Q F ≃ₗ[ℚ] G F :=
  LinearEquiv.ofLinear (toLog F) (fromLog F) (LinearMap.ext (rightInv F)) (LinearMap.ext (leftInv F))

theorem equivalence_sym (x y : F) : equivalence F (sym x y) = log (y-x) :=
  toLog_sym F x y

end GoncharovCut.Presentation.SourceAffine.One
open GoncharovCut.Presentation.SourceAffine.One
#print axioms equivalence
#print axioms equivalence_sym
