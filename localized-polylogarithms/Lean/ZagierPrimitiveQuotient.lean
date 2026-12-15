import ZagierGlobalValues
import ZagierLocalizationReference

/-!
# The integral cycle quotient in the regulator comparison

The source of the comparison in Theorem 4.7 of Besser, Buckingham, de Jeu
and Roblot is the kernel of the differential modulo the cycles of zero
period. Restrict the period map to the kernel before taking the quotient.
The recursive joint image realizes this quotient integrally, without
any hypothesis on an ambient regulator.
-/

noncomputable section
open ZagierIntegral ZagierReference
namespace BBDR
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 3400

variable (F : Type) [Field F] (i : ℕ)

abbrev Cycle := ↥(Cycles F (globalValues F) i)

def cyclePeriod : Cycle F i →+ Reg F i :=
  (sumPeriods F (globalValues F) i).comp (Cycles F (globalValues F) i).subtype

abbrev zeroPeriods := (cyclePeriod F i).ker

theorem mem_zeroPeriods (z : Cycle F i) :
    z ∈ zeroPeriods F i ↔ sumPeriods F (globalValues F) i z.val = 0 := Iff.rfl

abbrev Quot := Cycle F i ⧸ zeroPeriods F i

def mk : Cycle F i →+ Quot F i := QuotientAddGroup.mk' (zeroPeriods F i)

theorem mk_surjective : Function.Surjective (mk F i) :=
  QuotientAddGroup.mk'_surjective _

theorem mk_eq_zero_iff (z : Cycle F i) :
    mk F i z = 0 ↔ sumPeriods F (globalValues F) i z.val = 0 :=
  (QuotientAddGroup.eq_zero_iff _).trans (mem_zeroPeriods F i z)

def period : Quot F i →+ Reg F i :=
  QuotientAddGroup.lift (zeroPeriods F i) (cyclePeriod F i) le_rfl

@[simp] theorem period_mk (z : Cycle F i) :
    period F i (mk F i z) = sumPeriods F (globalValues F) i z.val := rfl

theorem zeroPeriods_eq :
    zeroPeriods F i = (onCycles F (globalValues F) i).ker := by
  apply SetLike.ext
  intro z
  rw [mem_zeroPeriods,AddMonoidHom.mem_ker,← onCycles_period]
  constructor
  · intro h
    exact Subtype.ext (inj F (globalValues F) i _
      (onCycles F (globalValues F) i z).property h)
  · intro h
    rw [h,AddSubgroup.coe_zero,map_zero]

def equiv : Quot F i ≃+ ↥(Primitives F (globalValues F) i) :=
  (QuotientAddGroup.quotientAddEquivOfEq (zeroPeriods_eq F i)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (onCycles F (globalValues F) i)
      (onCycles_surjective F (globalValues F) i))

@[simp] theorem equiv_mk (z : Cycle F i) :
    equiv F i (mk F i z) = onCycles F (globalValues F) i z := rfl

theorem period_equiv (q : Quot F i) :
    π F (globalValues F) i (equiv F i q).val = period F i q := by
  obtain ⟨z,rfl⟩ := mk_surjective F i q
  rw [equiv_mk,period_mk,onCycles_period]

theorem period_symm (x : Primitives F (globalValues F) i) :
    period F i ((equiv F i).symm x) = π F (globalValues F) i x.val := by
  rw [← period_equiv,AddEquiv.apply_symm_apply]

theorem period_injective : Function.Injective (period F i) := by
  intro q t h
  obtain ⟨x,rfl⟩ := mk_surjective F i q
  obtain ⟨y,rfl⟩ := mk_surjective F i t
  apply sub_eq_zero.mp
  rw [← map_sub,mk_eq_zero_iff]
  change cyclePeriod F i (x-y) = 0
  rw [map_sub,sub_eq_zero]
  exact h

end BBDR
#print axioms BBDR.mk_eq_zero_iff
#print axioms BBDR.equiv
#print axioms BBDR.equiv_mk
#print axioms BBDR.period_equiv
#print axioms BBDR.period_symm
#print axioms BBDR.period_injective
