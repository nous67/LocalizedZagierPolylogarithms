import ZagierExternal
import ZagierBernoulliTower

/-!
# From the unmodified regulator to the period on integral cycles

The tower index i means weight i+2. The prequotient starts one weight
earlier. The presentation, lifting, transform values, and regulator on
unmodified cycles remain arithmetic/analytic inputs. The correction on
modified cycles and on the integral primitive quotient is deduced.
-/
noncomputable section
open NumberField PeriodCriterion ZagierIntegral
open scoped Classical TensorProduct
namespace ZagierComplex
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 3600

variable (F : Type) [Field F] [NumberField F] (T : Tower F) (i : ℕ)

def reciprocal (a : Args F) : Args F :=
  ⟨a.val⁻¹,inv_ne_zero a.property.1,inv_ne_one.mpr a.property.2⟩

def rationalize (z : FormalZ F) : Args F →₀ ℚ :=
  Finsupp.linearCombination ℤ (fun x : Args F => Finsupp.single x (1:ℚ)) z

omit [NumberField F] in
theorem rat_apply {Y : Type} [AddCommGroup Y] [Module ℚ Y] (g : Args F → Y) (z : FormalZ F) :
    Finsupp.linearCombination ℚ g (rationalize F z) = Finsupp.linearCombination ℤ g z := by
  unfold rationalize
  rw [Finsupp.linearCombination_apply ℤ]
  simp only [Finsupp.sum,map_sum,map_zsmul,Finsupp.linearCombination_single,one_smul]
  rfl

def periodAt (v : Place F (i+2)) (x : Args F) : ℝ :=
  globalPeriod (i+2) (v.val.embedding x.val)

def regAt (v : Place F (i+2)) (y : ↥(T.d i).ker) : ℝ :=
  T.reg i (T.ι i y) v

section
variable [Module ℚ (T.M i)]
def present := Finsupp.linearCombination ℚ (T.sym i)

open ZagierBernoulli in
structure Witness (v : Place F (i+2)) where
  W : ZagierPrequotient.Tower (Args F)
  l : W.V →ₗ[ℚ] ℝ
  P : ∀ j, W.M j →ₗ[ℚ] ℝ
  L : Args F → ℕ → ℂ
  corrected : ∀ x, periodAt F i v x =
    component (i+2) (transform b (l (W.p x)) (L x) (i+2))
  flat : ∀ x j, j ≤ i+1 → P j (W.symbol j x) =
    component (j+1) (transform e (l (W.p x)) (L x) (j+1))
  relations : LinearMap.ker (present F T i) ≤ LinearMap.ker (W.pre i) ⊔
    Submodule.span ℚ (Set.range (ZagierPrequotient.Tower.inversion i (reciprocal F)))
  lifts : ∀ y : ↥(T.d i).ker, ∃ z, W.Cycle i z ∧ present F T i z = y.val
  regulator : ∀ z, W.Cycle i z → ∀ y : ↥(T.d i).ker, present F T i z = y.val →
    regAt F T i v y = ((i+1).factorial:ℝ) * P (i+1) (W.pre i z)

theorem from_flat (hw : ∀ v, Nonempty (Witness F T i v)) : ModifiedFormula F T i := by
  intro z hz
  funext v
  obtain ⟨w⟩ := hw v
  have hi (x : Args F) : periodAt F i v x = (-1:ℝ)^(i+3) * periodAt F i v (reciprocal F x) := by
    simp only [periodAt,reciprocal,map_inv₀]
    exact globalPeriod_inversion _ _
  have hu : present F T i (rationalize F z) = total F T i z := rat_apply F (T.sym i) z
  have hd : T.d i (present F T i (rationalize F z)) = 0 := (congrArg (T.d i) hu).trans hz
  have h := w.W.mod_reg i w.l _ w.P (periodAt F i v)
    (ZagierBernoulli.tower_expansion w.W i w.l w.P _ w.L w.corrected w.flat)
    (reciprocal F) hi (present F T i) w.relations (T.d i) (regAt F T i v)
    ((i+1).factorial:ℝ) w.lifts w.regulator (rationalize F z) hd
  rw [rat_apply] at h
  refine (congrArg (regAt F T i v)
    (show (⟨total F T i z,hz⟩ : ↥(T.d i).ker) = ⟨_,hd⟩ from Subtype.ext hu.symm)).trans (h.trans ?_)
  simp only [sumPeriods,LinearMap.toAddMonoidHom_coe,Finsupp.linearCombination_apply,
    Finsupp.sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,periodAt,globalValues]

end

variable [∀ j, Module ℚ (T.M j)] (hw : ∀ j, j ≤ i → ∀ v, Nonempty (Witness F T j v))

def from_witnesses : ∀ j, j ≤ i → Agreement F T j :=
  fun j hj => of_modified F T j (from_flat F T j (hw j hj))

include hw in
theorem rank_from_witnesses :
    Module.finrank ℚ (ℚ ⊗[ℤ] ↥(symbolMap F T i (from_witnesses F T i hw)).range) =
      if Even (i+2) then InfinitePlace.nrComplexPlaces F
      else InfinitePlace.nrRealPlaces F + InfinitePlace.nrComplexPlaces F :=
  rank F T i (from_witnesses F T i hw)

end ZagierComplex
#print axioms ZagierComplex.rank_from_witnesses
#print axioms ZagierComplex.rat_apply
#print axioms ZagierComplex.from_flat
