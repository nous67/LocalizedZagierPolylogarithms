import ZagierComplexDescent
import ZagierLogTerms
import ZagierBorelScale

/-!
# From external symbol complexes to the localized regulator and determinant

The source of the comparison is constructed here. Agreement is required
only on cycles, with no statement about the rank of the symbol image.
A second route accepts the KRS triangular period identity on generators.
-/
noncomputable section
open Module NumberField PeriodCriterion ZagierIntegral ZagierReference
open scoped Classical TensorProduct
namespace ZagierComplex
set_option maxHeartbeats 6900000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 650
set_option maxRecDepth 1500

variable (F : Type) [Field F] [NumberField F] (T : Tower F) (i : ℕ)

/-- De Jeu route. The unmodified and modified cycles are not identified:
the agreement in this hypothesis is on the modified complex. -/
def ModifiedFormula : Prop :=
  ∀ z : FormalZ F, ∀ h : T.d i (total F T i z) = 0,
    T.reg i (T.ι i ⟨total F T i z,h⟩) =
      ((i+1).factorial:ℝ) • sumPeriods F (globalValues F) i z

theorem of_modified (h : ModifiedFormula F T i) : Agreement F T i :=
  fun z _ => h z

/-- Here the normalization of the embedding of external cycles absorbs
the factorial. The extra summands may be nonzero on single symbols. -/
theorem of_triangular (p : T.M i →+ Reg F i)
    (hp : ∀ y : (T.d i).ker, T.reg i (T.ι i y) = ((i+1).factorial:ℝ) • p y.val)
    (c : ℕ → ℝ)
    (hs : ∀ a : Args F, ∀ v : Place F (i+2),
      p (T.sym i a) v = globalPeriod (i+2) (v.val.embedding a.val) +
        BBDR.lowerLogSum i c (v.val.embedding a.val)) :
    Agreement F T i := by
  intro z hz h
  rw [hp]
  have he := BBDR.logTerms_cycles F i c (p.comp (total F T i))
    (fun a v => by rw [AddMonoidHom.comp_apply,single]; exact hs a v) z hz
  exact congrArg (fun w => ((i+1).factorial:ℝ) • w) he

theorem of_krs (p : T.M i →+ Reg F i)
    (hp : ∀ y : (T.d i).ker, T.reg i (T.ι i y) = ((i+1).factorial:ℝ) • p y.val)
    (hs : ∀ a : Args F, ∀ v : Place F (i+2),
      p (T.sym i a) v = globalPeriod (i+2) (v.val.embedding a.val) +
        BBDR.lowerLogSum i (BBDR.krsCoeff (i+2)) (v.val.embedding a.val)) :
    Agreement F T i := of_triangular F T i p hp _ hs

variable (ha : ∀ j, j ≤ i → Agreement F T j)

def onCycle : ↥(Cycles F (globalValues F) i) →+ (T.d i).ker :=
  ((total F T i).comp (Cycles F (globalValues F) i).subtype).codRestrict _ fun z =>
    compatible F T i (fun j hj => ha j hj.le) _ z.property

theorem onCycle_formula (z : Cycles F (globalValues F) i) :
    T.reg i (T.ι i (onCycle F T i ha z)) =
      ((i+1).factorial:ℝ) • sumPeriods F (globalValues F) i z.val :=
  ha i le_rfl z.val z.property _

theorem kernel :
    ((T.ι i).comp (onCycle F T i ha)).ker = (onCycles F (globalValues F) i).ker := by
  apply SetLike.ext
  intro z
  rw [← BBDR.zeroPeriods_eq,BBDR.mem_zeroPeriods]
  change T.ι i (onCycle F T i ha z) = 0 ↔ _
  constructor
  · intro h
    have he := onCycle_formula F T i ha z
    rw [h,map_zero] at he
    exact (smul_eq_zero.mp he.symm).resolve_left (by exact_mod_cast (Nat.factorial_pos (i+1)).ne')
  · intro h
    apply reg_injective F T i
    rw [onCycle_formula,h,smul_zero,map_zero]

def symbolMap : ↥(Primitives F (globalValues F) i) →+ T.K i :=
  let q := onCycles F (globalValues F) i
  let s := (onCycles_surjective F (globalValues F) i).hasRightInverse.choose
  q.liftOfRightInverse s (onCycles_surjective F (globalValues F) i).hasRightInverse.choose_spec
    ⟨(T.ι i).comp (onCycle F T i ha),(kernel F T i ha).ge⟩

theorem symbolMap_apply (z : Cycles F (globalValues F) i) :
    symbolMap F T i ha (onCycles F (globalValues F) i z) =
      T.ι i (onCycle F T i ha z) :=
  (onCycles F (globalValues F) i).liftOfRightInverse_comp_apply _
    (onCycles_surjective F (globalValues F) i).hasRightInverse.choose_spec
    ⟨(T.ι i).comp (onCycle F T i ha),(kernel F T i ha).ge⟩ z

def diagram : Zagier.Diagram F i where
  K := T.K i
  k := T.k i
  reg := T.reg i
  independent := T.independent i
  ψ := symbolMap F T i ha
  commutes y := by
    obtain ⟨z,rfl⟩ := onCycles_surjective F (globalValues F) i y
    rw [symbolMap_apply,onCycle_formula,onCycles_period]

include ha
theorem earlier (j : ℕ) (hj : j < i) : Nonempty (Zagier.Diagram F j) :=
  ⟨diagram F T j fun l hl => ha l (hl.trans hj.le)⟩

theorem rank :
    finrank ℚ (ℚ ⊗[ℤ] ↥(symbolMap F T i ha).range) =
      if Even (i+2) then InfinitePlace.nrComplexPlaces F
      else InfinitePlace.nrRealPlaces F + InfinitePlace.nrComplexPlaces F :=
  Zagier.image_rank F i (diagram F T i ha) (earlier F T i ha)

theorem localized {η : ℝ} (hη : 0 < η) :
    ∃ w : Place F (i+2) → Cycles F (globalValues F) i,
      (∀ j x, x ∈ (w j).val.support → region F η x.val) ∧
      (∃ b : Basis (Place F (i+2)) ℚ (T.K i), ∀ j, b j = T.ι i (onCycle F T i ha (w j))) ∧
      (basis F i).det (fun j => classicalColumn F i (w j).val) ≠ 0 := by
  obtain ⟨w,hw,⟨b,hb⟩,hd⟩ :=
    Zagier.local_primitive_basis F i (diagram F T i ha) (earlier F T i ha) hη
  exact ⟨w,hw,⟨b,fun j => (hb j).trans (symbolMap_apply F T i ha _)⟩,hd⟩

theorem determinant {η : ℝ} (hη : 0 < η)
    (hb : ∃ a : ℚ, a ≠ 0 ∧ (dedekindZeta F (↑(i+2:ℕ))).re =
      (a:ℝ) * scale F (i+2) * (basis F i).det (fun j => T.reg i (T.k i j))) :
    ClassicalConclusion F (globalValues F) i η ((diagram F T i ha).comparison F i) :=
  Zagier.classical_formula F i (diagram F T i ha) (earlier F T i ha) hη hb

end ZagierComplex
#print axioms ZagierComplex.of_modified
#print axioms ZagierComplex.of_krs
#print axioms ZagierComplex.onCycle_formula
#print axioms ZagierComplex.kernel
#print axioms ZagierComplex.symbolMap_apply
#print axioms ZagierComplex.rank
#print axioms ZagierComplex.localized
#print axioms ZagierComplex.determinant
