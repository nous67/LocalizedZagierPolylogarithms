import SourceGrading
import SourceCut

/-!
# From the KRS generator statements to the full primitive comparison

No ambient surjectivity, separate grading constraint, chosen edge,
retraction, or formula for the cut on repeated vertices is requested.
The degree n part of the arithmetic space is presented by words of
length n+1. The comparison in H¹ is the one on the full kernel.
-/
noncomputable section
open scoped Classical TensorProduct
open NumberField PeriodCriterion BBDR.Published
open GoncharovCut GoncharovCut.Presentation GoncharovCut.Presentation.Spec
namespace NumberFieldAudit
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 950
set_option maxRecDepth 4100

variable (F : Type) [Field F] [NumberField F]

structure Arithmetic where
  C : Type
  [add : AddCommGroup C]
  [mod : Module ℚ C]
  c : List F → C
  δ : C →ₗ[ℚ] C ⊗[ℚ] C
  s : ℚ
  hs : s ≠ 0
  span : Submodule.span ℚ {x : C | ∃ L : List F, 2 ≤ L.length ∧ L.Nodup ∧ c L = x} = ⊤
  onDistinct : ∀ L, 2 ≤ L.length → L.Nodup → δ (c L) = SourceCut.normalized s c L
  r : C →ₗ[ℚ] Full.V (W F)
  onWords : ∀ L, 2 ≤ L.length → r (c L) = Full.fullCor (W F) L
  injective : Function.Injective r

attribute [instance] Arithmetic.add Arithmetic.mod

namespace Arithmetic
variable (B : Arithmetic F)

def realization : B.C ≃ₗ[ℚ] Full.V (W F) :=
  LinearEquiv.ofBijective B.r (bijective F B.c B.r B.onWords B.injective)

def H1 (n : ℕ) : Submodule ℚ B.C :=
  weight F B.c n ⊓ LinearMap.ker B.δ

theorem grade (n : ℕ) (hn : 2 ≤ n) :
    pulledWeight F (realization F B) n = weight F B.c n :=
  pulledWeight_eq F _ _ _ (map_weight F B.c B.r B.onWords n hn)

theorem transported (x : B.C) :
    fullCut F (realization F B x).1 = B.s⁻¹ •
      TensorProduct.congr (realization F B) (realization F B) (B.δ x) :=
  SourceCut.transport_distinct F B.s B.hs B.c (realization F B) B.δ
    B.onWords B.span B.onDistinct x

theorem primitive_iff (n : ℕ) (hn : 2 ≤ n) (x : B.C) :
    x ∈ H1 F B n ↔ (B.r x).1 ∈ (formal F).weights n ∧
      (B.r x).2 = 0 ∧ fullCut F (B.r x).1 = 0 := by
  have hz : fullCut F (B.r x).1 = 0 ↔ B.δ x = 0 := by
    change fullCut F (realization F B x).1 = 0 ↔ _
    rw [transported,smul_eq_zero]
    simp only [inv_eq_zero,B.hs,false_or,LinearEquiv.map_eq_zero_iff]
  rw [H1,← grade F B n hn,Submodule.mem_inf,LinearMap.mem_ker,pulledWeight_iff,hz]
  exact and_assoc

variable (E : ℕ → Type) [∀ n, AddCommGroup (E n)] [∀ n, Module ℚ (E n)]

/-- The source identifies the degree n first cohomology with the
rational group in degree 2n−1. No basis is part of this statement. -/
def Identification : Prop :=
  ∀ n, 2 ≤ n → Nonempty (E n ≃ₗ[ℚ] ↥(H1 F B n))

def inclusion (h : Identification F B E) (n : ℕ) : E n →ₗ[ℚ] B.C :=
  if hn : 2 ≤ n then
    (H1 F B n).subtype.comp (Classical.choice (h n hn)).toLinearMap
  else 0

theorem inclusion_exact (n : ℕ) (hn : 2 ≤ n) (h : Identification F B E) :
    Cofree.EdgeExact B.δ (pulledWeight F (realization F B) n) (inclusion F B E h n) := by
  rw [grade F B n hn,inclusion,dif_pos hn]
  let e := Classical.choice (h n hn)
  refine ⟨Subtype.val_injective.comp e.injective,?_⟩
  change LinearMap.range ((H1 F B n).subtype.comp e.toLinearMap) = H1 F B n
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact (e y).property
  · intro hx
    obtain ⟨y,hy⟩ := e.surjective ⟨x,hx⟩
    exact ⟨y,congrArg Subtype.val hy⟩

def model (h : Identification F B E) : EdgeRealization F E where
  C := B.C
  δ := B.δ
  ρ := realization F B
  multiplier := B.s⁻¹
  nonzero := inv_ne_zero B.hs
  cut := transported F B
  edge := inclusion F B E h
  exactEdge n hn := inclusion_exact F B E n hn h

end Arithmetic
end NumberFieldAudit
#print axioms NumberFieldAudit.Arithmetic.realization
#print axioms NumberFieldAudit.Arithmetic.grade
#print axioms NumberFieldAudit.Arithmetic.transported
#print axioms NumberFieldAudit.Arithmetic.primitive_iff
#print axioms NumberFieldAudit.Arithmetic.inclusion_exact
#print axioms NumberFieldAudit.Arithmetic.model
