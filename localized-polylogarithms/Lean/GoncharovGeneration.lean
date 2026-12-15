import GoncharovArithmetic
import GoncharovSpan

/-!
# A conditional simultaneous generation criterion

The column target may contain every weight from 2 through N. The same
scalar coefficients then work for every projection. Only the first N+1
powers per direction need a common law. Different directions can use
different laws. The set D may be any set of signed coefficient triples.
-/

noncomputable section
open NumberField WeightFive.FourierCount MeasureTheory
open GlobalSieve PeriodCriterion DirectSymbol DirectLabels.Groups
open GoncharovSample GoncharovFamily GoncharovArithmetic
open ZagierComparison (G Labels)
open scoped Classical TensorProduct
namespace Goncharov
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 4600
variable (F : Type) [Field F] [NumberField F] (i : ℕ) {η : ℝ} (hη : 0 < η)
    {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]
    (ℓ : Additive Fˣ →+ E)
    (H : Rows (i+2) (PeriodCriterion.Index F i) (E × E) V)
    (D : Set (MainData.Coeff F))

def column (x : F) : V :=
  ∑ j, tests F i id x j • eval H j (logValue ℓ (1-x), logValue ℓ x)

def CommonLaws : Prop :=
  ∀ d ∈ D, ∃ P : Family (Axis F) (Labels i),
    (∀ j, ∀ y ∈ P.Z j, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0) ∧
    (∀ j, P.Z j ⊆ (P.μ j).support) ∧
    ∀ k : Fin (i+2+1), Positive P (powers i d k) (G i) (obs F i hη (powers i d k))

def Determines : Prop :=
  ∀ (W : Submodule ℝ V) j r,
    (∀ d ∈ D, H j r (fun _ => d.offsets ℓ) ∈ W) → ∀ x, H j r (fun _ => x) ∈ W

def Generates : Prop :=
  Submodule.span ℝ {v | ∃ j r x, H j r (fun _ => x) = v} = ⊤

theorem real_span
    (hl : CommonLaws F i hη D) (hd : Determines F i ℓ H D) (hg : Generates F i H) :
    Submodule.span ℝ (Set.range fun x : {x : F // region F η x} =>
      column F i ℓ H x.val) = ⊤ := by
  let W : Submodule ℝ V := Submodule.span ℝ (Set.range fun x : {x : F // region F η x} =>
    column F i ℓ H x.val)
  have hcol (x : F) (hx : region F η x) : column F i ℓ H x ∈ W :=
    Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩
  refine GoncharovSample.span W H ((fun d => MainData.Coeff.offsets d ℓ) '' D) ?_ ?_ hg
  · rintro _ ⟨d,hD,rfl⟩
    obtain ⟨P,hP,hs,hp⟩ := hl d hD
    exact grid F i hη P d ℓ W H hcol hP hs hp
  · intro j r hr
    exact hd W j r fun d hD => hr _ ⟨d,hD,rfl⟩

end Goncharov

#print axioms Goncharov.real_span
