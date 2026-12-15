import ZagierPublishedIntegral

/-!
# A single cycle map for all neighbourhoods

The inputs are the regulator lattice and formula of BBDR Theorem 2.2
and the finite generation and commutative diagram of Theorem 4.7.
Both use the same Beilinson regulator. The index i denotes weight i+2.
For the intended interpretation K n is the integral group K_{2n−1}(F).

Uniqueness uses only the regulator lattice and commutativity. Thus a
particular comparison map supplied externally has the same conclusion
as the one obtained by choosing witnesses to Theorem 4.7.
-/
noncomputable section
open scoped Classical TensorProduct
open Module NumberField
namespace BBDR.Published

variable (F : Type) [Field F] [NumberField F]
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 430000
set_option synthInstance.maxSize 950
set_option maxRecDepth 4300

/-- Any two homomorphisms satisfying the diagram agree, without any
assumption on their images or any choice of a localization radius. -/
theorem diagram_unique (i : ℕ) {A : Type} [AddCommGroup A] (ρ : A →+ target F i)
    (hb : IntegralBorel F i ρ)
    {f g : NativeQuot F standard i →+ (ℚ ⊗[ℤ] A)}
    (hf : Diagram F standard i (rationalRegulator F i ρ) f)
    (hg : Diagram F standard i (rationalRegulator F i ρ) g) :
    f = g := by
  have hi := borel_injective F i _ (borelLaw F i _ (integral_borel F i ρ hb))
  apply AddMonoidHom.ext
  intro x
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (nativePeriod F standard i).ker x
  apply hi
  apply congrArg (coordinates F i)
  exact Subtype.ext ((hf z).trans (hg z).symm)

variable (K : ℕ → Type) [∀ n, AddCommGroup (K n)]
    (ρ : ∀ i, K (i+2) →+ target F i)

/-- One comparison map in each weight works simultaneously at every
positive radius. The full rank is an output, including in rank zero. -/
theorem source_zagier
    (hb : ∀ i, IntegralBorel F i (ρ i))
    (hc : ∀ i, ComparisonExists F standard i (rationalRegulator F i (ρ i))) :
    ∀ i, ∃! g : NativeQuot F standard i →+ (ℚ ⊗[ℤ] K (i+2)),
      Diagram F standard i (rationalRegulator F i (ρ i)) g ∧
      g.range.FG ∧ Function.Injective g ∧
      finrank ℚ (ℚ ⊗[ℤ] ↥g.range) = count F i ∧
      ∀ η : ℝ, 0 < η → Result F standard i g η := by
  choose g hfg hd using hc
  have hr := integral_zagier_all_weights F standard K ρ g hb hd
  intro i
  refine ⟨g i,⟨hd i,hfg i,diagram_injective F standard i _ _ (hd i),?_,hr i⟩,?_⟩
  · exact (hr i 1 one_pos).1.trans (integral_borel F i _ (hb i)).2.1
  · intro f hf
    exact diagram_unique F i (ρ i) (hb i) hf.1 (hd i)

end BBDR.Published
#print axioms BBDR.Published.diagram_unique
#print axioms BBDR.Published.source_zagier
