import NumberFieldStatements
import ZagierPublishedLattice
import ZagierPublishedQuot

/-!
# Zagier's condition in the conventions of BBDR, Sections 2 and 4

The hypotheses concern the same ambient rational space and the same
complex regulator on all embeddings. Theorem 2.2 supplies the ambient
rank and covolume. Theorem 4.7 supplies the diagram on the integral
cycle quotient. Neither a rank statement for the image of the diagram
nor a spanning assertion for special values is a hypothesis.

The generic space K n stands for the rational K-group in degree 2n−1.
The two arithmetic results and that interpretation remain external.
-/
noncomputable section
open scoped Classical TensorProduct ComplexConjugate
open Module NumberField PeriodCriterion ZagierIntegral
namespace BBDR.Published
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 410000
set_option synthInstance.maxSize 950
set_option maxRecDepth 3900


open ZagierReference
variable (F : Type) [Field F] (P : Family) (i : ℕ)
    {E : Type} [AddCommGroup E] [Module ℚ E]
    (r : E →ₗ[ℚ] target F i) (g : NativeQuot F P i →+ E)

/-- The commutative diagram in Conjecture 4.5(2), supplied by Theorem 4.7. -/
def Diagram : Prop :=
  ∀ z : NativeCycle F P i,
    (r (g (nativeMk F P i z))).val = (i+1).factorial • vector F i (P i) z.val

def transport : Quot F i →+ E := g.comp (quotientEquiv F P i).toAddMonoidHom

omit [Module ℚ E] in
theorem transport_range : (transport F P i g).range = g.range := by
  apply SetLike.ext
  intro y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨quotientEquiv F P i x,rfl⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨w,rfl⟩ := (quotientEquiv F P i).surjective x
    exact ⟨w,rfl⟩

theorem compare_value (y : E) (z : FormalZ F) :
    (r y).val = (i+1).factorial • vector F i (P i) z ↔
      selected F i r y = ((i+1).factorial : ℝ) • sumPeriods F (globalValues F) i z := by
  rw [vector_chart,Nat.cast_smul_eq_nsmul]
  change (r y).val = ((i+1).factorial •
      (coordinates F i).symm (sumPeriods F (globalValues F) i z)).val ↔
    coordinates F i (r y) = _
  rw [← Subtype.ext_iff,← (coordinates F i).injective.eq_iff (a := r y),
    map_nsmul,LinearEquiv.apply_symm_apply]

theorem diagram_iff : Diagram F P i r g ↔
    RegulatorFormula F i (selected F i r) (transport F P i g) := by
  constructor
  · intro h z
    exact (compare_value F P i r _ z.val).mp (h (cycleEquiv F P i z))
  · intro h z
    obtain ⟨w,rfl⟩ := (cycleEquiv F P i).surjective z
    exact (compare_value F P i r _ w.val).mpr (h w)

theorem diagram_injective (h : Diagram F P i r g) : Function.Injective g := by
  have hi : Function.Injective (transport F P i g) := by
    intro x y he
    obtain ⟨z,rfl⟩ := mk_surjective F i x
    obtain ⟨w,rfl⟩ := mk_surjective F i y
    have hc := congrArg (selected F i r) he
    have hf := (diagram_iff F P i r g).mp h
    rw [hf,hf] at hc
    apply period_injective F i
    rw [period_mk,period_mk]
    exact smul_right_injective (Reg F i) (by exact_mod_cast (Nat.factorial_pos (i+1)).ne' :
      ((i+1).factorial : ℝ) ≠ 0) hc
  intro x y
  obtain ⟨u,rfl⟩ := (quotientEquiv F P i).surjective x
  obtain ⟨v,rfl⟩ := (quotientEquiv F P i).surjective y
  exact fun h' => congrArg _ (hi h')

/-- The complex entries in the determinant are read on the real or
imaginary axis at one representative of each contributing place. -/
def column (z : FormalZ F) : Reg F i :=
  fun a => component (i+2) (vector F i (P i) z a.val.embedding)

theorem column_eq (z : FormalZ F) :
    column F P i z = sumPeriods F (globalValues F) i z := by
  funext a
  rw [column,vector_chart,← coordinates_apply,LinearEquiv.apply_symm_apply]

variable [NumberField F]

def Result (η : ℝ) : Prop :=
  finrank ℚ (ℚ ⊗[ℤ] ↥g.range) = finrank ℚ E ∧
  ∃ w : Place F (i+2) → NativeCycle F P i,
    (∀ j x, x ∈ (w j).val.support → region F η x.val) ∧
    (∃ b : Basis (Place F (i+2)) ℚ E, ∀ j, b j = g (nativeMk F P i (w j))) ∧
    (basis F i).det (fun j => column F P i (w j).val) ≠ 0 ∧
    ∃ q : ℚ, q ≠ 0 ∧ dedekindZeta F (↑(i+2:ℕ)) =
      (((q:ℝ) * scale F (i+2) * (basis F i).det
        (fun j => column F P i (w j).val) : ℝ) : ℂ)

theorem result_of_rank (hb : Borel F i r) (η : ℝ)
    (h : LocalizedRank F i (transport F P i g) η) : Result F P i g η := by
  obtain ⟨hr,w,hs,⟨b,hb'⟩,hd,hq⟩ := h
  refine ⟨by rw [← transport_range,hr,hb.2.1,count_eq],
    fun j => cycleEquiv F P i (w j),hs,⟨b,hb'⟩,?_⟩
  have he : (fun j => column F P i (cycleEquiv F P i (w j)).val) =
      fun j => classicalColumn F i (w j).val := by
    funext j
    rw [column_eq]
    exact classical_eq F _ i (global_agrees F i η) _ (hs j)
  rw [he]
  exact ⟨hd,hq⟩

variable (K : ℕ → Type) [∀ n, AddCommGroup (K n)] [∀ n, Module ℚ (K n)]
    (ρ : ∀ j, K (j+2) →ₗ[ℚ] target F j) (ψ : ∀ j, NativeQuot F P j →+ K (j+2))

theorem zagier_all_weights
    (hb : ∀ j, Borel F j (ρ j)) (hg : ∀ j, Diagram F P j (ρ j) (ψ j)) :
    ∀ i : ℕ, ∀ η : ℝ, 0 < η → Result F P i (ψ i) η := by
  intro j η hη
  apply result_of_rank F P j (ρ j) (ψ j) (hb j) η
  exact BBDR.zagier_all_weights F K (fun k => selected F k (ρ k))
    (fun k => transport F P k (ψ k)) (fun k => borelLaw F k (ρ k) (hb k))
    (fun k => (diagram_iff F P k (ρ k) (ψ k)).mp (hg k)) j η hη

/-- The entire assertion of Conjecture 4.5 in the same coordinates as
Theorem 4.7. The additional rank equality is an output. -/
def Conjecture : Prop :=
  ∃ f : NativeQuot F P i →+ E, Function.Injective f ∧ f.range.FG ∧
    finrank ℚ (ℚ ⊗[ℤ] ↥f.range) = finrank ℚ E ∧ Diagram F P i r f

/-- The arithmetic comparison of Theorem 4.7 with injectivity omitted,
as it already follows from the diagram. -/
def ComparisonExists : Prop :=
  ∃ f : NativeQuot F P i →+ E, f.range.FG ∧ Diagram F P i r f

theorem conjecture_all_weights (hb : ∀ j, Borel F j (ρ j))
    (hg : ∀ j, ComparisonExists F P j (ρ j)) :
    ∀ j, Conjecture F P j (ρ j) := by
  choose f hf hd using hg
  intro j
  exact ⟨f j,diagram_injective F P j (ρ j) (f j) (hd j),hf j,
    (zagier_all_weights F P K ρ f hb hd j 1 one_pos).1,hd j⟩

end BBDR.Published
#print axioms BBDR.Published.transport_range
#print axioms BBDR.Published.compare_value
#print axioms BBDR.Published.diagram_iff
#print axioms BBDR.Published.diagram_injective
#print axioms BBDR.Published.column_eq
#print axioms BBDR.Published.result_of_rank
#print axioms BBDR.Published.zagier_all_weights
#print axioms BBDR.Published.conjecture_all_weights
