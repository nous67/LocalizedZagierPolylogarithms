import Mathlib.Algebra.Module.ZLattice.Covolume
import ZagierCited
import ZagierPublishedTwist

/-!
# From a genuine lattice covolume to the determinant input

BBDR Theorem 2.2 specifies an integral regulator lattice and a
fundamental volume. The volume here is Haar volume on the selected
place coordinates. We allow any discrete full lattice contained in
the regulator image. Neither its embedding into that image nor the
formula for its covolume is proved here.
-/
noncomputable section
open scoped Classical TensorProduct ComplexConjugate
open Module NumberField PeriodCriterion ZagierIntegral
namespace BBDR.Published
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 410000
set_option synthInstance.maxSize 950
set_option maxRecDepth 3900

open NumberField.InfinitePlace

variable (F : Type) [Field F] [NumberField F] (i : ℕ)
    {E : Type} [AddCommGroup E] [Module ℚ E]

/-- The degree count used for the rank in Theorem 2.2. -/
def count : ℕ :=
  if Even (i+2) then nrComplexPlaces F else nrRealPlaces F + nrComplexPlaces F

theorem count_eq : count F i = Fintype.card (Place F (i+2)) :=
  (card_places F (i+2)).symm

/-- The period chart lets us formulate lattice discreteness, spanning
and ordinary Lebesgue covolume on the finite-dimensional real space. -/
def selected (r : E →ₗ[ℚ] target F i) : E →ₗ[ℚ] Reg F i :=
  ((coordinates F i).toLinearMap.restrictScalars ℚ).comp r

theorem lift_basis (r : E →ₗ[ℚ] Reg F i)
    (hE : Module.Finite ℚ E) (hd : finrank ℚ E = count F i)
    (L : Submodule ℤ (Reg F i)) [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : ∀ v : L, v.val ∈ LinearMap.range r) :
    ∃ b : Basis (Place F (i+2)) ℚ E,
      ZLattice.covolume L = |(basis F i).det (fun j => r (b j))| := by
  letI := hE
  let a := IsZLattice.basis L
  have h : ∀ j : Place F (i+2), ∃ y : E, r y = (a j).val := fun j => hL (a j)
  choose y hy using h
  have ha : r ∘ y = (a.ofZLatticeBasis ℝ) := by
    funext j
    rw [Function.comp_apply,hy,Basis.ofZLatticeBasis_apply]
  have hi : LinearIndependent ℚ y := by
    apply LinearIndependent.of_comp r
    rw [ha]
    exact (a.ofZLatticeBasis ℝ).linearIndependent.restrict_scalars' ℚ
  have hd' : Fintype.card (Place F (i+2)) = finrank ℚ E := by rw [hd,count_eq]
  let b := Basis.mk hi (hi.span_eq_top_of_card_eq_finrank' hd').ge
  have hb (j : Place F (i+2)) : r (b j) = (a j).val := by
    change r ((Basis.mk _ _) j) = _
    rw [Basis.coe_mk,hy]
  refine ⟨b,?_⟩
  rw [ZLattice.covolume_eq_det _ a,← Pi.basisFun_det_apply,funext hb]
  rfl

/-- Rank and formula (2.4) for a lattice of integral classes.
The last inclusion only asks that each lattice point be the regulator
of some rational class. All selected coordinates come from the
complex target of formula (2.3). -/
def Borel (r : E →ₗ[ℚ] target F i) : Prop :=
  Module.Finite ℚ E ∧ finrank ℚ E = count F i ∧
  ∃ (L : Submodule ℤ (Reg F i)) (_ : DiscreteTopology L), IsZLattice ℝ L ∧
    (∀ v : L, v.val ∈ LinearMap.range (selected F i r)) ∧
    ∃ q : ℚ, (dedekindZeta F (↑(i+2:ℕ))).re * Real.sqrt |(NumberField.discr F : ℝ)| =
      (q:ℝ) * Real.pi ^ ((i+2) * (finrank ℚ F - count F i)) * ZLattice.covolume L

theorem borelLaw (r : E →ₗ[ℚ] target F i) (hr : Borel F i r) :
    BorelLaw F i (selected F i r) := by
  obtain ⟨hf,hd,L,hl,hs,hL,q,hq⟩ := hr
  letI := hl
  letI := hs
  obtain ⟨b,hb⟩ := lift_basis F i (selected F i r) hf hd L hL
  exact ⟨b,q,by rw [hq,hb,count_eq]⟩

end BBDR.Published
#print axioms BBDR.Published.count_eq
#print axioms BBDR.Published.lift_basis
#print axioms BBDR.Published.borelLaw
