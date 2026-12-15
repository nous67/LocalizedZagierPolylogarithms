import Mathlib

/-!
# The upper bound for iterated cuts by replacement of covectors

The test index J describes bracket trees. Each tree has slots indexed by I.
A slot contraction is evaluation on a vector of the letter space V, with no
finite dimensionality assumption. If every test with a sibling bracket inserted
vanishes, that vector is primitive. A projection fixing the primitives can
therefore be applied in all slots without changing the word in Q.

The abstract interface separates the construction of tree tests, their
separation on Q and the sibling identity from the argument for the upper bound.
-/
noncomputable section
namespace GoncharovCut

structure Retraction (V Q J I : Type*) [AddCommGroup V] [Module ℚ V]
    [AddCommGroup Q] [Module ℚ Q] [DecidableEq I] where
  test : J → (I → Module.Dual ℚ V) → Module.Dual ℚ Q
  bracket : Module.Dual ℚ V → Module.Dual ℚ V → Module.Dual ℚ V
  proj : Module.End ℚ V
  R : Module.End ℚ Q
  fix : ∀ z : V, (∀ a b, bracket a b z = 0) → proj z = z
  separates : ∀ x y : Q, (∀ t f, test t f x = test t f y) → x = y
  natural : ∀ t f x, test t f (R x) = test t (fun i => (f i).comp proj) x
  slot : ∀ (x : Q) t f i, ∃ z : V,
    ∀ g : Module.Dual ℚ V, test t (Function.update f i g) x = g z

variable {V Q J I : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup Q] [Module ℚ Q] [DecidableEq I]

namespace Retraction

variable (D : Retraction V Q J I)

/-- Each insertion attaches a pair of sibling leaves at the indicated slot. -/
def Vanishes (x : Q) : Prop :=
  ∀ t f i a b, D.test t (Function.update f i (D.bracket a b)) x = 0

theorem replace_one (x : Q) (h : D.Vanishes x) (t : J)
    (f : I → Module.Dual ℚ V) (i : I) :
    D.test t (Function.update f i ((f i).comp D.proj)) x = D.test t f x := by
  obtain ⟨z,hz⟩ := D.slot x t f i
  have hfix : D.proj z = z := D.fix z fun a b =>
    (hz (D.bracket a b)).symm.trans (h t f i a b)
  rw [hz,LinearMap.comp_apply,hfix]
  simpa only [Function.update_eq_self] using (hz (f i)).symm

theorem replace_slots (x : Q) (h : D.Vanishes x) (t : J)
    (f : I → Module.Dual ℚ V) (s : Finset I) :
    D.test t (fun i => if i ∈ s then (f i).comp D.proj else f i) x = D.test t f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let g := fun j => if j ∈ s then (f j).comp D.proj else f j
    have he : (fun j => if j ∈ insert i s then (f j).comp D.proj else f j) =
        Function.update g i ((g i).comp D.proj) := by
      funext j
      by_cases hji : j = i
      · subst j
        simp [g,hi]
      · simp [g,hji]
    rw [he]
    exact (D.replace_one x h t g i).trans ih

variable [Fintype I]

theorem fixed (x : Q) (h : D.Vanishes x) : x = D.R x := by
  refine D.separates _ _ fun t f => ?_
  rw [D.natural]
  simpa using (D.replace_slots x h t f Finset.univ).symm

theorem mem (S : Submodule ℚ Q) (hr : LinearMap.range D.R ≤ S)
    (x : Q) (h : D.Vanishes x) : x ∈ S :=
  hr ⟨x, (D.fixed x h).symm⟩

variable {X Y : Type*} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]

theorem hwords_of_vanishes (cut : X →ₗ[ℚ] Q) (next : X →ₗ[ℚ] Y)
    (S : Submodule ℚ Q) (hr : LinearMap.range D.R ≤ S)
    (hs : ∀ y, next y = 0 → D.Vanishes (cut y)) :
    Submodule.map cut (LinearMap.ker next) ≤ S := by
  rintro _ ⟨y,hy,rfl⟩
  exact D.mem S hr _ (hs y hy)

/-- Apply with cut of length j+1, next of length j+2, and S the span of
homogeneous words in primitive letters. The sibling relation is the sole
compatibility required between the two cuts. -/
theorem hwords (cut : X →ₗ[ℚ] Q) (next : X →ₗ[ℚ] Y)
    (S : Submodule ℚ Q) (hr : LinearMap.range D.R ≤ S)
    (hs : ∀ t f i a b, ∃ φ : Module.Dual ℚ Y, ∀ y,
      D.test t (Function.update f i (D.bracket a b)) (cut y) = φ (next y)) :
    Submodule.map cut (LinearMap.ker next) ≤ S := by
  apply D.hwords_of_vanishes cut next S hr
  intro y hy t f i a b
  obtain ⟨φ,hφ⟩ := hs t f i a b
  rw [hφ,hy,map_zero]

end Retraction
end GoncharovCut

#print axioms GoncharovCut.Retraction.fixed
#print axioms GoncharovCut.Retraction.hwords

namespace GoncharovCut
open scoped TensorProduct

variable {V Q J I : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup Q] [Module ℚ Q]

/-- The dual bracket associated to the antisymmetric tensor cobracket. -/
def dualBracket (d : V →ₗ[ℚ] V ⊗[ℚ] V) (a b : Module.Dual ℚ V) : Module.Dual ℚ V :=
  (TensorProduct.dualDistrib ℚ V V (a ⊗ₜ[ℚ] b)).comp d

/-- Products of covectors separate tensors even if the letter space is infinite dimensional. -/
theorem primitive_iff (d : V →ₗ[ℚ] V ⊗[ℚ] V) (z : V) :
    z ∈ LinearMap.ker d ↔ ∀ a b, dualBracket d a b z = 0 := by
  constructor
  · intro hz a b
    rw [dualBracket,LinearMap.comp_apply,LinearMap.mem_ker.mp hz,map_zero]
  · intro h
    rw [LinearMap.mem_ker]
    let e := Module.Free.chooseBasis ℚ V
    apply (e.tensorProduct e).repr.injective
    rw [map_zero]
    apply Finsupp.ext
    rintro ⟨i,j⟩
    have hc (y : V ⊗[ℚ] V) : (e.tensorProduct e).repr y (i,j) =
        TensorProduct.dualDistrib ℚ V V (e.coord i ⊗ₜ[ℚ] e.coord j) y := by
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul u v => simp [Module.Basis.coord_apply,mul_comm]
      | add u v hu hv => rw [map_add,Finsupp.add_apply,hu,hv,map_add]
    exact (hc (d z)).trans (h (e.coord i) (e.coord j))

theorem exists_projection (d : V →ₗ[ℚ] V ⊗[ℚ] V) :
    ∃ π : Module.End ℚ V, LinearMap.range π = LinearMap.ker d ∧
      ∀ z : V, (∀ a b, dualBracket d a b z = 0) → π z = z := by
  obtain ⟨W,hW⟩ := (LinearMap.ker d).exists_isCompl
  refine ⟨Submodule.IsCompl.projection hW,Submodule.IsCompl.projection_range hW,fun z hz => ?_⟩
  exact Submodule.IsCompl.projection_apply_left hW ⟨z,(primitive_iff d z).mpr hz⟩

variable [Fintype I] [DecidableEq I]

/-- A signed sum of elementary tensor evaluations on spanning generators
has a representing vector in each individual slot. The summation index
may depend on the tree and the generator. -/
theorem slot_of_expansion {A E : Type*} (word : A → Q)
    (spans : Submodule.span ℚ (Set.range word) = ⊤)
    (test : J → (I → Module.Dual ℚ V) → Module.Dual ℚ Q)
    (terms : J → A → Finset E) (c : J → A → E → ℚ) (v : J → A → E → I → V)
    (ev : ∀ t f a, test t f (word a) =
      ∑ e ∈ terms t a, c t a e * ∏ j, f j (v t a e j))
    (x : Q) (t : J) (f : I → Module.Dual ℚ V) (i : I) :
    ∃ z : V, ∀ g : Module.Dual ℚ V, test t (Function.update f i g) x = g z := by
  have hx : x ∈ Submodule.span ℚ (Set.range word) := by rw [spans]; exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨a,rfl⟩ := hw
    refine ⟨∑ e ∈ terms t a,
      (c t a e * ∏ j ∈ Finset.univ.erase i, f j (v t a e j)) • v t a e i, ?_⟩
    intro g
    rw [ev,map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_smul,smul_eq_mul,← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
      Function.update_self,mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun j hj =>
      by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  | zero => exact ⟨0,fun g => by rw [map_zero,map_zero]⟩
  | add u w _ _ hu hw =>
    obtain ⟨z,hz⟩ := hu
    obtain ⟨y,hy⟩ := hw
    exact ⟨z+y,fun g => by rw [map_add,hz,hy,map_add]⟩
  | smul r u _ hu =>
    obtain ⟨z,hz⟩ := hu
    exact ⟨r • z,fun g => by rw [map_smul,hz,map_smul]⟩

end GoncharovCut

#print axioms GoncharovCut.primitive_iff
#print axioms GoncharovCut.exists_projection
#print axioms GoncharovCut.slot_of_expansion

namespace GoncharovCut
open scoped TensorProduct
variable {V Q J I X Y : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup Q] [Module ℚ Q] [Fintype I] [DecidableEq I]
    [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]

/-- A version without an assumed word endomorphism or slot representatives.
Projecting every generator into the target subspace suffices. The projection
can be any suitable one, for example a graded projection onto the primitive
letters on a fixed weight slice. -/
theorem hwords_of_generators {A E : Type*}
    (d : V →ₗ[ℚ] V ⊗[ℚ] V) (π : Module.End ℚ V)
    (fix : ∀ z ∈ LinearMap.ker d, π z = z)
    (cut : X →ₗ[ℚ] Q) (next : X →ₗ[ℚ] Y) (S : Submodule ℚ Q)
    (word : A → Q) (spans : Submodule.span ℚ (Set.range word) = ⊤)
    (test : J → (I → Module.Dual ℚ V) → Module.Dual ℚ Q)
    (sep : ∀ x y : Q, (∀ t f, test t f x = test t f y) → x = y)
    (terms : J → A → Finset E) (c : J → A → E → ℚ) (v : J → A → E → I → V)
    (ev : ∀ t f a, test t f (word a) =
      ∑ e ∈ terms t a, c t a e * ∏ j, f j (v t a e j))
    (hp : ∀ a, ∃ y ∈ S, ∀ t f,
      test t f y = test t (fun i => (f i).comp π) (word a))
    (hs : ∀ t f i a b, ∃ φ : Module.Dual ℚ Y, ∀ y,
      test t (Function.update f i (dualBracket d a b)) (cut y) = φ (next y)) :
    Submodule.map cut (LinearMap.ker next) ≤ S := by
  have project (x : Q) : ∃ y ∈ S, ∀ t f, test t f y = test t (fun i => (f i).comp π) x := by
    have hx : x ∈ Submodule.span ℚ (Set.range word) := by rw [spans]; exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨a,rfl⟩ := hw
      exact hp a
    | zero => exact ⟨0,S.zero_mem,fun t f => by rw [map_zero,map_zero]⟩
    | add u w _ _ hu hw =>
      obtain ⟨z,hz,ez⟩ := hu
      obtain ⟨y,hy,ey⟩ := hw
      exact ⟨z+y,S.add_mem hz hy,fun t f => by rw [map_add,ez,ey,map_add]⟩
    | smul r u _ hu =>
      obtain ⟨z,hz,ez⟩ := hu
      exact ⟨r • z,S.smul_mem r hz,fun t f => by rw [map_smul,ez,map_smul]⟩
  choose r hr er using project
  let R : Module.End ℚ Q :=
    { toFun := r
      map_add' := fun x y => sep _ _ fun t f => by rw [er,map_add,map_add,er,er]
      map_smul' := fun a x => sep _ _ fun t f => by
        change test t f (r (a • x)) = test t f (a • r x)
        rw [er,map_smul,map_smul,er] }
  let D : Retraction V Q J I :=
    { test := test
      bracket := dualBracket d
      proj := π
      R := R
      fix := fun z hz => fix z ((primitive_iff d z).mpr hz)
      separates := sep
      natural := fun t f x => er x t f
      slot := slot_of_expansion word spans test terms c v ev }
  apply D.hwords cut next S _ hs
  rintro _ ⟨x,rfl⟩
  exact hr x

end GoncharovCut

#print axioms GoncharovCut.hwords_of_generators

namespace GoncharovCut
open scoped TensorProduct
variable {V Q J I X Y : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup Q] [Module ℚ Q] [Fintype I] [DecidableEq I]
    [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]

/-- For the whole word quotient, the target is the explicit span of words in
primitive letters. Each test on words expands into signed permutations. No
projection, lift of a projection to the quotient, or primitive-word inclusion
is supplied by the caller. -/
theorem hwords_of_permutations {E : Type*}
    (d : V →ₗ[ℚ] V ⊗[ℚ] V) (cut : X →ₗ[ℚ] Q) (next : X →ₗ[ℚ] Y)
    (word : (I → V) → Q) (spans : Submodule.span ℚ (Set.range word) = ⊤)
    (test : J → (I → Module.Dual ℚ V) → Module.Dual ℚ Q)
    (sep : ∀ x y : Q, (∀ t f, test t f x = test t f y) → x = y)
    (terms : J → Finset E) (c : J → E → ℚ) (σ : J → E → Equiv.Perm I)
    (ev : ∀ t f a, test t f (word a) =
      ∑ e ∈ terms t, c t e * ∏ j, f j (a (σ t e j)))
    (hs : ∀ t f i a b, ∃ φ : Module.Dual ℚ Y, ∀ y,
      test t (Function.update f i (dualBracket d a b)) (cut y) = φ (next y)) :
    Submodule.map cut (LinearMap.ker next) ≤
      Submodule.span ℚ {x | ∃ a : I → V, (∀ i, d (a i) = 0) ∧ word a = x} := by
  obtain ⟨π,hr,hπ⟩ := exists_projection d
  refine hwords_of_generators d π (fun z hz => hπ z ((primitive_iff d z).mp hz))
    cut next _ word spans test sep (fun t _ => terms t) (fun t _ => c t)
    (fun t a e i => a (σ t e i)) ev ?_ hs
  intro a
  refine ⟨word (fun i => π (a i)), Submodule.subset_span
    ⟨fun i => π (a i),fun i => ?_,rfl⟩,fun t f => ?_⟩
  · apply LinearMap.mem_ker.mp
    rw [← hr]
    exact ⟨a i,rfl⟩
  · simp only [ev,LinearMap.comp_apply]

end GoncharovCut

#print axioms GoncharovCut.hwords_of_permutations
