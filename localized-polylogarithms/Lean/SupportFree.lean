import SupportInterpolationExtension
import ZagierComparison

/-!
# Polynomial extension on free variables of the actual arithmetic slice

Free variables have scalar axes, frozen variables use their original
log vectors. Holding another small support fixed leaves an affine slice.
The polynomial extension theorem applies to this slice, even when the
polynomial representing each row depends on the fixed values.
-/
noncomputable section
open NumberField DirectBox Finset ZagierComparison PeriodCriterion
open SlicePeriods (Axis flatten flatten_norm)
open FiniteANOVA (fixedSet free_not_fixed)
open scoped Classical
namespace SupportFree
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 420
set_option maxRecDepth 4200

abbrev X (F : Type) [Field F] (k : ℕ) := Fin k → Axis F → ℝ

variable (F : Type) [Field F] [NumberField F] (i : ℕ) {k : ℕ}
    (e : Fin k ↪ Labels i) (u : Labels i → Coord F) {η : ℝ} (hη : 0 < η)

def extend (x : X F k) (j : Labels i) : Coord F :=
  if h : ∃ l, e l = j then (flatten F).symm (x h.choose) else u j

theorem extend_fixed (x : X F k) (j : Labels i) (hj : j ∈ fixedSet e) :
    extend F i e u x j = u j := by
  apply dif_neg
  rintro ⟨l,rfl⟩
  exact free_not_fixed e l hj

@[simp] theorem extend_at (x : X F k) (l : Fin k) :
    extend F i e u x (e l) = (flatten F).symm (x l) := by
  have h : ∃ j, e j = e l := ⟨l,rfl⟩
  rw [extend,dif_pos h,e.injective h.choose_spec]

theorem extend_unique (x : X F k) (z : Labels i → Coord F)
    (hfixed : ∀ l ∈ fixedSet e, z l = u l) (hat : ∀ l, z (e l) = (flatten F).symm (x l)) :
    extend F i e u x = z := by
  funext j
  rcases SliceTranslate.split_index e j with hj|⟨l,rfl⟩
  · exact (extend_fixed F i e u x j hj).trans (hfixed j hj).symm
  · exact (extend_at F i e u x l).trans (hat l).symm

def read (z : Labels i → Coord F) : X F k := fun l => flatten F (z (e l))

@[simp] theorem read_extend (x : X F k) : read F i e (extend F i e u x) = x := by
  funext l
  rw [read,extend_at,ContinuousLinearEquiv.apply_symm_apply]

theorem extend_read (z : Labels i → Coord F) (hfixed : ∀ l ∈ fixedSet e, z l = u l) :
    extend F i e u (read F i e z) = z :=
  extend_unique F i e u _ _ hfixed fun _ => ((flatten F).symm_apply_apply _).symm

def flatRead : (Labels i → Coord F) →ₗ[ℝ] (Fin k × Axis F → ℝ) where
  toFun z := Function.uncurry (read F i e z)
  map_add' z y := by ext ⟨l,a⟩; simp [Function.uncurry,read]
  map_smul' c z := by ext ⟨l,a⟩; simp [Function.uncurry,read]

def w (x : X F k) (j : Index F i) :=
  archTest hη F i j ((G i).ratio F (expAll F (extend F i e u x)))

def ok (x : X F k) :=
  (G i).fullEquation (Midpoint.coeff F) (expAll F (extend F i e u x)) = 0

theorem fiber (hu : ∀ l ∈ fixedSet e, u l ∈ cube F)
    (T : Finset (Fin k)) (ht : (fixedSet e).card + T.card ≤ i+2)
    (x : X F k) (hx : ‖x‖ ≤ 1) (f : Index F i → X F k → ℝ)
    (hp : ∀ j, ∃ P : MvPolynomial (Fin k × Axis F) ℝ,
      ∀ y : X F k, (∀ a ∈ T, y a = x a) → f j y = MvPolynomial.eval (Function.uncurry y) P)
    (h : ∀ y : X F k, ‖y‖ ≤ max ‖x‖ (1/2) → ok F i e u y →
      ∑ j, w F i e u hη y j * f j y = 0) : ∀ j, f j x = 0 := by
  choose P heval using hp
  let V := fixedSet e ∪ T.map e
  let z := extend F i e u x
  have hv : V.card ≤ i+2 := (card_union_le _ _).trans (by rwa [card_map])
  have hmem : ∀ a ∈ T, e a ∈ V :=
    fun a ha => mem_union_right _ (mem_map.mpr ⟨a,ha,rfl⟩)
  have hz (l : Labels i) (hl : l ∈ V) : ‖z l‖ ≤ 1 := by
    rcases mem_union.mp hl with hf|ht
    · rw [show z = extend F i e u x from rfl,extend_fixed F i e u x l hf]
      exact mem_closedBall_zero_iff.mp (hu l hf)
    · obtain ⟨a,_,rfl⟩ := mem_map.mp ht
      rw [← flatten_norm F,show z = extend F i e u x from rfl,extend_at,ContinuousLinearEquiv.apply_symm_apply]
      exact (norm_le_pi_norm x a).trans hx
  have hid (y : Labels i → Coord F) (hy : ∀ l ∈ V, y l = z l)
      (hb : ∀ l ∉ V, ‖y l‖ < 1/2)
      (hq : (G i).fullEquation (Midpoint.coeff F) (expAll F y) = 0) :
      (∑ j, archTest hη F i j ((G i).ratio F (expAll F y)) *
        MvPolynomial.eval (flatRead F i e y) (P j)) = 0 := by
    have hf : extend F i e u (read F i e y) = y :=
      extend_read F i e u y fun l hl =>
        (hy l (mem_union_left _ hl)).trans (extend_fixed F i e u x l hl)
    have he (a : Fin k) (ha : a ∈ T) : read F i e y a = x a := by
      rw [read,hy _ (hmem _ ha),show z = extend F i e u x from rfl,extend_at,
        ContinuousLinearEquiv.apply_symm_apply]
    have hn : ‖read F i e y‖ ≤ max ‖x‖ (1/2) := by
      refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).mpr ?_
      intro a
      by_cases ha : a ∈ T
      · rw [he a ha]
        exact le_max_of_le_left (norm_le_pi_norm x _)
      · have hna : e a ∉ V := by
          intro h'
          rcases mem_union.mp h' with h'|h'
          · exact free_not_fixed e a h'
          obtain ⟨l,hl,he'⟩ := mem_map.mp h'
          exact ha (e.injective he' ▸ hl)
        rw [read,flatten_norm]
        exact le_max_of_le_right (hb _ hna).le
    have hh := h (read F i e y) hn (by rwa [ok,hf])
    simp only [w,hf,fun j => heval j _ he] at hh
    exact hh
  intro j
  rw [heval j x (fun _ _ => rfl)]
  have hj := SlicePeriods.polynomial_extension F (G i) V hv z hz i hη
    (flatRead F i e) P hid z (fun _ _ => rfl) j
  change MvPolynomial.eval (Function.uncurry (read F i e (extend F i e u x))) (P j) = 0 at hj
  rwa [read_extend] at hj

end SupportFree
#print axioms SupportFree.extend_unique
#print axioms SupportFree.read_extend
#print axioms SupportFree.fiber
