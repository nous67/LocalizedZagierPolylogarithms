import GoncharovExtension
import SupportFreeZero

/-!
# Independence on all contracted, scaled logarithmic slices

The shifted interpolation identity gives a polynomial fiber for each
allowed active support. The equal-totals translations preserve the
scaled equation and its actual coefficient-dependent observable.
-/
noncomputable section
open NumberField DirectBox Finset Metric PeriodCriterion
open ZagierComparison (G Labels length)
open SlicePeriods (Axis flatten flatten_norm)
open FiniteANOVA (fixedSet free_not_fixed)
open SupportFree (X extend extend_at extend_fixed extend_sum extend_read read read_extend flatRead)
open SupportInduction SupportElimination SlicePools
open DirectLabels.Groups (fullEquation coeffRatio ratio place_prod_logs)
open scoped Classical
namespace GoncharovFiber
set_option maxHeartbeats 5100000
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 540
set_option maxRecDepth 4200

variable (F : Type) [Field F] [NumberField F] (i : ℕ)
    (R : ℝ) (hr : 0 < R) (d : MainData.Coeff F) (hd : d.TotallyPositive)
    (hroom : GoncharovBox.Room F (G i) R hr d)
    {k : ℕ} (e : Fin k ↪ Labels i) {η : ℝ}

section Slice
variable (u : Labels i → Coord F) (hη : 0 < η)

def w (x : X F k) :=
  GoncharovFamily.obs F i hη d (expAll F (scaled F R hr (extend F i e u x)))

def ok (x : X F k) :=
  (G i).fullEquation d (expAll F (scaled F R hr (extend F i e u x))) = 0

include hd hroom in
theorem fiber (hu : ∀ l ∈ fixedSet e, u l ∈ cube F)
    (T : Finset (Fin k)) (ht : (fixedSet e).card + T.card ≤ i+2)
    (x : X F k) (hx : ‖x‖ ≤ 1) (f : Index F i → X F k → ℝ)
    (hp : ∀ j, ∃ P : MvPolynomial (Fin k × Axis F) ℝ,
      ∀ y : X F k, (∀ a ∈ T, y a = x a) → f j y = MvPolynomial.eval (Function.uncurry y) P)
    (h : ∀ y : X F k, ‖y‖ ≤ max ‖x‖ (1/2) → ok F i R hr d e u y →
      ∑ j, w F i R hr d e u hη y j * f j y = 0) : ∀ j, f j x = 0 := by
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
      (hq : (G i).fullEquation d (expAll F (scaled F R hr y)) = 0) :
      (∑ j, archTest hη F i j ((G i).coeffRatio d (expAll F (scaled F R hr y))) *
        MvPolynomial.eval (flatRead F i e y) (P j)) = 0 := by
    have hf : extend F i e u (read F i e y) = y :=
      extend_read F i e u y fun l hl =>
        (hy l (mem_union_left _ hl)).trans (extend_fixed F i e u x l hl)
    have he (a : Fin k) (ha : a ∈ T) : read F i e y a = x a := by
      rw [SupportFree.read,hy _ (hmem _ ha),show z = extend F i e u x from rfl,extend_at,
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
        rw [SupportFree.read,flatten_norm]
        exact le_max_of_le_right (hb _ hna).le
    have hh := h (read F i e y) hn (by rwa [ok,hf])
    simp only [w,hf,fun j => heval j _ he] at hh
    exact hh
  intro j
  rw [heval j x (fun _ _ => rfl)]
  have hj := polynomial_extension F (G i) R hr d hd i hη
    (flatRead F i e) P hroom V hv z hz hid z (fun _ _ => rfl) j
  change MvPolynomial.eval (Function.uncurry (read F i e (extend F i e u x))) (P j) = 0 at hj
  rwa [read_extend] at hj

theorem stable : SupportElimination.Stable (G i) e (w F i R hr d e u hη) (ok F i R hr d e u) := by
  intro x hx y he
  have hs (a : Labels i) :
      ∑ l ∈ block (G i) a, scaled F R hr (extend F i e u y) l =
      ∑ l ∈ block (G i) a, scaled F R hr (extend F i e u x) l := by
    simp only [scaled,← map_sum,extend_sum F i e u x y (block (G i) a) (he a)]
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (G i).a.card by rw [(G i).ca]; unfold length; omega)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (G i).b.card by rw [(G i).cb]; unfold length; omega)
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (G i).c.card by rw [(G i).cc]; unfold length; omega)
  have h₁ := hs a
  have h₂ := hs b
  have h₃ := hs c
  rw [block_a _ ha] at h₁
  rw [block_b _ hb] at h₂
  rw [block_c _ hc] at h₃
  constructor
  · unfold ok fullEquation expAll at hx ⊢
    rw [← DirectBox.exp_sum,← DirectBox.exp_sum,← DirectBox.exp_sum,h₁,h₂,h₃]
    rw [← DirectBox.exp_sum,← DirectBox.exp_sum,← DirectBox.exp_sum] at hx
    exact hx
  · funext j
    unfold w GoncharovFamily.obs
    apply congrArg (PeriodCriterion.archTest hη F i j)
    funext v
    simp only [coeffRatio,ratio,place_prod_logs,h₁,h₃]

end Slice

variable (hη : 0 < η)
include hd hroom in
theorem zero (he : (fixedSet e).card ≤ i+2)
    (u : Labels i → Coord F) (hu : ∀ l ∈ fixedSet e, u l ∈ cube F)
    (r : ℝ) (hrad : 1/2 < r) (hr' : r < 1)
    (g : Index F i → X F k → ℝ) (rep : Rep r (i+2-(fixedSet e).card) g)
    (h : ∀ x ∈ ball 0 r, ok F i R hr d e u x → ∑ j, w F i R hr d e u hη x j * g j x = 0) :
    ∀ x ∈ ball 0 r, ∀ j, g j x = 0 := by
  let n := i+2-(fixedSet e).card
  have hf (T : Finset (Fin k)) (ht : T.card ≤ n) :
      PolynomialFiber T (w F i R hr d e u hη) (ok F i R hr d e u) :=
    fiber F i R hr d hd hroom e u hη hu T (by unfold n at ht; omega)
  have hb := SupportElimination.base _ _ hrad hr'.le (hf ∅ (by simp))
  have hs := SupportElimination.step _ _ (stable F i R hr d e u hη) hrad hr'.le n
    (fun T ht => SlicePools.frozen (G i) e T he ht) hf
  exact SupportInduction.zero _ _ r n (by linarith) hb hs g rep h

end GoncharovFiber
#print axioms GoncharovFiber.fiber
#print axioms GoncharovFiber.stable
#print axioms GoncharovFiber.zero
