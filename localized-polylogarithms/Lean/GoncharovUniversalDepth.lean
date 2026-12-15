import GoncharovArithmeticReduction

/-!
# All weights of the formal specialization quotient under the arithmetic tests

A fixed positive radius is used in every weight. The simultaneous span
is asserted separately for each finite weight range. In weight n, the
kernel test for depth k uses brackets of length k+1, whereas the map on
the k-th graded piece uses brackets of length k.
-/
noncomputable section
open scoped Classical
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 440000
set_option synthInstance.maxSize 820
set_option maxRecDepth 3600

variable (F : Type) [Field F] [NumberField F] (η : ℝ) (hη : 0 < η)
  (he : ∀ i : ℕ, FunctionalEquation F i η) (hb : ∀ i : ℕ, PrimitiveBound F i)
include hη he hb

theorem uniform_span (i : ℕ) :
    Submodule.span ℚ (Set.range ((formal F).symbols i (η:=η))) = ⊤ :=
  (depth_from_arithmetic F i η hη (he i) (hb i)).1

theorem uniform_first (n : ℕ) (hn : 2 ≤ n) :
    (formal F).firstLayer n = (formal F).K n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ((depth_from_arithmetic F m η hη (he m) (hb m)).2 (Fin.last m)).1

theorem uniform_tests (n : ℕ) (hn : 2 ≤ n) (k : ℕ) :
    (formal F).lieConclusion (degree (n-2)) n k (independent F) (anti F) (jacobi F) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  exact (((depth_from_arithmetic F m η hη (he m) (hb m)).2 (Fin.last m)).2.2 k).2.1

theorem uniform_kernel (n : ℕ) (hn : 2 ≤ n) (k : ℕ) :
    (formal F).D n k =
      LinearMap.ker ((formal F).lieCut (degree (n-2)) n k (independent F) (anti F) (jacobi F)) :=
  (uniform_tests F η hη he hb n hn k).1

/-- Evaluation of the length-k Lie class on a representative of D_k/D_{k-1}. -/
theorem uniform_graded (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk : 1 ≤ k) :
    ∃ e : ((formal F).D n k ⧸
        ((formal F).D n (k-1)).comap ((formal F).D n k).subtype) ≃ₗ[ℚ]
          Shuffle.model (degree (n-2)) n k (formal F).K,
      ∀ x : (formal F).D n k,
      ∀ t : Tree (Fin (n-2+1)) (Module.Dual ℚ (Space (W F))),
      ∀ ht : t.size = k, ∀ hm : t.mass (degree (n-2)) = n,
        Shuffle.evaluate (degree (n-2)) n k (formal F).K hk
            (e (Submodule.Quotient.mk x)) ⟨t,ht,hm⟩ =
          (formal F).bracket ((formal F).tests (independent F) (degree (n-2))) t x.val.val := by
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨e,heval⟩ := (uniform_tests F η hη he hb n hn k).2
    refine ⟨e,fun x t ht hm => ?_⟩
    have h := heval x
    rw [Coalgebra.lieCut_evaluation] at h
    exact congrFun h ⟨t,ht,hm⟩

/-- The index of gr is one below the Lie word length. Its representative
has depth at most k, since (k-1)+1=k for every positive k. -/
theorem universal_depth :
    (∀ i : ℕ, Submodule.span ℚ (Set.range ((formal F).symbols i (η:=η))) = ⊤) ∧
    ∀ n : ℕ, 2 ≤ n → ∀ k : ℕ, ∀ hk : 1 ≤ k,
      (formal F).D n k =
        LinearMap.ker ((formal F).lieCut (degree (n-2)) n k (independent F) (anti F) (jacobi F)) ∧
      ∃ e : (formal F).gr n (k-1) ≃ₗ[ℚ] Shuffle.model (degree (n-2)) n k (formal F).K,
        ∀ x : (formal F).D n k,
        ∀ t : Tree (Fin (n-2+1)) (Module.Dual ℚ (Space (W F))),
        ∀ ht : t.size = k, ∀ hm : t.mass (degree (n-2)) = n,
          Shuffle.evaluate (degree (n-2)) n k (formal F).K hk
            (e (Submodule.Quotient.mk (⟨x.val,by rw [Nat.sub_add_cancel hk]; exact x.property⟩ :
              (formal F).D n (k-1+1)))) ⟨t,ht,hm⟩ =
            (formal F).bracket ((formal F).tests (independent F) (degree (n-2))) t x.val.val := by
  refine ⟨uniform_span F η hη he hb,fun n hn k hk =>
    ⟨uniform_kernel F η hη he hb n hn k,?_⟩⟩
  cases k with
  | zero => omega
  | succ k => exact uniform_graded F η hη he hb n hn (k+1) hk

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms uniform_span
#print axioms uniform_first
#print axioms uniform_tests
#print axioms uniform_kernel
#print axioms uniform_graded
#print axioms universal_depth
