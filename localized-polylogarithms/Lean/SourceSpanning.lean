import SourceBridge
import SourceRatios

/-!
# The distinct-edge qualification in KRS I, Proposition 7.5

The computation uses only the support of the decomposition in Theorem
C.a(4). Each surviving tree has n different unordered edges, all with
nonzero denominator. A comparison with the reverse of the very same
edge would be impossible. No information about the tree signs is needed.
-/
noncomputable section
open scoped Classical
namespace SourceSpanning

variable {F C : Type} [Field F] [Infinite F] [AddCommGroup C] [Module ℚ C]
    (c : List F → C)

def terms {n : ℕ} (x y : Fin (n+1) → F) : Set C :=
  {v | ∃ i j : Fin n → Fin (n+1),
     (∀ a, y (i a) ≠ y (j a)) ∧
     (∀ a b, ((i a = i b ∧ j a = j b) ∨ (i a = j b ∧ j a = i b)) → a = b) ∧
     c (0 :: List.ofFn (fun a => (x (i a) - x (j a)) / (y (i a) - y (j a)))) = v}

def generated : Prop :=
  Submodule.span ℚ {v : C | ∃ n : ℕ, 1 ≤ n ∧ ∃ y : Fin (n+1) → F,
    (∃ i j, y i ≠ y j) ∧ c (List.ofFn y) = v} = ⊤

def decomposition : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ y : Fin (n+1) → F, (∃ i j, y i ≠ y j) →
    ∀ x : Fin (n+1) → F, Function.Injective x →
      c (List.ofFn x) - c (List.ofFn y) ∈ Submodule.span ℚ (terms c x y)

theorem distinct_span
    (hg : generated c) (hd : decomposition c) :
    Submodule.span ℚ {v : C | ∃ L : List F, 2 ≤ L.length ∧ L.Nodup ∧ c L = v} = ⊤ := by
  let S := Submodule.span ℚ {v : C | ∃ L : List F, 2 ≤ L.length ∧ L.Nodup ∧ c L = v}
  apply top_unique
  unfold generated at hg
  rw [← hg]
  apply Submodule.span_le.mpr
  rintro _ ⟨n, hn, y, hy, rfl⟩
  obtain ⟨x, hx, hsep⟩ := SourceRatios.generic y
  have hxx : c (List.ofFn x) ∈ S := Submodule.subset_span
    ⟨_,by rw [List.length_ofFn]; omega,List.nodup_ofFn.mpr hx,rfl⟩
  have hsub : Submodule.span ℚ (terms c x y) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,j,hij,he,rfl⟩
    apply Submodule.subset_span
    refine ⟨_,by rw [List.length_cons,List.length_ofFn]; omega,?_,rfl⟩
    rw [List.nodup_cons,List.mem_ofFn,List.nodup_ofFn]
    constructor
    · rintro ⟨a,ha⟩
      exact div_ne_zero (sub_ne_zero.mpr (hx.ne (ne_of_apply_ne y (hij a))))
        (sub_ne_zero.mpr (hij a)) ha
    · intro a b hab
      exact he a b (hsep (i a) (j a) (i b) (j b) (hij a) (hij b) hab)
  have h := S.sub_mem hxx (hsub (hd n hn y hy x hx))
  rwa [sub_sub_cancel] at h

end SourceSpanning
#print axioms SourceSpanning.distinct_span

open scoped Classical TensorProduct
open NumberField PeriodCriterion BBDR.Published
open GoncharovCut GoncharovCut.Presentation GoncharovCut.Presentation.Spec
open GoncharovPeriod.KRS EdgeRealization
namespace NumberFieldAudit

set_option maxHeartbeats 5900000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 950
set_option maxRecDepth 4700

variable (F : Type) [Field F] [NumberField F]
    (A : ℕ → Type) [∀ n, AddCommGroup (A n)] (r : ∀ j, A (j+2) →+ target F j)
    (C : Type) [AddCommGroup C] [Module ℚ C] (c : List F → C)
    (δ : C →ₗ[ℚ] C ⊗[ℚ] C) (s : ℚ)
    (ρ : C →ₗ[ℚ] SourceAffine.Native F)
    (D : Type) [AddCommGroup D] [Module ℚ D] (d : List ℂ → D)
    (σmap : (F →+* ℂ) → C →ₗ[ℚ] D)
    (p : ℕ → D →ₗ[ℚ] ℝ) (a : ℕ → ℝ)

/-- The same result with generation and the support of decomposition
from KRS I Theorem C.a replacing the appeal to Proposition 7.5. -/
theorem from_decomposition
    (hb : ∀ j, IntegralBorel F j (r j))
    (hc : ∀ j, ComparisonExists F standard j (rationalRegulator F j (r j)))
    (hg : SourceSpanning.generated c) (hd : SourceSpanning.decomposition c)
    (hs : s ≠ 0)
    (hcut : ∀ L : List F, 2 ≤ L.length → L.Nodup → δ (c L) = SourceCut.normalized s c L)
    (hword : ∀ L : List F, 2 ≤ L.length → ρ (c L) = SourceAffine.word F L)
    (hinj : Function.Injective ρ)
    (hk : ∀ n : ℕ, 2 ≤ n → Nonempty ((ℚ ⊗[ℤ] A n) ≃ₗ[ℚ]
      ↥(weight F c n ⊓ LinearMap.ker δ : Submodule ℚ C)))
    (hσ : ∀ (σ : F →+* ℂ) (L : List F), 3 ≤ L.length → σmap σ (c L) = d (L.map σ))
    (hp : ∀ j : ℕ, 4 ≤ j+2 → a (j+2) ≠ 0 ∧ ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 →
      (p (j+2) (-d (classicalWord j z)) : ℂ) = literal (j+2) (a (j+2)) z) :
    Zagier F A r ∧ Generation F ∧ ClassicalSpan F ∧ DepthCriterion F ∧ Graded F := by
  exact aligned F A r C c δ s ρ D d σmap p a hb hc
    (SourceSpanning.distinct_span c hg hd) hs hcut hword hinj hk hσ hp

end NumberFieldAudit
#print axioms NumberFieldAudit.from_decomposition
