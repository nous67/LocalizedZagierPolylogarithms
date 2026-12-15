import SourceFullClassical

/-!
# Number fields with the full domain of 42 and the projected domain of 44

The new statement has exactly the arithmetic premises of from_decomposition.
Its weight-one calculation does not use any of those premises. The graded
isomorphisms are assembled across the positive total weights at each length,
with their values fixed by the homogeneous bracket tests.
-/
noncomputable section
open scoped Classical DirectSum TensorProduct
open NumberField PeriodCriterion BBDR.Published
open GoncharovCut GoncharovCut.Presentation GoncharovCut.Presentation.Spec
open GoncharovPeriod.KRS EdgeRealization
namespace NumberFieldAudit
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 950
set_option maxRecDepth 4700

variable (F : Type) [Field F] [NumberField F]

abbrev Layers (k i : ℕ) := (formal F).gr (i+1) k
abbrev Words (k i : ℕ) := Shuffle.model (degree (i+1-2)) (i+1) (k+1) (formal F).firstLayer

def AssembledGraded : Prop :=
  ∀ k : ℕ, ∃ E : (⨁ i, Layers F k i) ≃ₗ[ℚ] (⨁ i, Words F k i),
    ∀ i : ℕ, ∃ e : Layers F k i ≃ₗ[ℚ] Words F k i,
    (∀ z, E (DirectSum.lof ℚ ℕ (Layers F k) i z) = DirectSum.lof ℚ ℕ (Words F k) i (e z)) ∧
    ∀ x : (formal F).D (i+1) (k+1),
      Shuffle.evaluate (degree (i+1-2)) (i+1) (k+1) (formal F).firstLayer (Nat.succ_pos k)
        (e (Submodule.Quotient.mk x)) =
      Shuffle.evaluate (degree (i+1-2)) (i+1) (k+1) (formal F).weights (Nat.succ_pos k)
        ((formal F).lieCut (degree (i+1-2)) (i+1) k (independent F) (anti F) (jacobi F) x.val)

theorem assemble_graded (h : Graded F) : AssembledGraded F := by
  intro k
  let e : ∀ i : ℕ, Layers F k i ≃ₗ[ℚ] Words F k i :=
    fun i => (h (i+1) (Nat.succ_pos i) k).exists.choose
  refine ⟨DFinsupp.mapRange.linearEquiv e,fun i => ⟨e i,?_,?_⟩⟩
  · intro z
    change DirectSum.lmap (fun j => (e j).toLinearMap) (DirectSum.lof ℚ ℕ (Layers F k) i z) = _
    rw [DirectSum.lmap_lof]
    rfl
  · exact (h (i+1) (Nat.succ_pos i) k).exists.choose_spec

variable (A : ℕ → Type) [∀ n, AddCommGroup (A n)] (r : ∀ j, A (j+2) →+ target F j)
    (C : Type) [AddCommGroup C] [Module ℚ C] (c : List F → C)
    (δ : C →ₗ[ℚ] C ⊗[ℚ] C) (s : ℚ)
    (ρ : C →ₗ[ℚ] SourceAffine.Native F)
    (D : Type) [AddCommGroup D] [Module ℚ D] (d : List ℂ → D)
    (σmap : (F →+* ℂ) → C →ₗ[ℚ] D)
    (p : ℕ → D →ₗ[ℚ] ℝ) (a : ℕ → ℝ)

theorem full_results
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
    Zagier F A r ∧ Generation F ∧ FullClassicalSpan F ∧ DepthCriterion F ∧
    Graded F ∧ AssembledGraded F := by
  obtain ⟨hz,hg',hcl,hdep,hgr⟩ := from_decomposition F A r C c δ s ρ D d σmap p a
    hb hc hg hd hs hcut hword hinj hk hσ hp
  exact ⟨hz,hg',full_classical F hcl,hdep,hgr,assemble_graded F hgr⟩

end NumberFieldAudit
#print axioms NumberFieldAudit.assemble_graded
#print axioms NumberFieldAudit.full_results
