import ZagierComparison
import DirectSymbolCoordinates

/-!
# Real span of the actual midpoint columns

The analytic slice hypothesis yields a single finite grid for all targets.
For every prescribed top vector we construct real coefficients on the
nearby midpoint solutions annihilating the entire lower symbol and all
lower periods. No abstract regulator tower is used.
-/

noncomputable section
open Finset Module NumberField WeightFive.FourierCount GlobalSieve
open DirectLabels DirectLabels.Groups DirectSymbol PeriodCriterion RestrictionRank
open scoped Classical TensorProduct
namespace ZagierSpan
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 250000

/-- The solution weights here are all one. The inverse Gram operator
interpolates the functional at any tuple of the full grid. -/
theorem interpolate {T X J M : Type*} [Fintype T] [Fintype X] [Fintype J]
    [AddCommGroup M] [Module ℝ M]
    (V : Submodule ℝ (T → ℝ)) (π : X → T) (f : X → J → ℝ)
    (res : Restriction V π f)
    (H : J → T → M) (piece : ∀ (φ : Dual ℝ M) j, (fun t => φ (H j t)) ∈ V)
    (col : X → M) (decompose : ∀ x, col x = ∑ j, f x j • H j (π x))
    (t : T) (b : J → ℝ) :
    ∃ c : X → ℝ, (∑ x, c x • col x) = ∑ j, b j • H j t := by
  let A := fun x => atTuple V (f x) (π x)
  let w := fun _ : X => (1:ℝ)
  have pos : ∀ u, u ≠ 0 → 0 < GramWitness.energy w A u := positive V π f res
  obtain ⟨u,hu⟩ := GramWitness.onto w A pos (atTuple V b t)
  refine ⟨fun x => A x u,sub_eq_zero.mp ?_⟩
  apply (Module.forall_dual_apply_eq_zero_iff (K := ℝ) _).mp
  intro φ
  let B : J → V := fun j => ⟨_,piece φ j⟩
  have he (x : X) : φ (col x) = A x B := by
    rw [decompose x,map_sum]
    simp only [map_smul,smul_eq_mul]
    rfl
  rw [map_sub,map_sum,map_sum]
  simp only [map_smul,smul_eq_mul,he]
  change (∑ x, A x u * A x B) - atTuple V b t B = 0
  rw [← hu,GramWitness.gram_apply]
  simp only [w,one_mul,sub_self]

open ZagierComparison

variable (F : Type) [Field F] [NumberField F] (i : ℕ) {η : ℝ} (hη : 0 < η)
    (P : Family (Axis F) (Labels i)) (S : Labels i → Finset (𝓞 F))

def basisPiece (j : PeriodCriterion.Index F i) (u : Row S) : Full F i :=
  match j with
  | .inl a => (rowForm i (injectBottom F i) (injectPeriod F i) a
      (fun _ => offset (canonical F) + ∑ l, (G i).logContribution S (canonical F) l (u l)), 0)
  | .inr σ => (0,unitVector F i σ)

theorem piece_small (φ : Dual ℝ (Full F i)) (j : PeriodCriterion.Index F i) :
    (fun u => φ (basisPiece F i S j u)) ∈ SymbolRows.small (fun l => ↥(S l)) (i+2) := by
  cases j with
  | inl j =>
    let c : Labels i := ⟨0, by unfold ZagierComparison.length; omega⟩
    exact (G i).linear_test_small (V:=RealLog F) (Z:=Low F i) S (canonical F) i (injectBottom F i) (injectPeriod F i)
      j c (φ.comp (LinearMap.inl ℝ _ _))
  | inr σ => exact SymbolRows.constant _ _ (φ (0,unitVector F i σ))

theorem decompose (hS : Valid F i S) (x : Solution F i S η) :
    fullVector F i (arg F i S η x) =
      ∑ j, tests F i (arg F i S η) x j • basisPiece F i S j x.val := by
  have hv := (G i).column_affine (V:=RealLog F) (Z:=Low F i) S (canonical F) i (injectBottom F i) (injectPeriod F i)
    x.val (fun l => hS.2.1 l _ (x.val l).property) x.property.1
  rw [← lowerVector_eq] at hv
  rw [Fintype.sum_sum_type]
  apply Prod.ext
  · simp only [fullVector,Prod.fst_add,Prod.fst_sum,Prod.smul_fst,basisPiece,tests,
      Sum.elim_inl,Sum.elim_inr,smul_zero,sum_const_zero,add_zero]
    exact hv
  · simp only [fullVector,Prod.snd_add,Prod.snd_sum,Prod.smul_snd,basisPiece,tests,
      Sum.elim_inl,Sum.elim_inr,smul_zero,sum_const_zero,zero_add]
    exact (top_sum F i (periods F (i+2) (arg F i S η x))).symm

theorem select (y : TopRow F i) (u : Row S) :
    (∑ j : PeriodCriterion.Index F i, Sum.elim (fun _ => (0:ℝ)) y j • basisPiece F i S j u) = (0,y) := by
  unfold PeriodCriterion.Index
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,zero_smul,sum_const_zero,zero_add,Sum.elim_inr,basisPiece]
  apply Prod.ext
  · simp only [Prod.fst_sum,Prod.smul_fst,smul_zero,sum_const_zero]
  · rw [Prod.snd_sum]
    exact top_sum F i y

theorem witness (hS : Valid F i S)
    (res : Restriction (SymbolRows.small (fun j => ↥(S j)) (i+2))
      (fun x : Solution F i S η => x.val) (tests F i (arg F i S η)))
    (y : TopRow F i) :
    ∃ c : Solution F i S η → ℝ,
      (∑ x, c x • fullVector F i (arg F i S η x)) = (0,y) := by
  let u : Row S := fun j => ⟨_,(hS.1 j).choose_spec⟩
  obtain ⟨c,hc⟩ := interpolate _ _ _ res (basisPiece F i S) (piece_small F i S)
    (fun x => fullVector F i (arg F i S η x)) (decompose F i S hS) u
      (Sum.elim (fun _ => (0:ℝ)) y)
  exact ⟨c,hc.trans (select F i S y u)⟩

theorem grid
    (hP : ∀ j, ∀ y ∈ P.Z j, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
    (hs : ∀ j, P.Z j ⊆ (P.μ j).support)
    (hp : Slices F i hη P) :
    ∃ S : Labels i → Finset (𝓞 F), Valid F i S ∧
      ∀ y : TopRow F i, ∃ c : Solution F i S η → ℝ,
        (∑ x, c x • fullVector F i (arg F i S η x)) = (0,y) := by
  obtain ⟨S,hS,res⟩ := ZagierComparison.restriction F i hη P hP hs hp
  exact ⟨S,hS,witness F i S hS res⟩

theorem span
    (hP : ∀ j, ∀ y ∈ P.Z j, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
    (hs : ∀ j, P.Z j ⊆ (P.μ j).support)
    (hp : Slices F i hη P) :
    ∃ X : Finset F, (∀ x ∈ X, region F η x) ∧
      ∀ y : TopRow F i, ((0,y) : Full F i) ∈
        Submodule.span ℝ (fullVector F i '' (X : Set F)) := by
  obtain ⟨S,_,hw⟩ := grid F i hη P hP hs hp
  refine ⟨univ.image (arg F i S η),?_,?_⟩
  · intro a ha
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    exact x.property.2
  · intro y
    obtain ⟨c,hc⟩ := hw y
    rw [← hc]
    apply Submodule.sum_mem
    intro x hx
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,mem_image_of_mem _ hx,rfl⟩)

theorem excludes {x : F} (hx : region F η x) : x ≠ 0 ∧ x ≠ 1 := by
  obtain ⟨σ⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have h := (hx σ).trans_le (min_le_right _ _)
  constructor
  · rintro rfl
    norm_num at h
  · rintro rfl
    rw [map_one, show (1:ℂ)-1/2 = 1/2 by norm_num] at h
    norm_num at h

/-- The coefficients are indexed by distinct field arguments, with all
lower rows zero and an arbitrary real vector at the top. -/
theorem coordinates
    (hP : ∀ j, ∀ y ∈ P.Z j, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
    (hs : ∀ j, P.Z j ⊆ (P.μ j).support)
    (hp : Slices F i hη P) :
    ∃ X : Finset F, (∀ x ∈ X, x ≠ 0 ∧ x ≠ 1 ∧ region F η x) ∧
      ∀ y : TopRow F i, ∃ c : ↥X → ℝ,
        (∑ x, c x • lowerVector F i x.val) = 0 ∧
        ∀ σ : Place F (i+2), (∑ x, c x * period F (i+2) σ x.val) = y σ := by
  obtain ⟨X,hX,hw⟩ := span F i hη P hP hs hp
  refine ⟨X,fun x hx => ⟨(excludes F (hX x hx)).1,(excludes F (hX x hx)).2,hX x hx⟩,?_⟩
  intro y
  obtain ⟨c,hc⟩ := (Fintype.mem_span_image_iff_exists_fun ℝ).mp (hw y)
  refine ⟨c,?_,fun σ => ?_⟩
  · have he := congrArg Prod.fst hc
    rwa [Prod.fst_sum] at he
  · have he := congrArg Prod.snd hc
    rw [Prod.snd_sum] at he
    have hσ := congrFun he σ
    rw [sum_apply] at hσ
    exact hσ

end ZagierSpan
#print axioms ZagierSpan.interpolate
#print axioms ZagierSpan.piece_small
#print axioms ZagierSpan.decompose
#print axioms ZagierSpan.select
#print axioms ZagierSpan.witness
#print axioms ZagierSpan.grid
#print axioms ZagierSpan.span
#print axioms ZagierSpan.excludes
#print axioms ZagierSpan.coordinates
