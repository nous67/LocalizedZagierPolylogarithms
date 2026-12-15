import PeriodRegularity

/-!
# A common cutoff and the period products at all archimedean places

The variables give one complex coordinate per infinite place. Restricting
a real place to the real axis preserves these estimates. The test indices
are precisely the lower and upper rows used by PeriodCriterion.determinant.
-/

noncomputable section
open Metric Filter NumberField
open scoped Topology ContDiff NNReal Classical
namespace PeriodCriterion
set_option maxHeartbeats 1300000

variable {η : ℝ} (hη : 0 < η) {I : Type*} [Fintype I]

def placeCutoff (x : I → ℂ) := ∏ i, periodBump hη (x i)

theorem placeCutoff_bounds (x : I → ℂ) :
    0 ≤ placeCutoff hη x ∧ placeCutoff hη x ≤ 1 :=
  ⟨Finset.prod_nonneg fun _ _ => (periodBump hη).nonneg,
   Finset.prod_le_one (fun _ _ => (periodBump hη).nonneg)
     (fun _ _ => (periodBump hη).le_one)⟩

theorem placeCutoff_one {x : I → ℂ}
    (h : ∀ i, ‖x i - 1/2‖ ≤ min η (1/8) / 4) : placeCutoff hη x = 1 :=
  Finset.prod_eq_one fun i _ => (periodBump hη).one_of_mem_closedBall
    (by rw [mem_closedBall,dist_eq_norm]; exact h i)

theorem placeCutoff_ne {x : I → ℂ} (h : placeCutoff hη x ≠ 0) (i : I) :
    ‖x i - 1/2‖ < min η (1/8) := by
  rw [← dist_eq_norm]
  apply lt_of_lt_of_le _ (periodBump_radius hη).le
  exact lt_of_not_ge fun h' => h (Finset.prod_eq_zero (Finset.mem_univ i)
    ((periodBump hη).zero_of_le_dist h'))

theorem placeCutoff_smooth : ContDiff ℝ ∞ (placeCutoff (I:=I) hη) :=
  contDiff_prod (f := fun i (x : I → ℂ) => periodBump hη (x i))
    (fun i _ => (periodBump hη).contDiff.comp (contDiff_apply ℝ ℂ i))

theorem placeCutoff_compact : HasCompactSupport (placeCutoff (I:=I) hη) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (fun _ : I => (1/2 : ℂ)) (min η (1/8))) ?_
  intro x hx
  rw [mem_closedBall,dist_pi_le_iff (by positivity)]
  intro i
  rw [dist_eq_norm]
  exact (placeCutoff_ne hη hx i).le

theorem placeCutoff_zagier (m : ℕ) (i : I) :
    ContDiff ℝ ∞ (fun x => placeCutoff hη x * zagier m (x i)) := by
  have eq : (fun x => placeCutoff hη x * zagier m (x i)) =
      fun x => (∏ j ∈ Finset.univ.erase i, periodBump hη (x j)) *
        (periodBump hη (x i) * zagier m (x i)) := by
    funext x
    rw [← mul_assoc,Finset.prod_erase_mul _ (fun j => periodBump hη (x j)) (Finset.mem_univ i)]
    rfl
  rw [eq]
  refine ContDiff.mul ?_ ?_
  · exact contDiff_prod (f := fun j (x : I → ℂ) => periodBump hη (x j))
      (fun j _ => (periodBump hη).contDiff.comp (contDiff_apply ℝ ℂ j))
  · exact (localized_smooth m _ ((periodBump_radius hη).trans_le
      ((min_le_right _ _).trans (by norm_num)))).comp (contDiff_apply ℝ ℂ i)

variable (F : Type*) [Field F] [NumberField F]

abbrev Index (i : ℕ) := Lower F i ⊕ Place F (i+2)

def archValue (i : ℕ) (j : Index F i) (x : InfinitePlace F → ℂ) : ℝ :=
  match j with
  | .inl none => 1
  | .inl (some ⟨m,σ⟩) => zagier (m.val+2) (x σ.val)
  | .inr σ => zagier (i+2) (x σ.val)

def archTest (i : ℕ) (j : Index F i) (x : InfinitePlace F → ℂ) : ℝ :=
  placeCutoff hη x * archValue F i j x

def allEmbeddings (u : F) (σ : InfinitePlace F) := σ.embedding u

theorem archTest_eq {X : Type*} (i : ℕ) (arg : X → F) (a : X) (j : Index F i) :
    archTest hη F i j (allEmbeddings F (arg a)) =
      placeCutoff hη (allEmbeddings F (arg a)) * tests F i arg a j := by
  rcases j with (_|⟨m,σ⟩)|σ <;> rfl

theorem cutoff_region {u : F} (h : placeCutoff hη (allEmbeddings F u) ≠ 0) :
    region F η u := by
  intro σ
  exact (placeCutoff_ne hη h σ).trans_le (min_le_min le_rfl (by norm_num))

theorem archTest_smooth (i : ℕ) (j : Index F i) :
    ContDiff ℝ ∞ (archTest hη F i j) := by
  rcases j with (_|⟨m,σ⟩)|σ
  · exact (placeCutoff_smooth (I:=InfinitePlace F) hη).mul (contDiff_const (c:=(1:ℝ)))
  · exact placeCutoff_zagier hη (m.val + 2) σ.val
  · exact placeCutoff_zagier hη (i + 2) σ.val

theorem archTest_compact (i : ℕ) (j : Index F i) :
    HasCompactSupport (archTest hη F i j) :=
  (placeCutoff_compact hη).mul_right

theorem product_regular (i : ℕ) (j k : Index F i) :
    (∃ K, LipschitzWith K (fun x => archTest hη F i j x * archTest hη F i k x)) ∧
    ∃ B : ℝ, ∀ x, |archTest hη F i j x * archTest hη F i k x| ≤ B := by
  have hc : HasCompactSupport (fun x => archTest hη F i j x * archTest hη F i k x) :=
    (archTest_compact hη F i j).mul_right
  have hs := (archTest_smooth hη F i j).mul (archTest_smooth hη F i k)
  refine ⟨ContDiff.lipschitzWith_of_hasCompactSupport hc hs (by simp), ?_⟩
  simpa only [Real.norm_eq_abs] using hc.exists_bound_of_continuous hs.continuous

theorem product_pullback {X : Type*} [PseudoMetricSpace X] {s : Set X}
    (i : ℕ) (j k : Index F i) (f : X → InfinitePlace F → ℂ) {K : ℝ≥0}
    (hf : LipschitzOnWith K f s) :
    ∃ C : ℝ, ∀ x ∈ s, |archTest hη F i j (f x) * archTest hη F i k (f x)| ≤ C ∧
      ∀ y ∈ s, |archTest hη F i j (f x) * archTest hη F i k (f x) -
        archTest hη F i j (f y) * archTest hη F i k (f y)| ≤ C * dist x y := by
  obtain ⟨⟨A,hA⟩,B,hB⟩ := product_regular hη F i j k
  refine ⟨max B (↑(A*K) : ℝ),fun x hx => ⟨(hB _).trans (le_max_left _ _),fun y hy => ?_⟩⟩
  rw [← Real.dist_eq]
  exact ((hA.comp_lipschitzOnWith hf).dist_le_mul x hx y hy).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

end PeriodCriterion
#print axioms PeriodCriterion.placeCutoff_bounds
#print axioms PeriodCriterion.placeCutoff_one
#print axioms PeriodCriterion.placeCutoff_ne
#print axioms PeriodCriterion.placeCutoff_smooth
#print axioms PeriodCriterion.placeCutoff_compact
#print axioms PeriodCriterion.placeCutoff_zagier
#print axioms PeriodCriterion.archTest_eq
#print axioms PeriodCriterion.cutoff_region
#print axioms PeriodCriterion.archTest_smooth
#print axioms PeriodCriterion.archTest_compact
#print axioms PeriodCriterion.product_regular
#print axioms PeriodCriterion.product_pullback
