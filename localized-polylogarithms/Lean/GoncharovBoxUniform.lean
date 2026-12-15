import Mathlib

/-!
# A uniform neighborhood of a compact real diagonal

Project the first coordinate onto the closed interval. Both original
coordinates are then within twice the prescribed tolerance of that point.
-/

open Filter Set
open scoped Topology
namespace GoncharovDilogr.Box

theorem uniform (p : ℝ) (hp : 0 < p) (hu : p < 1/2) (P : ℝ → ℝ → Prop)
    (hp' : ∀ a ∈ Set.Icc p (1-p), ∀ᶠ z : ℝ × ℝ in 𝓝 (a,a), P z.1 z.2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y : ℝ,
      x ∈ Set.Ioo (p-ε) (1-(p-ε)) → |x-y| < ε → P x y := by
  let K := (fun a : ℝ => (a,a)) '' Set.Icc p (1-p)
  let U := {z : ℝ × ℝ | P z.1 z.2}
  have hK : IsCompact K := isCompact_Icc.image (continuous_id.prodMk continuous_id)
  have hsub : K ⊆ interior U := by
    rintro _ ⟨a,ha,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (hp' a ha)
  obtain ⟨δ,hδ,hthick⟩ := hK.exists_thickening_subset_open isOpen_interior hsub
  let ε := min (p/2) (δ/2)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have he : ε ≤ δ/2 := min_le_right _ _
  refine ⟨ε,hε,?_⟩
  intro x y hx hxy
  obtain ⟨a,ha,hxa⟩ : ∃ a ∈ Set.Icc p (1-p), |x-a| < ε := by
    obtain ⟨hl,hr⟩ := hx
    by_cases h : x < p
    · exact ⟨p,⟨le_rfl,by linarith⟩,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
    by_cases k : 1-p < x
    · exact ⟨1-p,⟨by linarith,le_rfl⟩,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
    exact ⟨x,⟨le_of_not_gt h,le_of_not_gt k⟩,by simpa using hε⟩
  have hmem : (x,y) ∈ Metric.thickening δ K := by
    refine Metric.mem_thickening_iff.mpr ⟨(a,a),⟨a,ha,rfl⟩,?_⟩
    rw [Prod.dist_eq]
    change max (dist x a) (dist y a) < δ
    rw [Real.dist_eq,Real.dist_eq]
    apply max_lt (by linarith)
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hxy
    obtain ⟨h₃,h₄⟩ := abs_lt.mp hxa
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  change (x,y) ∈ U
  exact interior_subset (hthick hmem)

end GoncharovDilogr.Box
#print axioms GoncharovDilogr.Box.uniform
