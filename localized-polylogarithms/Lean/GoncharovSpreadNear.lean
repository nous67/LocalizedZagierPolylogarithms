import GoncharovSpreadAlgebra

/-!
# Local control of the two rational arguments in the dilogarithm relation

At the diagonal the two arguments coincide and the perturbation of
their denominator vanishes. A fixed rational point just to the right
of the endpoint then propagates vanishing through that endpoint.
-/
open Filter Topology
namespace GoncharovDilogr
set_option maxHeartbeats 750000

variable {V : Type*} [AddCommGroup V] (f : ℚ → V) (p : ℝ)
  (hf : ∀ q : ℚ, p < (q : ℝ) → (q : ℝ) < 1-p → f q = 0)

include hf

theorem eventually_good (P Q : ℝ × ℝ → ℝ)
    (hP : ContinuousAt P (p,p)) (hQ : ContinuousAt Q (p,p))
    (hp : 0 < P (p,p)) (hq : 0 < Q (p,p))
    (hl : p < Q (p,p) / (P (p,p) + Q (p,p)))
    (hu : Q (p,p) / (P (p,p) + Q (p,p)) < 1-p) :
    ∀ᶠ z in 𝓝 (p,p), ∀ x y a b : ℚ, z = ((x:ℝ),(y:ℝ)) →
      P z = (a:ℝ) → Q z = (b:ℝ) → Good f (y-x) a b := by
  let D : ℝ × ℝ → ℝ := fun z => P z + Q z + (z.2-z.1)*P z*Q z
  let R : ℝ × ℝ → ℝ := fun z => Q z / D z
  let S : ℝ × ℝ → ℝ := fun z => (1+(z.2-z.1)*P z)*R z
  have hD : ContinuousAt D (p,p) := by unfold D; fun_prop
  have hne : D (p,p) ≠ 0 := by simpa [D] using (add_pos hp hq).ne'
  have hR : ContinuousAt R (p,p) := hQ.div hD hne
  have hS : ContinuousAt S (p,p) := by unfold S; fun_prop
  have hr : Set.Ioo p (1-p) ∈ 𝓝 (R (p,p)) := by
    simpa [R,D] using Ioo_mem_nhds hl hu
  have hs : Set.Ioo p (1-p) ∈ 𝓝 (S (p,p)) := by simpa [S] using hr
  filter_upwards [hP.eventually (lt_mem_nhds hp),hQ.eventually (lt_mem_nhds hq),
    hR.eventually hr,hS.eventually hs] with z hzP hzQ hzR hzS
  intro x y a b he ha hb
  subst z
  rw [ha] at hzP
  rw [hb] at hzQ
  refine ⟨by exact_mod_cast hzP,by exact_mod_cast hzQ,hf _ ?_ ?_,hf _ ?_ ?_⟩
  · push_cast
    simpa only [R,D,ha,hb] using hzR.1
  · push_cast
    simpa only [R,D,ha,hb] using hzR.2
  · push_cast
    simpa only [S,R,D,ha,hb] using hzS.1
  · push_cast
    simpa only [S,R,D,ha,hb] using hzS.2

theorem near_zero (hp : 0 < p) (hu : p < 1/2)
    (h : ∀ᶠ z in 𝓝 (p,p), ∀ x y : ℚ, z = ((x:ℝ),(y:ℝ)) →
      0 < x → x < y → y < 1 → f x = f y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℚ, p-ε < (q:ℝ) → (q:ℝ) < p+ε → f q = 0 := by
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨y,hy,hyr⟩ := exists_rat_btwn
    (show p < min (p+r) (1-p) from lt_min (by linarith) (by linarith))
  obtain ⟨hry,hyu⟩ := lt_min_iff.mp hyr
  let ε := min p ((y:ℝ)-p)
  have hε : 0 < ε := lt_min hp (sub_pos.mpr hy)
  have hεp : ε ≤ p := min_le_left _ _
  have hεy : ε ≤ (y:ℝ)-p := min_le_right _ _
  refine ⟨ε,hε,fun q hl hq => ?_⟩
  have hqr : dist ((q:ℝ),(y:ℝ)) (p,p) < r := by
    rw [Prod.dist_eq,max_lt_iff]
    change dist (q:ℝ) p < r ∧ dist (y:ℝ) p < r
    rw [Real.dist_eq,Real.dist_eq,abs_lt,abs_lt]
    constructor <;> constructor <;> linarith
  have h0 : (0:ℝ) < q := by linarith
  have hqy : (q:ℝ) < y := by linarith
  have hy1 : (y:ℝ) < 1 := by linarith
  exact (he hqr q y rfl (by exact_mod_cast h0) (by exact_mod_cast hqy)
    (by exact_mod_cast hy1)).trans (hf y hy hyu)

end GoncharovDilogr
#print axioms GoncharovDilogr.eventually_good
#print axioms GoncharovDilogr.near_zero
