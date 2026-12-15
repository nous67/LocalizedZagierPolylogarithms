import GoncharovSpreadNear

/-!
# Extending an interval of vanishing across its endpoint

On the diagonal, the first entry of each pair used in the five-term
argument lies in [1/(1-p),1/p], and the second entry lies strictly inside.
These inequalities place both auxiliary arguments strictly between p
and 1-p. Continuity then applies simultaneously to all five pairs.
-/
noncomputable section
open Filter Topology
namespace GoncharovDilogr
set_option maxHeartbeats 3500000
set_option maxRecDepth 3100

private theorem spread_ratio {p P Q : ℝ} (hp : 0 < p) (hu : p < 1/2)
    (hP : 1/(1-p) ≤ P ∧ P ≤ 1/p) (hQ : 1/(1-p) < Q ∧ Q < 1/p) :
    0 < P ∧ 0 < Q ∧ p < Q/(P+Q) ∧ Q/(P+Q) < 1-p := by
  have hp' : 0 < 1-p := by linarith
  have hP₀ := lt_of_lt_of_le (one_div_pos.mpr hp') hP.1
  have hQ₀ := lt_trans (one_div_pos.mpr hp') hQ.1
  refine ⟨hP₀,hQ₀,(lt_div_iff₀ (add_pos hP₀ hQ₀)).mpr ?_,
    (div_lt_iff₀ (add_pos hP₀ hQ₀)).mpr ?_⟩
  · linarith only [(le_div_iff₀ hp).mp hP.2,(div_lt_iff₀ hp').mp hQ.1]
  · linarith only [(lt_div_iff₀ hp).mp hQ.2,(div_le_iff₀ hp').mp hP.1]

private theorem spread_inside {A B C T S D : ℝ} (hab : B < A)
    (hc : C = (A+B)/2) (ht : T = (2*A+B)/3) (hs : S = A+B-T) (hd : D = A+C-T) :
    (B < C ∧ C < A) ∧ (B < T ∧ T < A) ∧ (B < S ∧ S < A) ∧ (B < D ∧ D < A) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

variable {V : Type*} [AddCommGroup V] {f : ℚ → V}

private theorem spread_good (p : ℝ) (hp : 0 < p) (hu : p < 1/2)
    (hz : ∀ q : ℚ, p < (q:ℝ) → (q:ℝ) < 1-p → f q = 0)
    (P Q : ℝ × ℝ → ℝ) (hP : ContinuousAt P (p,p)) (hQ : ContinuousAt Q (p,p))
    (hP' : 1/(1-p) ≤ P (p,p) ∧ P (p,p) ≤ 1/p)
    (hQ' : 1/(1-p) < Q (p,p) ∧ Q (p,p) < 1/p) :
    ∀ᶠ z in 𝓝 (p,p), ∀ x y a b : ℚ, z = ((x:ℝ),(y:ℝ)) →
      P z = (a:ℝ) → Q z = (b:ℝ) → Good f (y-x) a b := by
  obtain ⟨ha,hb,hl,hr⟩ := spread_ratio hp hu hP' hQ'
  exact eventually_good f p hz P Q hP hQ ha hb hl hr

theorem FiveRelation.extend (h : FiveRelation f) (p : ℝ) (hp : 0 < p) (hu : p < 1/2)
    (hz : ∀ q : ℚ, p < (q:ℝ) → (q:ℝ) < 1-p → f q = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℚ, p-ε < (q:ℝ) → (q:ℝ) < p+ε → f q = 0 := by
  let d : ℝ × ℝ → ℝ := fun z => z.2-z.1
  let A : ℝ × ℝ → ℝ := fun z => 1/z.1
  let B : ℝ × ℝ → ℝ := fun z => 1/(1-z.2)
  let C : ℝ × ℝ → ℝ := fun z => (A z+B z)/2
  let T : ℝ × ℝ → ℝ := fun z => (2*A z+B z)/3
  let S : ℝ × ℝ → ℝ := fun z => (A z+B z-T z+d z*A z*B z)/(1+d z*T z)
  let D : ℝ × ℝ → ℝ := fun z => (A z+C z-T z+d z*A z*C z)/(1+d z*T z)
  have hp' : 0 < 1-p := by linarith
  have hd : ContinuousAt d (p,p) := continuousAt_snd.sub continuousAt_fst
  have ha : ContinuousAt A (p,p) := continuousAt_const.div continuousAt_fst hp.ne'
  have hb : ContinuousAt B (p,p) :=
    continuousAt_const.div (continuousAt_const.sub continuousAt_snd) hp'.ne'
  have hc : ContinuousAt C (p,p) := (ha.add hb).div_const _
  have ht : ContinuousAt T (p,p) := ((ha.const_mul _).add hb).div_const _
  have hr : 1 + d (p,p)*T (p,p) ≠ 0 := by simp [d]
  have hs : ContinuousAt S (p,p) :=
    (((ha.add hb).sub ht).add ((hd.mul ha).mul hb)).div
      (continuousAt_const.add (hd.mul ht)) hr
  have he : ContinuousAt D (p,p) :=
    (((ha.add hc).sub ht).add ((hd.mul ha).mul hc)).div
      (continuousAt_const.add (hd.mul ht)) hr
  have hab : B (p,p) < A (p,p) := one_div_lt_one_div_of_lt hp (by linarith)
  obtain ⟨bc,bt,bs,bd⟩ := spread_inside (C := C (p,p)) (T := T (p,p))
    (S := S (p,p)) (D := D (p,p)) hab rfl rfl (by simp [S,d]) (by simp [D,d])
  have hAC := spread_good p hp hu hz A C ha hc ⟨hab.le,le_rfl⟩ bc
  have hTD := spread_good p hp hu hz T D ht he ⟨bt.1.le,bt.2.le⟩ bd
  have hBD := spread_good p hp hu hz B D hb he ⟨le_rfl,hab.le⟩ bd
  have hSC := spread_good p hp hu hz S C hs hc ⟨bs.1.le,bs.2.le⟩ bc
  have hTS := spread_good p hp hu hz T S ht hs ⟨bt.1.le,bt.2.le⟩ bs
  apply near_zero f p hz hp hu
  filter_upwards [hAC,hTD,hBD,hSC,hTS] with z ac td bd' sc ts
  intro x y hxy hx hlt hy
  subst z
  apply h.spread x y hx hlt hy
  refine ⟨ac x y _ _ rfl ?_ ?_,td x y _ _ rfl ?_ ?_,bd' x y _ _ rfl ?_ ?_,
    sc x y _ _ rfl ?_ ?_,ts x y _ _ rfl ?_ ?_⟩ <;> simp [D,S,T,C,B,A,d]

end GoncharovDilogr
#print axioms GoncharovDilogr.FiveRelation.extend
