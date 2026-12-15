import GoncharovBoxData

/-!
# Real neighborhoods for simultaneous propagation

At every point of the closed interval both reciprocal coordinates lie in
[1/(1-p),1/p]. Their midpoint is strictly inside, including at the two
endpoints. All second arguments of the five pairs on the diagonal are
strict convex combinations of the reciprocal coordinates.
-/
noncomputable section
open Filter Topology
namespace GoncharovDilogr.Box
set_option maxHeartbeats 3500000
set_option maxRecDepth 3100

private theorem ratio {p P Q : ℝ} (hp : 0 < p) (hu : p < 1/2)
    (hP : 1/(1-p) ≤ P ∧ P ≤ 1/p) (hQ : 1/(1-p) < Q ∧ Q < 1/p) :
    0 < P ∧ 0 < Q ∧ p < Q/(P+Q) ∧ Q/(P+Q) < 1-p := by
  have hp' : 0 < 1-p := by linarith
  have hP₀ := lt_of_lt_of_le (one_div_pos.mpr hp') hP.1
  have hQ₀ := lt_trans (one_div_pos.mpr hp') hQ.1
  refine ⟨hP₀,hQ₀,(lt_div_iff₀ (add_pos hP₀ hQ₀)).mpr ?_,
    (div_lt_iff₀ (add_pos hP₀ hQ₀)).mpr ?_⟩
  · linarith only [(le_div_iff₀ hp).mp hP.2,(div_lt_iff₀ hp').mp hQ.1]
  · linarith only [(lt_div_iff₀ hp).mp hQ.2,(div_le_iff₀ hp').mp hP.1]

private theorem inside {L U A B C T S D : ℝ} (ha : L ≤ A ∧ A ≤ U) (hb : L ≤ B ∧ B ≤ U)
    (hl : 2*L < A+B) (hu : A+B < 2*U)
    (hc : C = (A+B)/2) (ht : T = (2*A+B)/3) (hs : S = A+B-T) (hd : D = A+C-T) :
    (L < C ∧ C < U) ∧ (L < T ∧ T < U) ∧ (L < S ∧ S < U) ∧ (L < D ∧ D < U) := by
  obtain ⟨ha₁,ha₂⟩ := ha
  obtain ⟨hb₁,hb₂⟩ := hb
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

private theorem eventually_good (p : ℝ) (hp : 0 < p) (hu : p < 1/2)
    (a : ℝ) (P Q : ℝ × ℝ → ℝ) (hP : ContinuousAt P (a,a)) (hQ : ContinuousAt Q (a,a))
    (hP' : 1/(1-p) ≤ P (a,a) ∧ P (a,a) ≤ 1/p)
    (hQ' : 1/(1-p) < Q (a,a) ∧ Q (a,a) < 1/p) :
    ∀ᶠ z in 𝓝 (a,a), GoodR p (z.2-z.1) (P z) (Q z) := by
  obtain ⟨ha,hb,hl,hr⟩ := ratio hp hu hP' hQ'
  let D : ℝ × ℝ → ℝ := fun z => P z + Q z + (z.2-z.1)*P z*Q z
  let X : ℝ × ℝ → ℝ := fun z => 1+(z.2-z.1)*P z
  let Y : ℝ × ℝ → ℝ := fun z => 1+(z.2-z.1)*Q z
  let R : ℝ × ℝ → ℝ := fun z => Q z / D z
  let S : ℝ × ℝ → ℝ := fun z => X z * R z
  have hD : ContinuousAt D (a,a) := by unfold D; fun_prop
  have hX : ContinuousAt X (a,a) := by unfold X; fun_prop
  have hY : ContinuousAt Y (a,a) := by unfold Y; fun_prop
  have hpos : 0 < D (a,a) := by simpa [D] using add_pos ha hb
  have hR : ContinuousAt R (a,a) := hQ.div hD hpos.ne'
  have hS : ContinuousAt S (a,a) := hX.mul hR
  have hr' : Set.Ioo p (1-p) ∈ 𝓝 (R (a,a)) := by simpa [R,D] using Ioo_mem_nhds hl hr
  have hs' : Set.Ioo p (1-p) ∈ 𝓝 (S (a,a)) := by simpa [S,X] using hr'
  filter_upwards [hP.eventually (lt_mem_nhds ha),hQ.eventually (lt_mem_nhds hb),
    hX.eventually (lt_mem_nhds (show 0 < X (a,a) by simp [X])),
    hY.eventually (lt_mem_nhds (show 0 < Y (a,a) by simp [Y])),
    hD.eventually (lt_mem_nhds hpos),hR.eventually hr',hS.eventually hs']
    with z hp' hq' hx hy hd he hf
  exact ⟨hp',hq',hx,hy,hd,he,hf⟩

theorem box_limit (p : ℝ) (hp : 0 < p) (hu : p < 1/2) (a : ℝ)
    (ha : a ∈ Set.Icc p (1-p)) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (a,a), Nice p z.1 z.2 := by
  let d : ℝ × ℝ → ℝ := fun z => z.2-z.1
  let A : ℝ × ℝ → ℝ := fun z => 1/z.1
  let B : ℝ × ℝ → ℝ := fun z => 1/(1-z.2)
  let C : ℝ × ℝ → ℝ := fun z => (A z+B z)/2
  let T : ℝ × ℝ → ℝ := fun z => (2*A z+B z)/3
  let S : ℝ × ℝ → ℝ := fun z => (A z+B z-T z+d z*A z*B z)/(1+d z*T z)
  let D : ℝ × ℝ → ℝ := fun z => (A z+C z-T z+d z*A z*C z)/(1+d z*T z)
  have ha0 : 0 < a := hp.trans_le ha.1
  have ha1 : a < 1 := by linarith [ha.2]
  have ha' : 0 < 1-a := sub_pos.mpr ha1
  have hd : ContinuousAt d (a,a) := continuousAt_snd.sub continuousAt_fst
  have ca : ContinuousAt A (a,a) := continuousAt_const.div continuousAt_fst ha0.ne'
  have cb : ContinuousAt B (a,a) :=
    continuousAt_const.div (continuousAt_const.sub continuousAt_snd) ha'.ne'
  have cc : ContinuousAt C (a,a) := (ca.add cb).div_const _
  have ct : ContinuousAt T (a,a) := ((ca.const_mul _).add cb).div_const _
  have hr : 1 + d (a,a)*T (a,a) ≠ 0 := by simp [d]
  have cs : ContinuousAt S (a,a) :=
    (((ca.add cb).sub ct).add ((hd.mul ca).mul cb)).div
      (continuousAt_const.add (hd.mul ct)) hr
  have cd : ContinuousAt D (a,a) :=
    (((ca.add cc).sub ct).add ((hd.mul ca).mul cc)).div
      (continuousAt_const.add (hd.mul ct)) hr
  have ba : 1/(1-p) ≤ A (a,a) ∧ A (a,a) ≤ 1/p :=
    ⟨one_div_le_one_div_of_le ha0 ha.2,one_div_le_one_div_of_le hp ha.1⟩
  have bb : 1/(1-p) ≤ B (a,a) ∧ B (a,a) ≤ 1/p :=
    ⟨one_div_le_one_div_of_le ha' (by linarith [ha.1]),
      one_div_le_one_div_of_le hp (by linarith [ha.2])⟩
  have hab : 2*(1/(1-p)) < A (a,a)+B (a,a) ∧ A (a,a)+B (a,a) < 2*(1/p) := by
    rcases le_total a (1/2) with h|h
    · have e₁ : 1/(1-p) < A (a,a) := one_div_lt_one_div_of_lt ha0 (by linarith)
      have e₂ : B (a,a) < 1/p := one_div_lt_one_div_of_lt hp (show p < 1-a by linarith)
      exact ⟨by linarith only [e₁,bb.1],by linarith only [e₂,ba.2]⟩
    · have e₁ : 1/(1-p) < B (a,a) := one_div_lt_one_div_of_lt ha' (by linarith)
      have e₂ : A (a,a) < 1/p := one_div_lt_one_div_of_lt hp (show p < a by linarith)
      exact ⟨by linarith only [e₁,ba.1],by linarith only [e₂,bb.2]⟩
  obtain ⟨bc,bt,bs,bd⟩ := inside (C := C (a,a)) (T := T (a,a)) (S := S (a,a)) (D := D (a,a))
    ba bb hab.1 hab.2 rfl rfl (by simp [S,d]) (by simp [D,d])
  have hAC := eventually_good p hp hu a A C ca cc ba bc
  have hTD := eventually_good p hp hu a T D ct cd ⟨bt.1.le,bt.2.le⟩ bd
  have hBD := eventually_good p hp hu a B D cb cd bb bd
  have hSC := eventually_good p hp hu a S C cs cc ⟨bs.1.le,bs.2.le⟩ bc
  have hTS := eventually_good p hp hu a T S ct cs ⟨bt.1.le,bt.2.le⟩ bs
  have hi := Ioo_mem_nhds ha0 ha1
  have h₁ : ContinuousAt Prod.fst (a,a) := continuousAt_fst
  have h₂ : ContinuousAt Prod.snd (a,a) := continuousAt_snd
  filter_upwards [h₁.eventually hi,h₂.eventually hi,hAC,hTD,hBD,hSC,hTS]
    with z hx hy ac td bd' sc ts
  exact ⟨hx.1,hx.2,hy.1,hy.2,ac,td,bd',sc,ts⟩

end GoncharovDilogr.Box
#print axioms GoncharovDilogr.Box.box_limit
