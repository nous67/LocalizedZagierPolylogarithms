import GoncharovSymmetry

/-!
# From an open box around the midpoint to the full real interval

Let S be the set of lower endpoints for which all simultaneous
arguments in a symmetric box vanish. At its infimum the same holds by
finiteness of the embeddings. If positive, move uniformly a small
rational fraction of the way towards 1/2. The widened box then maps
inside the old one while all coordinates move within the tolerance.
-/
noncomputable section
open scoped Classical
namespace GoncharovDilogr.Box
set_option maxHeartbeats 3400000
variable {F V I : Type} [Field F] [NumberField F] [Fintype I] [Nonempty I]
    [AddCommGroup V] (f : F → V) (ρ : I → F →+* ℝ)

def Vanish (p : ℝ) : Prop :=
  ∀ x : F, (∀ i, ρ i x ∈ Set.Ioo p (1-p)) → f x = 0

private theorem shrink (p u t b ε : ℝ)
    (hu : u ∈ Set.Ioo b (1-b)) (hb : 0 ≤ b) (ht : 0 < t) (ht' : t < 1)
    (hs : t < ε) (hd : p - t*(1/2-p)/2 ≤ b) (hp : p < 1/2) :
    (1-t)*u+t/2 ∈ Set.Ioo p (1-p) ∧ |u-((1-t)*u+t/2)| < ε := by
  have hu0 : 0 < u := hb.trans_lt hu.1
  have hu1 : u < 1 := by linarith [hu.2]
  have hh := mul_pos ht (show 0 < 1/2-p by linarith)
  have hb' : b < p ∨ p ≤ b := lt_or_ge _ _
  have hlo : p < (1-t)*b+t/2 := by
    rcases hb' with h|h <;> nlinarith
  refine ⟨⟨?_,?_⟩,abs_lt.mpr ⟨?_,?_⟩⟩
  · nlinarith [hu.1]
  · nlinarith [hu.2]
  · nlinarith
  · nlinarith

theorem box_interval
    (step : ∀ p : ℝ, 0 < p → p < 1/2 → Vanish f ρ p →
      ∃ ε : ℝ, 0 < ε ∧ ∀ x y : F,
        (∀ i, ρ i x ∈ Set.Ioo (p-ε) (1-(p-ε))) →
        (∀ i, |ρ i x-ρ i y| < ε) → f x = f y)
    (r : ℝ) (hr : 0 < r) (hz : ∀ x : F, (∀ i, |ρ i x-1/2| < r) → f x = 0) :
    ∀ x : F, (∀ i, 0 < ρ i x ∧ ρ i x < 1) → f x = 0 := by
  let S : Set ℝ := {a | 0 ≤ a ∧ a < 1/2 ∧ Vanish f ρ a}
  let a := max 0 (1/2-r)
  have ha : a < 1/2 := max_lt (by norm_num) (by linarith)
  have haS : a ∈ S := by
    refine ⟨le_max_left _ _,ha,?_⟩
    intro x hx
    have hlo : 1/2-r ≤ a := le_max_right _ _
    exact hz x fun i => abs_lt.mpr ⟨by linarith [(hx i).1],by linarith [(hx i).2]⟩
  have hs : S.Nonempty := ⟨a,haS⟩
  have hb : BddBelow S := ⟨0,fun _ hm => hm.1⟩
  let p := sInf S
  have hp : 0 ≤ p := le_csInf hs (fun _ hm => hm.1)
  have hp' : p < 1/2 := (csInf_le hb haS).trans_lt ha
  have hv : Vanish f ρ p := by
    intro x hx
    let m : I → ℝ := fun i => min (ρ i x) (1-ρ i x)
    obtain ⟨i,_,hmin⟩ := Finset.exists_min_image Finset.univ m Finset.univ_nonempty
    have hi : p < m i := lt_min (hx i).1 (by linarith [(hx i).2])
    obtain ⟨b,hbS,hbi⟩ := exists_lt_of_csInf_lt hs hi
    apply hbS.2.2 x
    intro j
    have h : b < m j := hbi.trans_le (hmin j (Finset.mem_univ j))
    exact ⟨(lt_min_iff.mp h).1,by linarith [(lt_min_iff.mp h).2]⟩
  have hp0 : p = 0 := by
    by_contra hne
    have hpos := lt_of_le_of_ne hp (Ne.symm hne)
    obtain ⟨ε,hε,hmore⟩ := step p hpos hp' hv
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min (show (0:ℝ)<1 by norm_num) hε)
    let t : ℝ := q
    have ht : 0 < t := hq
    obtain ⟨ht',htε⟩ := lt_min_iff.mp hq'
    let b := max 0 (max (p-ε) (p-t*(1/2-p)/2))
    have hb0 : 0 ≤ b := le_max_left _ _
    have hbε : p-ε ≤ b := (le_max_left _ _).trans (le_max_right _ _)
    have hbt : p-t*(1/2-p)/2 ≤ b := (le_max_right _ _).trans (le_max_right _ _)
    have hbp : b < p := max_lt hpos (max_lt (by linarith) (by nlinarith))
    have hbS : b ∈ S := by
      refine ⟨hb0,hbp.trans hp',?_⟩
      intro x hx
      let y : F := (1-q)*x+q/2
      have hey (i) : ρ i y = (1-t)*ρ i x+t/2 := by simp [y,t,map_ratCast,map_ofNat]
      have hxy (i) := shrink p (ρ i x) t b ε (hx i) hb0 ht ht' htε hbt hp'
      have he := hmore x y (fun i => ⟨hbε.trans_lt (hx i).1,by linarith [(hx i).2]⟩)
        (fun i => by rw [hey]; exact (hxy i).2)
      exact he.trans (hv y (fun i => by rw [hey]; exact (hxy i).1))
    exact (not_le_of_gt hbp) (csInf_le hb hbS)
  rw [hp0] at hv
  intro x hx
  exact hv x (fun i => ⟨(hx i).1,by simpa using (hx i).2⟩)

end GoncharovDilogr.Box
#print axioms GoncharovDilogr.Box.box_interval
