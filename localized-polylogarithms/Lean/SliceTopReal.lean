import SliceTopTotals
import SliceAnalyticChainGerm

/-!
# The local polynomial independence lemma

We use real coordinates for the free totals and for the argument near
the vector with value 1/2 at each place. Index i contributes the corrected
period of weight (r i).val + 2 at place p i. Only distinct place-weight
pairs are required. The weight at any real place must be odd.
-/
noncomputable section
open MvPolynomial PeriodCriterion SliceAnalytic Filter
open scoped Classical Topology
namespace SliceTop
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 230000

variable {R B I : Type*} {N : ℕ}

def midpoint : Axis R B → ℝ
  | .inl _ => 1/2
  | .inr (_,false) => 1/2
  | .inr (_,true) => 0

theorem split_midpoint (j : Axis R B) : splitTotal midpoint j = 1/2 := by
  rcases j with j|⟨j,_|_⟩ <;> simp [splitTotal,splitPoly,midpoint]

theorem admissible_midpoint (j : Axis R B) :
    splitTotal midpoint j ∈ Complex.slitPlane ∧ ‖splitTotal midpoint j‖ < 1 := by
  rw [split_midpoint]
  exact scalar_disc (by rw [dist_self]; norm_num)

variable [Fintype R] [Fintype B]

theorem split_continuous : Continuous (splitTotal (R := R) (B := B)) := by
  have he : splitTotal (R := R) (B := B) =
      splitComplex ∘ (fun x i => (x i : ℂ)) := rfl
  rw [he]
  exact splitComplex.continuous.comp
    (continuous_pi (fun i => Complex.continuous_ofReal.comp (continuous_apply i)))

theorem admissible_eventually :
    ∀ᶠ y in 𝓝 (midpoint (R := R) (B := B)),
      ∀ j, splitTotal y j ∈ Complex.slitPlane ∧ ‖splitTotal y j‖ < 1 := by
  obtain ⟨U,hx,ho,_,hu⟩ := admissible_near (splitTotal (midpoint (R := R) (B := B)))
    admissible_midpoint
  filter_upwards [split_continuous.continuousAt.eventually (ho.eventually_mem hx)] with y hy
  exact hu _ hy

variable [Fintype I]

theorem local_independence (p : I → R ⊕ B) (r : I → Fin N)
    (hu : Function.Injective (fun i => (p i,r i)))
    (hr : ∀ i, (place (p i)).other = none → Odd ((r i).val + 2))
    (a b : Axis R B → ℝ) (Q : Totals (Axis R B) ℂ) (P : I → Totals (Axis R B) ℂ)
    (h : ∀ᶠ t in 𝓝 0, ∀ᶠ y in 𝓝 midpoint, eval (realTotals a b t y) Q +
      ∑ i, (zagier ((r i).val + 2) (splitTotal y (place (p i)).main) : ℂ) *
        eval (realTotals a b t y) (P i) = 0) :
    Q = 0 ∧ ∀ i, P i = 0 := by
  obtain ⟨T,hT,hzero⟩ := Filter.eventually_iff_exists_mem.mp h
  let ps := fun i => place (p i)
  have hinj : Function.Injective (fun i => ((ps i).main,r i)) := by
    intro i j he
    have hp : (ps i).main = (ps j).main := congrArg Prod.fst he
    have hr : r i = r j := congrArg Prod.snd he
    exact hu (Prod.ext (place_injective hp) hr)
  let Q' := bind₁ mergePoly Q
  let P' := fun i => bind₁ mergePoly (P i)
  have hz : Q' = 0 ∧ ∀ i, P' i = 0 := by
    apply corrected_germ (splitTotal midpoint) admissible_midpoint (determines_split hT)
      ps r hinj (fun i j => place_disjoint (p i) (p j)) (shifted a) (shifted b)
    rintro _ ⟨t,ht,rfl⟩
    apply unique_split (relation_analytic _ admissible_midpoint ps r
      (shifted a) (shifted b) (splitTotal t) Q' P')
    filter_upwards [hzero t ht,admissible_eventually] with y hy ha
    have he (i : I) := SlicePolylog.eval_place (splitTotal t) y (p i) (r i)
      (ha _).1 (ha _).2 (hr i)
    simp only [relation,ps,Q',P',eval_totals N a b t y ha,he]
    exact hy
  exact ⟨merge_injective (hz.1.trans (map_zero _).symm),
    fun i => merge_injective ((hz.2 i).trans (map_zero _).symm)⟩

end SliceTop
#print axioms SliceTop.admissible_eventually
#print axioms SliceTop.local_independence
