import DirectBoxInterior
import DirectCount

/-!
# Extending prescribed labels to an exact arithmetic solution

For a fixed nonnegative test which is strictly positive whenever the
three continuous products equal one, every prescription of at most N
labels extends to an exact solution in the nonzero locus of the test.
The same large-scale threshold works for all such prescriptions.
-/
noncomputable section
open NumberField Finset MeasureTheory Filter WeightFive.FourierCount
open NumberField.mixedEmbedding (mixedSpace normAtPlace)
open GlobalSieve MainData TileScales PairTransfer KernelAssembly
open scoped Classical Topology
namespace DirectLabels.Groups
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

variable {C : Type} [Fintype C] {N : ℕ} (G : Groups C (4*N+2)) (T : Finset C)
  {F : Type} [Field F] [NumberField F] (P : Family (Axis F) C)
  (f : (C → Axis F → ℝ) → ℝ)
  (hs : ∀ i, P.Z i ⊆ (P.μ i).support)
  (hp : ∀ i, ∀ x ∈ interior (P.Z i), 0 < P.ρ i x)
  (hZ : P.Z = fun _ => DirectBox.box F)
  (hf : ContinuousOn f (Set.univ.pi P.Z)) (hn : ∀ z, 0 ≤ f z)
  (hw : ∀ y : C → Axis F → ℝ, (∏ i ∈ G.a, TileApprox.chart F (y i)) = 1 →
    (∏ i ∈ G.b, TileApprox.chart F (y i)) = 1 →
    (∏ i ∈ G.c, TileApprox.chart F (y i)) = 1 → 0 < f y)

include hs hp hZ hf hn hw in
theorem uniform_balanced (hT : T.card ≤ N) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Set.univ.pi P.Z, c ≤ G.density T (by omega) P (Midpoint.coeff F) f x := by
  have hu : ∀ i, ∀ z ∈ P.Z i, ∀ ν, normAtPlace ν (TileApprox.chart F z) ≠ 0 := by
    rw [hZ]
    exact fun _ => DirectBox.unit F
  have he : (Set.univ.pi P.Z).Nonempty := by
    rw [hZ]
    exact ⟨fun _ => DirectBox.localChart F 0,Set.mem_univ_pi.mpr fun _ =>
      interior_subset (DirectBox.center F)⟩
  have hd := G.density_continuous T (by omega) P (Midpoint.coeff F) f hu hf
  obtain ⟨x,hx,hmin⟩ := (isCompact_univ_pi P.compact).exists_isMinOn he hd
  refine ⟨_,?_,fun _ hy => hmin hy⟩
  exact G.positive_balanced T P f hs hp hf hn hZ hw x hx hT

theorem hit (S : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ) (t : ℕ)
    (ht : Good P S w (Midpoint.coeff F) t 1 1 (4*N+2))
    (hT : T.card ≤ N) (hreg : Test P f (Real.exp (1*t)))
    {c : ℝ} (he : Real.exp (-(1:ℝ)*t) < c)
    (hm : ∀ x ∈ Set.univ.pi P.Z, c ≤ G.density T (by omega) P (Midpoint.coeff F) f x)
    (v : Row S) :
    ∃ y : Row S, (∀ i ∈ T, y i = v i) ∧ G.solves S (Midpoint.coeff F) y ∧
      f (scaled S (height t) y) ≠ 0 := by
  let p := fun y : Row S => fun i : ↥T => y i.val
  have hpr : Freezes p T := fun _ _ =>
    ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => funext fun i => h _ i.property⟩
  have hx : scaled S (height t) v ∈ Set.univ.pi P.Z :=
    Set.mem_univ_pi.mpr fun i => ht.valid i _ (v i).property
  have hd := G.estimate T (by omega) P S w (Midpoint.coeff F) f ht.count
    (by omega) ht.valid hreg v
  rw [main_eq_density] at hd
  have hdisc : 0 < G.discrete T (by omega) P S w (height t) (Midpoint.coeff F) f v := by
    linarith [(abs_le.mp hd).1,hm _ hx]
  have hpos := mul_pos hdisc (mass_positive p (prob S w)
    (fun u => prod_pos fun i _ => ht.pos i _ (u i).property) v)
  rw [← G.disintegrate T (by omega) P S w (height t) (Midpoint.coeff F) f p hpr ht.total v,
    mass_eq_sum] at hpos
  obtain ⟨y,hy,hy'⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
  refine ⟨y,(hpr y v).mp (mem_filter.mp hy).2,?_⟩
  rw [signed] at hy'
  split_ifs at hy' with hh
  · exact ⟨hh,right_ne_zero_of_mul hy'⟩
  · exact (hy' rfl).elim

include hs hp hZ hf hn hw in
theorem completion {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}
    (ht : ∀ᶠ t in atTop, Good P (S t) (w t) (Midpoint.coeff F) t 1 1 (4*N+2))
    (hreg : ∀ᶠ t : ℕ in atTop, Test P f (Real.exp (1*t))) :
    ∀ᶠ t : ℕ in atTop, ∀ T : Finset C, T.card ≤ N → ∀ v : Row (S t),
      ∃ y : Row (S t), (∀ i ∈ T, y i = v i) ∧ G.solves (S t) (Midpoint.coeff F) y ∧
        f (scaled (S t) (height t) y) ≠ 0 := by
  have hl : Tendsto (fun t : ℕ => Real.exp (-(1:ℝ)*t)) atTop (𝓝 0) := by
    simp only [neg_one_mul]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  apply eventually_all.mpr
  intro U
  by_cases hU : U.card ≤ N
  · obtain ⟨c,hc,hm⟩ := G.uniform_balanced U P f hs hp hZ hf hn hw hU
    filter_upwards [ht,hreg,hl.eventually_lt_const hc] with t ht' hr he _
    exact G.hit U P f _ _ _ ht' hU hr he hm
  exact Eventually.of_forall fun _ h => (hU h).elim

end DirectLabels.Groups
#print axioms DirectLabels.Groups.uniform_balanced
#print axioms DirectLabels.Groups.hit
#print axioms DirectLabels.Groups.completion
