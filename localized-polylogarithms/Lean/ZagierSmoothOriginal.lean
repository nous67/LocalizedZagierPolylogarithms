import ZagierSmoothLimit
import SliceMollifyLimit

/-!
# From simultaneous representatives to the original injectivity question
-/
noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount Metric
open GlobalSieve MainData DirectLabels DirectLabels.Groups DirectBox SliceShift SliceMollify
open scoped Classical Topology ContDiff
namespace FiniteANOVA
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 580
set_option maxRecDepth 3700

variable {F : Type} [Field F] [NumberField F] {k m N : ℕ}
    {P : Family (Axis F) (Fin m)} {G : Groups (Fin m) (4*N+2)}
    {e : Fin k ↪ Fin m} {h : (fixedSet e).card < 4*N+2}
    {u : FreeBox P e → ∀ i, ↥(P.Z i)} {ν : Measure (FreeBox P e)}
    (sol : Solution P (Midpoint.coeff F) G e h u ν)
    (hu : ∀ z i, u z (e i) = z i) (hf : ∀ j ∈ fixedSet e, ∀ z y, u z j = u y j)
    (hZ : P.Z = fun _ => box F) (hp : ∀ i, ∀ x ∈ interior (P.Z i), 0 < P.ρ i x)
    (hs : ∀ i, P.Z i ⊆ (P.μ i).support)
    (μ : Measure ↥(shifts G (fixedSet e) (Coord F))) [μ.IsAddHaarMeasure]
    {J : Type} [Fintype J] (b : J → (InfinitePlace F → ℂ) → ℝ)
    {C : J → Type} [∀ j, Fintype (C j)] (s : ∀ j, C j → Finset (Fin m))
    (g : ∀ j i, (Active e (s j i) → Coord F) → ℝ)
    (hl : ∀ j i, fixedSet e ⊆ s j i) (hn : ∀ j i, (s j i).card ≤ N)
    (hg : ∀ j i, ∀ K ⊆ coordOpen F (Active e (s j i)), IsCompact K → MemLp (g j i) 2 (volume.restrict K))

def LogSmall (P : Family (Axis F) (Fin m)) (e : Fin k ↪ Fin m)
    (ν : Measure (FreeBox P e)) (N : ℕ) (f : FreeBox P e → ℝ) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (s : C → Finset (Fin m))
      (g : ∀ i, (Active e (s i) → Coord F) → ℝ),
    (∀ i, fixedSet e ⊆ s i) ∧ (∀ i, (s i).card ≤ N) ∧
    (∀ i, ∀ K ⊆ coordOpen F (Active e (s i)), IsCompact K → MemLp (g i) 2 (volume.restrict K)) ∧
    (∀ᵐ z ∂ν, f z = ∑ i, g i (fun j => freeLog z j.val)) ∧
    (∀ᵐ z ∂FreeLaw P e, f z = ∑ i, g i (fun j => freeLog z j.val))

include sol hu hf hZ hp hs in
theorem Solution.zero_original (hc : ∀ j, Continuous (b j))
    (hinj : SmoothSlice P G e u b) (f : J → FreeBox P e → ℝ)
    (hr : ∀ j, LogSmall P e ν N (f j))
    (hq : ∀ᵐ z ∂ν, (∑ j, b j (G.ratio F (fill P e u z)) * f j z) = 0) :
    ∀ᵐ z ∂FreeLaw P e, ∀ j, f j z = 0 := by
  unfold LogSmall at hr
  choose D inst t a hsub hcard ha hv hw using hr
  letI : ∀ j, Fintype (D j) := inst
  have hq' : ∀ᵐ z ∂ν, (∑ j, b j (G.ratio F (fill P e u z)) *
        ∑ i, a j i (fun l => freeLog z l.val)) = 0 := by
    filter_upwards [hq,ae_all_iff.mpr hv] with z hz heq
    simpa only [heq] using hz
  let μ₀ : Measure ↥(shifts G (fixedSet e) (Coord F)) := Measure.addHaar
  let ε := fun r : ℕ => 1 / ((r:ℝ) + 1)
  have hε : ∀ r, 0 < ε r := fun r => by unfold ε; positivity
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hz := sol.zero_limit hu hf hZ hp hs μ₀ b t a hsub hcard ha hc hinj hq'
    (free_interior hZ hp) hε ht
    (fun j i => SliceMollify.free_limit hZ hp μ₀ (t j i) (hsub j i) (hcard j i) (a j i) (ha j i) hε ht)
  filter_upwards [hz,ae_all_iff.mpr hw] with z hzero heq
  exact fun j => (heq j).trans (hzero j)

end FiniteANOVA
#print axioms FiniteANOVA.Solution.zero_original
