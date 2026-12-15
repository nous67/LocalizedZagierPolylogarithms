import DirectBoxPositive
import DirectBoxWitness
import DirectBoxBalance

/-!
# Interior detection for the midpoint kernel

For a nonnegative test the vanishing of the conditional kernel forces
the test to vanish at every solution whose free coordinates are interior.
For the common log cube the constant-test marginal is bounded below
uniformly, including when the prescribed coordinates are on the boundary.
-/
noncomputable section
open NumberField Finset MeasureTheory Filter WeightFive.FourierCount
open NumberField.mixedEmbedding (mixedSpace normAtPlace)
open GlobalSieve MainData JointPhysical HeadGeometry
open scoped Classical
namespace DirectLabels.Groups
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000

variable {C : Type} [Fintype C] {r : ℕ} (G : Groups C r) (T : Finset C)
  (h : T.card < r)
  {F : Type} [Field F] [NumberField F] (P : Family (Axis F) C)
  (f : (C → Vec F) → ℝ)
  (hP : ∀ i : C, ∀ y ∈ P.Z i, ∀ ν, normAtPlace ν (TileApprox.chart F y) ≠ 0)
  (hs : ∀ i, P.Z i ⊆ (P.μ i).support)
  (hp : ∀ i, ∀ x ∈ interior (P.Z i), 0 < P.ρ i x)
  (hf : ContinuousOn f (Set.univ.pi P.Z)) (hn : ∀ z, 0 ≤ f z)

include hP hs hp hf hn in
theorem density_positive {x y : C → Vec F} (hx : x ∈ Set.univ.pi P.Z)
    (he : ∀ i ∈ T, y i = x i) (hy : ∀ i ∉ T, y i ∈ interior (P.Z i))
    (heq : G.fullEquation (Midpoint.coeff F) y = 0) (hw : 0 < f y) :
    0 < G.density T h P (Midpoint.coeff F) f x := by
  obtain ⟨h₁,h₂⟩ := G.recover_interior T h P y hy
  have h₃ := G.recover_solved T h P _ hP hx he hy heq
  refine G.density_of_witness T h P f hP hs hp hf hn hx _ h₁ ?_ ?_
  · rwa [h₃]
  · rwa [h₃,G.recover_eq T h he]

include hP hs hp hf hn in
theorem detect_interior {x y : C → Vec F} (hx : x ∈ Set.univ.pi P.Z)
    (he : ∀ i ∈ T, y i = x i) (hy : ∀ i ∉ T, y i ∈ interior (P.Z i))
    (heq : G.fullEquation (Midpoint.coeff F) y = 0)
    (hz : G.density T h P (Midpoint.coeff F) f x = 0) : f y = 0 := by
  by_contra hne
  exact (G.density_positive T h P f hP hs hp hf hn hx he hy heq
    (lt_of_le_of_ne (hn _) (Ne.symm hne))).ne' hz

theorem balanced (x : C → Vec F)
    (ha : (∏ i ∈ G.a, TileApprox.chart F (x i)) = 1)
    (hb : (∏ i ∈ G.b, TileApprox.chart F (x i)) = 1)
    (hc : (∏ i ∈ G.c, TileApprox.chart F (x i)) = 1) :
    G.fullEquation (Midpoint.coeff F) x = 0 := by
  rw [fullEquation,ha,hb,hc]
  simp only [Midpoint.coeff,RealShift.embed,map_one,map_neg,map_ofNat,mul_one,one_add_one_eq_two,add_neg_cancel,map_zero]

variable {N : ℕ} (B : Groups C (4*N+2))
    (hZ : P.Z = fun _ => DirectBox.box F)

include hs hp hf hn hZ in
theorem positive_balanced
    (hw : ∀ y : C → Vec F, (∏ i ∈ B.a, TileApprox.chart F (y i)) = 1 →
      (∏ i ∈ B.b, TileApprox.chart F (y i)) = 1 →
      (∏ i ∈ B.c, TileApprox.chart F (y i)) = 1 → 0 < f y)
    (x : C → Vec F) (hx : x ∈ Set.univ.pi P.Z) (hT : T.card ≤ N) :
    0 < B.density T (by clear * - hT; omega) P (Midpoint.coeff F) f x := by
  have hu : ∀ i, ∀ z ∈ P.Z i, ∀ ν, normAtPlace ν (TileApprox.chart F z) ≠ 0 := by
    rw [hZ]
    exact fun _ => DirectBox.unit F
  obtain ⟨y,he,hy,ha,hb,hc⟩ := DirectBox.midpoint F T B hT x (fun i _ =>
    by rw [hZ] at hx; exact Set.mem_univ_pi.mp hx i)
  exact B.density_positive T (by clear * - hT; omega) P f hu hs hp hf hn hx he
    (by rw [hZ]; exact hy) (B.balanced _ ha hb hc) (hw y ha hb hc)

include hs hp hZ in
theorem lower_mass (hT : T.card ≤ N) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Set.univ.pi P.Z, c ≤ B.density T (by clear * - hT; omega) P (Midpoint.coeff F)
      (fun _ => 1) x := by
  have hu : ∀ i, ∀ z ∈ P.Z i, ∀ ν, normAtPlace ν (TileApprox.chart F z) ≠ 0 := by
    rw [hZ]
    exact fun _ => DirectBox.unit F
  have he : (Set.univ.pi P.Z).Nonempty := by
    rw [hZ]
    exact ⟨fun _ => DirectBox.localChart F 0,Set.mem_univ_pi.mpr fun _ =>
      interior_subset (DirectBox.center F)⟩
  have hd := B.density_continuous T (by clear * - hT; omega) P (Midpoint.coeff F) (fun _ => 1) hu continuousOn_const
  obtain ⟨x,hx,hmin⟩ := (isCompact_univ_pi P.compact).exists_isMinOn he hd
  refine ⟨_,?_,fun _ hy => hmin hy⟩
  exact B.positive_balanced T P _ hs hp continuousOn_const (fun _ => zero_le_one) hZ
    (fun _ _ _ _ => zero_lt_one) x hx hT

end DirectLabels.Groups
#print axioms DirectLabels.Groups.detect_interior
#print axioms DirectLabels.Groups.positive_balanced
#print axioms DirectLabels.Groups.lower_mass
