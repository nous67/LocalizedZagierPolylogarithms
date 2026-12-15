import PairedPrescriptionElementary
import PairedKappa
import DirectRatioDeltaFinal

/-!
# The elementary slot estimate in physical coordinates

The comparison uses the original product distribution, with Dirac
masses in exactly the prescribed slots. Rotating the three groups
does not change this distribution, the equation or the Euler product.
The physical density divides by ordinary mixed-space volume.
-/
noncomputable section
open Finset NumberField WeightFive.FourierCount Filter MeasureTheory Metric
open GlobalSieve MainData TileScales Real PairTransfer KernelAssembly
open PairedPrescription (slotBudget)
open PairedCount (rotate)
open PairedDensity (window kappa)
open scoped Classical Topology
namespace DirectLabels.Groups
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 780
set_option maxRecDepth 3800

variable {C : Type} [Fintype C] {r : ℕ} (G : Groups C r)
    {F : Type} [Field F] [NumberField F] (P : Family (Axis F) C)
    (S : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ) (d : Coeff F)
    (T : Finset C) (h : T.card < r) (f : (C → Axis F → ℝ) → ℝ)
    (hP : ∀ i : C, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
    (hf : ContinuousOn f (Set.univ.pi P.Z))

theorem fullBall_cycle (ν : Measure (C → FreePairs.Vec F)) :
    G.cycle.fullBall (rotate d) f ν = G.fullBall d f ν := by
  have he : G.cycle.fullEquation (rotate d) = G.fullEquation d :=
    funext (PairedDensity.total_rotate d G.a G.b G.c)
  funext ε
  simp only [fullBall,he,PairedDensity.series_rotate]

include hP hf in
theorem density_cycle (x : C → FreePairs.Vec F) (hx : x ∈ Set.univ.pi P.Z) :
    G.cycle.density T h P (rotate d) f x = G.density T h P d f x := by
  have hl := G.cycle.frozenBall_limit T h P (rotate d) f hP hf x hx
  rw [G.fullBall_cycle d f] at hl
  exact tendsto_nhds_unique hl (G.frozenBall_limit T h P d f hP hf x hx)

include hP hf in
theorem slotMain_eq_density (t : ℕ) (v : Row S) (hv : scaled S (height t) v ∈ Set.univ.pi P.Z) :
    G.slotMain P S d T h t f v = G.density T h P d f (scaled S (height t) v) := by
  unfold slotMain
  split_ifs <;> rw [main_eq_density]
  · exact G.density_cycle P d T h f hP hf _ hv
  · rw [G.cycle.density_cycle P (rotate d) T h f hP hf _ hv,G.density_cycle P d T h f hP hf _ hv]

def physicalAverage (x : C → FreePairs.Vec F) (ε : ℝ) : ℝ :=
  (∫ z in {z | PairedDensity.equation d G.a G.b G.c z ∈ window F ε}, f z
    ∂frozenLaw T P x) / volume.real (window F ε)

def physicalDensity (x : C → FreePairs.Vec F) : ℝ :=
  limUnder (𝓝[>] (0:ℝ)) (G.physicalAverage P d T f x)

theorem fullBall_normalize (x : C → FreePairs.Vec F) (ε : ℝ) :
    G.fullBall d f (frozenLaw T P x) ε = kappa d * G.physicalAverage P d T f x ε := by
  have hw : volume.real (window F ε) =
      ChartVolume.c F * volume.real (ball (0:HeadGeometry.E F) ε) := by
    rw [ChartVolume.covolume]
    exact PairedVolume.ball F ε
  have he : {z | PairedDensity.equation d G.a G.b G.c z ∈ window F ε} =
      {z | G.fullEquation d z ∈ ball 0 ε} :=
    Set.ext fun z => PairedDensity.mem_window d G.a G.b G.c z ε
  rw [physicalAverage,he,hw,fullBall,kappa,div_eq_mul_inv,div_eq_mul_inv,mul_inv]
  have hc := (ChartVolume.pos F).ne'
  field_simp

include hP hf in
theorem physicalDensity_limit (x : C → FreePairs.Vec F) (hx : x ∈ Set.univ.pi P.Z) :
    Tendsto (G.physicalAverage P d T f x) (𝓝[>] (0:ℝ)) (𝓝 (G.physicalDensity P d T f x)) ∧
    G.density T h P d f x = kappa d * G.physicalDensity P d T f x := by
  have hk := (PairedDensity.kappa_pos d).ne'
  have he : (fun ε => G.fullBall d f (frozenLaw T P x) ε / kappa d) =
      G.physicalAverage P d T f x := by
    funext ε
    rw [fullBall_normalize,mul_div_cancel_left₀ _ hk]
  have hl := (G.frozenBall_limit T h P d f hP hf x hx).div_const (kappa d)
  rw [he] at hl
  unfold physicalDensity
  rw [hl.limUnder_eq]
  exact ⟨hl,(mul_div_cancel₀ _ hk).symm⟩

theorem test_continuous {M : ℝ} (ht : Test P f M) : ContinuousOn f (Set.univ.pi P.Z) := by
  refine (LipschitzOnWith.of_dist_le_mul (K := M.toNNReal) ?_).continuousOn
  intro x hx y hy
  rw [Real.dist_eq]
  exact (ht.2 x (Set.mem_univ_pi.mp hx) y (Set.mem_univ_pi.mp hy)).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal M) dist_nonneg)

include hP in
theorem physical_slots {t : ℕ} {b q : ℝ}
    (h₁ : Good P S w d t b q r)
    (h₂ : Good P S w (rotate d) t b q r)
    (h₃ : Good P S w (rotate (rotate d)) t b q r)
    (hT : slotBudget G.a G.b G.c T r)
    {A : Type*} [DecidableEq A] (p : Row S → A) (hp : Freezes p T)
    (ht : Test P f (exp (q*t))) (v : Row S) :
    let x := scaled S (height t) v
    Tendsto (G.physicalAverage P d T f x) (𝓝[>] (0:ℝ)) (𝓝 (G.physicalDensity P d T f x)) ∧
    |mass p (G.signed S w (height t) d f) (p v) / mass p (prob S w) (p v) -
      kappa d * G.physicalDensity P d T f x| ≤ exp (-b*t) := by
  have hv : scaled S (height t) v ∈ Set.univ.pi P.Z :=
    Set.mem_univ_pi.mpr fun i => h₁.valid i _ (v i).property
  have hc := test_continuous P f ht
  obtain ⟨hl,he⟩ := G.physicalDensity_limit P d T (G.small_of_slots hT) f hP hc _ hv
  have hh := G.marginal_slots P S w d h₁ h₂ h₃ T hT p hp f ht v
  rw [G.slotMain_eq_density P S d T (G.small_of_slots hT) f hP hc t v hv,he] at hh
  exact ⟨hl,hh⟩

end DirectLabels.Groups

#print axioms DirectLabels.Groups.fullBall_cycle
#print axioms DirectLabels.Groups.density_cycle
#print axioms DirectLabels.Groups.slotMain_eq_density
#print axioms DirectLabels.Groups.fullBall_normalize
#print axioms DirectLabels.Groups.physicalDensity_limit
#print axioms DirectLabels.Groups.physical_slots
