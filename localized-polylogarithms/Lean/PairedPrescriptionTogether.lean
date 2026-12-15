import PairedPrescriptionDensity
import PairedUniform

/-!
# Uniform elementary and paired estimates for one choice of laws

The elementary estimate uses every set satisfying (22). We normalize
the signed measure on the original equation by the exact product mass
of the prescribed coordinates. The reference is the mixed-space limit
times the same positive arithmetic coefficient as in the paired case.
Both estimates are for bounded Lipschitz tests.
-/
noncomputable section
open Finset NumberField WeightFive.FourierCount Filter MeasureTheory Real
open GlobalSieve MainData TileScales PairTransfer KernelAssembly
open PairedPrescription (slotBudget)
open PairedCount (rotate)
open PairedDensity (kappa)
open scoped Classical Topology
namespace DirectLabels.Groups
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 780
set_option maxRecDepth 3800

variable {C : Type} [Fintype C] {r : ℕ} (G : Groups C r)
    {F : Type} [Field F] [NumberField F] (P : Family (Axis F) C)
    (S : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ) (d : Coeff F)
    (hP : ∀ i : C, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)

theorem capacity (M : ℕ) :
    (∀ T : Finset C, T.card ≤ M → slotBudget G.a G.b G.c T r) ↔ 5*M/3+2 ≤ r :=
  PairedPrescription.elementary_budget (A:=G.a) (B:=G.b) (D:=G.c)
    ⟨G.ab,G.ac,G.bc,G.cover,G.ca,G.cb,G.cc⟩ M

omit [Fintype C] [NumberField F] in
def restrictTo (T : Finset C) (v : Row S) : ∀ i : ↥T, ↥(S i) := fun i => v i

omit [Fintype C] [NumberField F] in
theorem restrict_freezes (T : Finset C) : Freezes (restrictTo S T) T := by
  intro u v
  exact ⟨fun he i hi => congrFun he ⟨i,hi⟩,fun he => funext fun i => he i i.property⟩

omit [Fintype C] [NumberField F] in
theorem restrict_surj (ht : ∀ i, ∑ a ∈ S i, w i a = 1) (T : Finset C) :
    Function.Surjective (restrictTo S T) := by
  have hs (i : C) : (S i).Nonempty := by
    apply nonempty_of_ne_empty
    intro he
    have hh := ht i
    rw [he,sum_empty] at hh
    exact zero_ne_one hh
  intro a
  refine ⟨fun i => if hi : i ∈ T then a ⟨i,hi⟩ else ⟨_,(hs i).choose_spec⟩,?_⟩
  funext i
  simp [restrictTo,i.property]

def ElementaryAt (r t : ℕ) (b q : ℝ) : Prop :=
  ∀ (G : Groups C r) (T : Finset C), slotBudget G.a G.b G.c T r →
    ∀ a : (∀ i : ↥T, ↥(S i)),
      (∃ v : Row S, restrictTo S T v = a) ∧
      0 < mass (restrictTo S T) (prob S w) a ∧
      ∀ v : Row S, restrictTo S T v = a →
      mass (restrictTo S T) (prob S w) a = ∏ i ∈ T, w i (v i).val ∧
      ∀ f : (C → Axis F → ℝ) → ℝ, Test P f (exp (q*t)) →
        let x := scaled S (height t) v
        Tendsto (G.physicalAverage P d T f x) (𝓝[>] (0:ℝ)) (𝓝 (G.physicalDensity P d T f x)) ∧
        |mass (restrictTo S T) (G.signed S w (height t) d f) a /
          mass (restrictTo S T) (prob S w) a - kappa d * G.physicalDensity P d T f x| ≤ exp (-b*t)

include hP in
theorem elementary_at {t : ℕ} {b q : ℝ}
    (h₁ : Good P S w d t b q r)
    (h₂ : Good P S w (rotate d) t b q r)
    (h₃ : Good P S w (rotate (rotate d)) t b q r) :
    ElementaryAt P S w d r t b q := by
  intro G T hT a
  obtain ⟨u,rfl⟩ := restrict_surj S w h₁.total T a
  refine ⟨⟨u,rfl⟩,mass_positive _ _ (fun y => prod_pos fun i _ =>
    h₁.pos i _ (y i).property) u,?_⟩
  intro v hv
  rw [← hv]
  have hn (i : C) : ∑ a : ↥(S i), w i a.val = 1 := by rw [sum_coe_sort,h₁.total]
  exact ⟨raw_cylinder (restrictTo S T) T (restrict_freezes S T) (fun i a => w i a.val) hn v,
    fun f hf => G.physical_slots P S w d T f hP h₁ h₂ h₃ hT _ (restrict_freezes S T) hf v⟩

variable {U : ℕ → C → Finset (𝓞 F)} {u : ℕ → C → 𝓞 F → ℝ}

def ElementaryUniform (U : ℕ → C → Finset (𝓞 F)) (u : ℕ → C → 𝓞 F → ℝ) : Prop :=
  ∀ (J : Finset (Coeff F)) (r : ℕ) (b q : ℝ), 0 ≤ b → 0 ≤ q →
    ∀ᶠ t : ℕ in atTop, ∀ d ∈ J, ElementaryAt P (U t) (u t) d r t b q

include hP in
theorem elementary_uniform (hg : ArcLaws.System F P U u)
    (hu : JointRaw.Uniform F P U u) : ElementaryUniform P U u := by
  intro J r b q hb hq
  refine (eventually_all_finset J).mpr fun d _ => ?_
  filter_upwards [hg.sieve 0 0 le_rfl le_rfl,hu d r b q hb hq,hu (rotate d) r b q hb hq,
    hu (rotate (rotate d)) r b q hb hq] with t hs h₁ h₂ h₃
  have good (e : Coeff F) (he : JointRaw.Estimate F P (U t) (u t) e r t b q) :
      Good P (U t) (u t) e t b q r :=
    ⟨hs.1.total,fun i a ha => (hs.1.atom i a ha).1,fun i a ha => (hs.1.valid i a ha).2.2,he⟩
  exact elementary_at P _ _ d hP (good _ h₁) (good _ h₂) (good _ h₃)

include hP in
theorem simultaneous_laws [Nonempty C] :
    ∃ (U : ℕ → C → Finset (𝓞 F)) (u : ℕ → C → 𝓞 F → ℝ),
      ArcLaws.System F P U u ∧
      (∀ i : C, Tendsto (fun t => PairWeak.law (U t i) (u t i) (PairWeak.scale (height t))) atTop
        (𝓝 (⟨P.μ i,P.prob i⟩ : ProbabilityMeasure (FreePairs.Vec F)))) ∧
      ElementaryUniform P U u ∧ PairedDensity.Uniform P U u := by
  obtain ⟨U,u,hg,hr,hu⟩ := PairedCount.laws P hP
  refine ⟨U,u,hg,PairWeak.elementary P hg,elementary_uniform P hP hg hr,?_⟩
  intro d N R hR r q hb hq
  filter_upwards [hg.sieve 0 0 le_rfl le_rfl,PairedCount.marginals P d hg hu hR hb hq]
    with t hs hm
  exact PairedDensity.compare_at P (hR:=hR) hP hs.1.total
    (fun i x hx => ⟨(hs.1.valid i x hx).1,(hs.1.valid i x hx).2.2⟩) d hm

end DirectLabels.Groups

#print axioms DirectLabels.Groups.capacity
#print axioms DirectLabels.Groups.restrict_freezes
#print axioms DirectLabels.Groups.restrict_surj
#print axioms DirectLabels.Groups.elementary_at
#print axioms DirectLabels.Groups.elementary_uniform
#print axioms DirectLabels.Groups.simultaneous_laws
