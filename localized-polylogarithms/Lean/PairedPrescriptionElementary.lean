import PairedPrescription
import DirectCount

/-!
# Arbitrary elementary prescriptions under the exact slot inequality

Rotate the blocks and the coefficients together. The discrete
equation, including the signed test on the original labels, is unchanged.
The integral is the head integral in that order. No uniform bound on
the cardinality of the frozen set is imposed in addition to (22).
-/
noncomputable section
open Finset NumberField WeightFive.FourierCount Filter
open GlobalSieve MainData TileScales Real PairTransfer KernelAssembly
open PairedPrescription (slotBudget)
open PairedCount (rotate)
open scoped Classical
namespace DirectLabels.Groups
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 260000

variable {C : Type} [Fintype C] {r : ℕ} (G : Groups C r)
    {F : Type} [Field F] [NumberField F] (P : Family (Axis F) C)
    (S : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ) (d : Coeff F)
    {t : ℕ} {b q : ℝ}

def cycle : Groups C r where
  a := G.b
  b := G.c
  c := G.a
  ab := G.bc
  ac := G.ab.symm
  bc := G.ac.symm
  cover := by rw [union_comm _ G.a,← union_assoc,G.cover]
  ca := G.cb
  cb := G.cc
  cc := G.ca

theorem signed_cycle (H : ℝ) (f : (C → Axis F → ℝ) → ℝ) :
    G.signed S w H d f = G.cycle.signed S w H (rotate d) f := by
  have he (v : Row S) : G.solves S d v ↔ G.cycle.solves S (rotate d) v := by
    unfold solves
    dsimp only [cycle,rotate]
    rw [add_comm _ (d.a * _),← add_assoc]
  funext v
  simp only [signed,he]

theorem small_of_slots {T : Finset C} (hb : slotBudget G.a G.b G.c T r) : T.card < r := by
  have := G.sum_card T
  unfold slotBudget at hb
  omega

theorem estimate_ordered (ht : Good P S w d t b q r)
    (T : Finset C) (h : T.card < r) (hb : 2*T.card - (G.a ∩ T).card + 2 ≤ r)
    (f : (C → Axis F → ℝ) → ℝ) (hf : Test P f (exp (q*t))) (v : Row S) :
    |G.discrete T h P S w (height t) d f v - G.main T h P S (height t) d f v| ≤ exp (-b*t) := by
  unfold discrete main
  refine ht.count _ _ _ _ _ _ _ (G.ab' T) (G.ac' T) (G.bc' T) (fun i _ => (v i).property)
    ((leftOver G.a T (h.trans_eq G.ca.symm)).2.trans G.ca)
    ((leftOver G.b T (h.trans_eq G.cb.symm)).2.trans G.cb)
    ((leftOver G.c T (h.trans_eq G.cc.symm)).2.trans G.cc)
    (by rwa [G.sum_card]) (avoids _ _ _ _ _) (avoids _ _ _ _ _) (avoids _ _ _ _ _)
    _ (fun u hu => hf.1 _ (G.paste_mem T h P S _ ht.valid v u hu)) ?_
  intro u hu u' hu'
  exact (hf.2 _ (G.paste_mem T h P S _ ht.valid v u hu) _
    (G.paste_mem T h P S _ ht.valid v u' hu')).trans
      (mul_le_mul_of_nonneg_left (G.paste_dist T h _ _ _) (exp_pos _).le)

theorem marginal_ordered (ht : Good P S w d t b q r)
    (T : Finset C) (h : T.card < r) (hb : 2*T.card - (G.a ∩ T).card + 2 ≤ r)
    {A : Type*} [DecidableEq A] (p : Row S → A) (hp : Freezes p T)
    (f : (C → Axis F → ℝ) → ℝ) (hf : Test P f (exp (q*t))) (v : Row S) :
    |mass p (G.signed S w (height t) d f) (p v) / mass p (prob S w) (p v) -
      G.main T h P S (height t) d f v| ≤ exp (-b*t) := by
  have hm := mass_positive p (prob S w)
    (fun u => prod_pos fun i _ => ht.pos i _ (u i).property) v
  rw [G.disintegrate T h P S w (height t) d f p hp ht.total v,mul_div_cancel_right₀ _ hm.ne']
  exact G.estimate_ordered P S w d ht T h hb f hf v

def slotMain (T : Finset C) (h : T.card < r) (t : ℕ) (f : (C → Axis F → ℝ) → ℝ) (v : Row S) :=
  if (G.b ∩ T).card ≤ (G.a ∩ T).card ∧ (G.c ∩ T).card ≤ (G.a ∩ T).card then
    G.main T h P S (height t) d f v
  else if (G.c ∩ T).card ≤ (G.b ∩ T).card then
    G.cycle.main T h P S (height t) (rotate d) f v
  else G.cycle.cycle.main T h P S (height t) (rotate (rotate d)) f v

theorem marginal_slots (h₁ : Good P S w d t b q r)
    (h₂ : Good P S w (rotate d) t b q r)
    (h₃ : Good P S w (rotate (rotate d)) t b q r)
    (T : Finset C) (hT : slotBudget G.a G.b G.c T r)
    {A : Type*} [DecidableEq A] (p : Row S → A) (hp : Freezes p T)
    (f : (C → Axis F → ℝ) → ℝ) (hf : Test P f (exp (q*t))) (v : Row S) :
    |mass p (G.signed S w (height t) d f) (p v) / mass p (prob S w) (p v) -
      G.slotMain P S d T (G.small_of_slots hT) t f v| ≤ exp (-b*t) := by
  have h := G.small_of_slots hT
  unfold slotBudget at hT
  unfold slotMain
  split_ifs with ha hb
  · exact G.marginal_ordered P S w d h₁ T h (by omega) p hp f hf v
  · rw [G.signed_cycle S w d]
    exact G.cycle.marginal_ordered P S w _ h₂ T h (by dsimp only [cycle]; omega) p hp f hf v
  · rw [G.signed_cycle S w d,G.cycle.signed_cycle S w (rotate d)]
    exact G.cycle.cycle.marginal_ordered P S w _ h₃ T h
      (by dsimp only [cycle]; omega) p hp f hf v

theorem projected_slots (h₁ : Good P S w d t b q r)
    (h₂ : Good P S w (rotate d) t b q r)
    (h₃ : Good P S w (rotate (rotate d)) t b q r)
    (T : Finset C) (hT : slotBudget G.a G.b G.c T r)
    {A : Type*} [DecidableEq A] (p : Row S → A) (hp : Freezes p T)
    (f : (C → Axis F → ℝ) → ℝ) (hf : Test P f (exp (q*t)))
    (R : A → ℝ) (hR : ∀ v, R (p v) = G.slotMain P S d T (G.small_of_slots hT) t f v) (a : A) :
    |mass p (G.signed S w (height t) d f) a - R a * mass p (prob S w) a| ≤
      exp (-b*t) * mass p (prob S w) a := by
  by_cases h : ∃ v, p v = a
  · obtain ⟨v,rfl⟩ := h
    have hm := mass_positive p (prob S w)
      (fun u => prod_pos fun i _ => h₁.pos i _ (u i).property) v
    have hh := G.marginal_slots P S w d h₁ h₂ h₃ T hT p hp f hf v
    rw [div_sub' hm.ne',mul_comm (mass p (prob S w) (p v)),abs_div,abs_of_pos hm,div_le_iff₀ hm] at hh
    rwa [hR]
  · push Not at h
    simp [mass,h]

end DirectLabels.Groups

#print axioms DirectLabels.Groups.signed_cycle
#print axioms DirectLabels.Groups.small_of_slots
#print axioms DirectLabels.Groups.estimate_ordered
#print axioms DirectLabels.Groups.marginal_ordered
#print axioms DirectLabels.Groups.marginal_slots
#print axioms DirectLabels.Groups.projected_slots
