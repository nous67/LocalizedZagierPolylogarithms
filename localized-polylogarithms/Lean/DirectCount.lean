import DirectMarginal
import Midpoint
import FiniteANOVATransfer

/-!
# Simultaneous bounds for all projections onto at most 2N coordinates

The signed numerator is taken on the original product space. Its map
to a code for a frozen subtuple can use any finite encoding. A code with
no preimage is allowed, and no lower bound on atom masses occurs.
-/
noncomputable section
open Finset NumberField WeightFive.FourierCount MeasureTheory Filter
open GlobalSieve MainData TileScales Real PairTransfer KernelAssembly
open scoped Classical
namespace DirectLabels.Groups
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000

variable {C : Type} [Fintype C] {r : ℕ} (G : Groups C r)
    {F : Type} [Field F] [NumberField F] (P : Family (Axis F) C)
    (S : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ) (d : Coeff F)
    (t : ℕ) (b q : ℝ)

structure Good (r : ℕ) : Prop where
  total : ∀ i, ∑ a ∈ S i, w i a = 1
  pos : ∀ i, ∀ a ∈ S i, 0 < w i a
  valid : ∀ i, ∀ a ∈ S i, AmbientTile.scaled (RingOfIntegers.basis F) (height t) a ∈ P.Z i
  count : JointRaw.Estimate F P S w d r t b q

theorem projected (ht : Good P S w d t b q r) (T : Finset C) (hT : 2*T.card+2 ≤ r)
    {A : Type*} [DecidableEq A] (p : Row S → A) (hp : Freezes p T)
    (f : (C → Axis F → ℝ) → ℝ) (hf : Test P f (exp (q*t)))
    (R : A → ℝ) (hR : ∀ v, R (p v) = G.main T (by omega) P S (height t) d f v) (a : A) :
    |mass p (G.signed S w (height t) d f) a - R a * mass p (prob S w) a| ≤
      exp (-b*t) * mass p (prob S w) a := by
  by_cases h : ∃ v, p v = a
  · obtain ⟨v,rfl⟩ := h
    have h' : T.card < r := by omega
    have hm := mass_positive p (prob S w)
      (fun u => prod_pos fun i _ => ht.pos i _ (u i).property) v
    rw [G.disintegrate T h' P S w (height t) d f p hp ht.total v, hR,
      ← sub_mul,abs_mul,abs_of_pos hm]
    exact mul_le_mul_of_nonneg_right
      (G.estimate T h' P S w d f ht.count hT ht.valid hf v) hm.le
  · push Not at h
    simp [mass,h]

theorem laws [Nonempty C]
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0) :
    ∃ (U : ℕ → C → Finset (𝓞 F)) (a : ℕ → C → 𝓞 F → ℝ),
      ArcLaws.System F P U a ∧ ∀ (d : Coeff F) (r : ℕ) (b q : ℝ), 0 ≤ b → 0 ≤ q →
      ∀ᶠ t : ℕ in atTop, Good P (U t) (a t) d t b q r := by
  obtain ⟨U,a,hg,ht⟩ := JointRaw.laws F P h
  refine ⟨U,a,hg,?_⟩
  intro e k i j hi hj
  filter_upwards [hg.sieve 0 0 le_rfl le_rfl,ht e k i j hi hj] with n hn hc
  exact ⟨hn.1.total,fun l x hx => (hn.1.atom l x hx).1,
    fun l x hx => (hn.1.valid l x hx).2.2,hc⟩

abbrev Idx (J C : Type) (N : ℕ) := J × FiniteANOVA.Supports C N
variable [DecidableEq C]

omit [Fintype C] in
theorem budget {J : Type} {N : ℕ} (i j : Idx J C N) :
    2 * (i.2.val ∪ j.2.val).card + 2 ≤ 4*N+2 := by
  have := card_union_le i.2.val j.2.val
  have := i.2.property
  have := j.2.property
  omega

variable {N : ℕ} {X Z J A : Type} [Fintype J] [Fintype A] [DecidableEq A]
    [MeasurableSpace (Row S)] [MeasurableSingletonClass (Row S)]
    [MeasurableSpace Z] {μ : Measure Z} {proj : X → Row S} {tests : X → J → ℝ}

structure Match (G : Groups C (4*N+2))
    (D : Data (SymbolRows.small (fun i => ↥(S i)) N) proj tests (FiniteANOVA.Supports C N) A μ)
    (f : J → J → (C → Axis F → ℝ) → ℝ) : Prop where
  raw : D.m = prob S w
  error : exp (-b*t) ≤ D.e
  freeze : ∀ i j, Freezes (D.p i j) (i.2.val ∪ j.2.val)
  reg : ∀ i j, Test P (f i j) (exp (q*t))
  event : ∀ i j, D.signed i j = G.signed S w (height t) d (f i.1 j.1)
  reference : ∀ i j v, D.R i j (D.p i j v) =
      G.main (i.2.val ∪ j.2.val) (by have := budget i j; omega)
        P S (height t) d (f i.1 j.1) v

variable {P S w d t b q}
    {G' : Groups C (4*N+2)}
    {D : Data (SymbolRows.small (fun i => ↥(S i)) N) proj tests (FiniteANOVA.Supports C N) A μ}
    {f : J → J → (C → Axis F → ℝ) → ℝ}

omit [MeasurableSingletonClass (Row S)] in
theorem Match.count (m : Match P S w d t b q G' D f)
    (ht : Good P S w d t b q (4*N+2)) : D.Count := by
  intro i j a
  have h := G'.projected P S w d t b q ht _ (budget i j) _ (m.freeze i j)
    _ (m.reg i.1 j.1) _ (m.reference i j) a
  rw [← m.raw,← m.event i j] at h
  have hadd : 0 ≤ mass (D.p i j) D.m a := by
    rw [mass_eq_sum]
    exact sum_nonneg fun y _ => (D.positive y).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right m.error hadd)
  convert h using 1 <;> congr!

theorem Match.restrict [IsFiniteMeasure μ] (m : Match P S w d t b q G' D f)
    (ht : Good P S w d t b q (4*N+2)) :
    RestrictionRank.Restriction (SymbolRows.small (fun i => ↥(S i)) N) proj tests :=
  D.restrict (m.count ht)

end DirectLabels.Groups
#print axioms DirectLabels.Groups.projected
#print axioms DirectLabels.Groups.laws
#print axioms DirectLabels.Groups.Match.count
#print axioms DirectLabels.Groups.Match.restrict
