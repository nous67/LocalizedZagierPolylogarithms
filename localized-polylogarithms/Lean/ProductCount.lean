import FullFrequency
import PhysicalValue
import PairRange

/-!
# Three products in a number field with prescribed factors

The error compares an actual finite sum with an explicit integral in
which one variable is eliminated by the linear equation. Both sides
are in integral-basis coordinates. The lengths can vary with the scale.
-/
noncomputable section
open NumberField Finset Real Filter MeasureTheory WeightFive.FourierCount
open scoped Classical
namespace ProductCount
open MainData GlobalSieve CenterFamily TileScales ShiftedMain ArcLaws EquationReduction
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 200000

variable (F : Type) [Field F] [NumberField F] {C : Type*} [Fintype C]
    (P : Family (Axis F) C)
    {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)


theorem positive (d : Coeff F) : 0 < (series d).re :=
  (LocalEuler.singular_series F d.ne d.ab d.ac d.bc d.two).1

def AtScale (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ)
    (d : Coeff F) (r : ℕ) (p A : ℝ) (t k l m : ℕ) : Prop :=
  ∀ {X L : ℝ} (e : Choice d (S t) X)
    (x : Test F P k (e.B ∪ e.D) L)
    (y : Test F P l (e.A ∪ e.D) L)
    (z : Test F P m (e.A ∪ e.B) L),
    0 ≤ L → L ≤ exp (A*t) → Balanced (k:=k) (l:=l) (m:=m) e r →
    2*(e.A.card + e.B.card + e.D.card) - e.A.card + 2 ≤ r → BlockSplit.Product x →
    ‖((height t ^ r) ^ Fintype.card (Axis F)) • solutions (w t) (height t) e x y z -
      PhysicalValue.main (height t) e x y z‖ ≤ exp (-p*t)

def Uniform (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ) : Prop :=
  ∀ (d : Coeff F) (r : ℕ) (p A : ℝ), 0 ≤ p → 0 ≤ A →
    ∀ᶠ t : ℕ in atTop, ∀ k l m : ℕ, AtScale F P S w d r p A t k l m

include h in
theorem fixed (hg : System F P S w) (ht : FullFrequency.Uniform F P S w)
    (d : Coeff F) (r : ℕ) {p A : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ A) (k l m : ℕ) :
    ∀ᶠ t : ℕ in atTop, AtScale F P S w d r p A t k l m := by
  by_cases hc : k+1 ≤ r ∧ 2*((r-(k+1))+(r-(l+1))+(r-(m+1)))-(r-(k+1))+2 ≤ r
  · filter_upwards [ht d k l m r p A hp ha hc.1 hc.2, PhysicalValue.uniform F P h hg.sieve d k l m]
      with t hi he X L e x y z hL hA hbal _ hx
    rw [← he e x y z hL]
    exact (hi e x y z hL hA hbal hx).2
  · filter_upwards with t X L e x y z _ _ hbal hbgt _
    obtain ⟨e₁,e₂,e₃⟩ := hbal
    omega

include h in
theorem uniform (hg : System F P S w) (ht : FullFrequency.Uniform F P S w) :
    Uniform F P S w := by
  intro d r p A hp ha
  have hfin : ∀ᶠ t : ℕ in atTop, ∀ i j v : Fin r, AtScale F P S w d r p A t i j v :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun v =>
      fixed F P h hg ht d r hp ha i j v
  filter_upwards [hfin] with t hi k l m X L e x y z hL hA hbal hbgt hx
  obtain ⟨h₁,h₂,h₃⟩ := hbal
  exact hi ⟨k,by omega⟩ ⟨l,by omega⟩ ⟨m,by omega⟩ e x y z hL hA ⟨h₁,h₂,h₃⟩ hbgt hx

theorem paired (ht : Uniform F P S w) (d : Coeff F) (N R : ℕ) (hR : 10*N/3+1 ≤ R)
    {p A : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ A) :
    ∀ᶠ t : ℕ in atTop, ∀ {k l m : ℕ} {X L : ℝ} (e : Choice d (S t) X)
      (x : Test F P k (e.B ∪ e.D) L)
      (y : Test F P l (e.A ∪ e.D) L)
      (z : Test F P m (e.A ∪ e.B) L),
      0 ≤ L → L ≤ exp (A*t) → Balanced (k:=k) (l:=l) (m:=m) e (2*R) →
      ∀ g j v : ℕ, e.A.card = 2*g → e.B.card = 2*j → e.D.card = 2*v →
      j ≤ g → v ≤ g → g+j+v ≤ 2*N → BlockSplit.Product x →
      ‖((height t ^ (2*R)) ^ Fintype.card (Axis F)) • solutions (w t) (height t) e x y z -
        PhysicalValue.main (height t) e x y z‖ ≤ exp (-p*t) := by
  filter_upwards [ht d (2*R) p A hp ha] with t hi k l m X L e x y z hL hA hbal g j v eg ej ev hj hv hs hx
  apply hi k l m e x y z hL hA hbal _ hx
  have := (ExactCenters.paired_budget hj hv hs hR).1
  omega

include h in
theorem laws [Nonempty C] :
    ∃ (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ),
      System F P S w ∧ Uniform F P S w := by
  obtain ⟨S,w,hg,ht⟩ := FullFrequency.laws F P h
  exact ⟨S,w,hg,uniform F P h hg ht⟩

end ProductCount
#print axioms ProductCount.positive
#print axioms ProductCount.fixed
#print axioms ProductCount.uniform
#print axioms ProductCount.paired
#print axioms ProductCount.laws
