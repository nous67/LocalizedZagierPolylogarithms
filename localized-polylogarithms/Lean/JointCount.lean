import JointAtom
import JointDiscrete
import JointPhysical

/-!
# All real Lipschitz tests on the joint cube

Both positive functionals are the ones from the actual triple of
products. The Bernstein degree may grow exponentially in t. A single
choice of the discrete laws works for all the indicated exponents.
-/
noncomputable section
open NumberField Finset Real Filter MeasureTheory WeightFive.FourierCount
open scoped Classical
namespace JointCount
open MainData GlobalSieve CenterFamily TileScales ShiftedMain ArcLaws EquationReduction
open JointCube PairedOne
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 200000

variable (F : Type) [Field F] [NumberField F] {C : Type*} [Fintype C]
    (P : Family (Axis F) C)
    {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)

def AtScale (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ)
    (d : Coeff F) (r : ℕ) (p q : ℝ) (t k l m : ℕ) : Prop :=
  ∀ {Q : ℝ} (e : Choice d (S t) Q)
    (x : Labels C k) (y : Labels C l) (z : Labels C m),
    Balanced (k:=k) (l:=l) (m:=m) e r →
    2*(e.A.card + e.B.card + e.D.card) - e.A.card + 2 ≤ r →
    x.avoids (e.B ∪ e.D) → y.avoids (e.A ∪ e.D) → z.avoids (e.A ∪ e.B) →
    ∀ f : C(Box (Axis F) k l m,ℝ), JointPrecision.Admissible (exp (q*t)) f →
    |JointDiscrete.count P (S t) (w t) (height t) r d e.A e.B e.D e.u x y z f -
      JointPhysical.main P (height t) d e.A e.B e.D e.u x y z f| ≤ exp (-p*t)

def Uniform (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ) : Prop :=
  ∀ (d : Coeff F) (r : ℕ) (p q : ℝ), 0 ≤ p → 0 ≤ q →
    ∀ᶠ t : ℕ in atTop, ∀ k l m : ℕ, AtScale F P S w d r p q t k l m

include h in
theorem fixed (hg : System F P S w) (ht : ProductCount.Uniform F P S w)
    (d : Coeff F) (r : ℕ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (k l m : ℕ) :
    ∀ᶠ t : ℕ in atTop, AtScale F P S w d r p q t k l m := by
  let D := Fintype.card (Dim (Axis F) k l m)
  let M := (r:ℝ)*2*Fintype.card (Axis F)
  let J := JointPrecision.requested D p q
  let A := JointPrecision.cost p q + 1
  obtain ⟨hJ,hA⟩ := JointPrecision.exponent hp hq D
  obtain ⟨B,_,hm⟩ := MainMass.uniform F P h hg.sieve d k l m
  filter_upwards [hg.sieve 0 0 le_rfl le_rfl,hm,ht d r J A hJ hA,JointPrecision.plan D M B hp hq]
    with t hs hb ha hd Q e x y z bal budget hx hy hz f hf
  obtain ⟨n,U,hn,hU,hu,hc,hj,he⟩ := hd
  have hw : ∀ i, ∀ v ∈ S t i, 0 < w t i v := fun i v hv => (hs.1.atom i v hv).1
  have hv : ∀ i, ∀ v ∈ S t i, v ≠ 0 := fun i v hi => (hs.1.valid i v hi).1
  have hne := (AllCandidates.frozen_ne d hv e.retained).2.2
  have hh : 0 < height t := exp_pos _
  let L := JointDiscrete.count P (S t) (w t) (height t) r d e.A e.B e.D e.u x y z
  let R := JointPhysical.main P (height t) d e.A e.B e.D e.u x y z
  have hr : R 1 ≤ B := by
    obtain ⟨h₁,h₂,h₃⟩ := JointAtom.counts e bal budget
    let X := ProductTests.one P (e.B ∪ e.D) x.head x.tail h₁ hx.1 hx.2
    let Y := ProductTests.one P (e.A ∪ e.D) y.head y.tail h₂ hy.1 hy.2
    let Z := ProductTests.one P (e.A ∪ e.B) z.head z.tail h₃ hz.1 hz.2
    have hval : R 1 = (PhysicalValue.main (height t) e X Y Z).re := by
      refine JointPhysical.identity P (height t) e X Y Z 1 h hh hne ?_
      intro a b c
      simp [X,Y,Z,ProductTests.one_Z]
    rw [hval]
    exact (Complex.re_le_norm _).trans (hb e X Y Z le_rfl)
  have htest (a : BernsteinCount.Grid (Dim (Axis F) k l m) n) :
      |L (BernsteinCount.atom (proj (Axis F) k l m) n a) -
       R (BernsteinCount.atom (proj (Axis F) k l m) n a)| ≤ 1/(U*((n:ℝ)+1)^D) := by
    let g := BernsteinCount.atom (proj (Axis F) k l m) n a
    obtain ⟨X,Y,Z,ex,ey,ez,hprod,hf'⟩ := JointAtom.factors P e x y z bal budget hx hy hz hc a
    have hsum := JointDiscrete.identity P (w t) (height t) r e X Y Z g hf'
    have hmain := JointPhysical.identity P (height t) e X Y Z g h hh hne hf'
    rw [ex,ey,ez] at hsum hmain
    change |L g-R g| ≤ _
    unfold L R
    rw [hsum,hmain,← Complex.sub_re]
    exact ((Complex.abs_re_le_norm _).trans
      (ha k l m e X Y Z (exp_pos _).le le_rfl bal budget hprod)).trans hj
  exact (JointPrecision.scaled (Axis F) k l m hn L R
    (JointDiscrete.positive _ _ _ _ _ _ _ _ _ _ _ _ _ hh.le hw)
    (JointPhysical.positive _ _ _ _ _ _ _ _ _ _) hU (exp_pos _) hu hr htest f hf).trans he

include h in
theorem uniform (hg : System F P S w) (ht : ProductCount.Uniform F P S w) :
    Uniform F P S w := by
  intro d r p q hp hq
  have hfin : ∀ᶠ t : ℕ in atTop, ∀ i j v : Fin r, AtScale F P S w d r p q t i j v :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun v =>
      fixed F P h hg ht d r hp hq i j v
  filter_upwards [hfin] with t hi k l m Q e x y z bal
  obtain ⟨h₁,h₂,h₃⟩ := bal
  exact hi ⟨k,by omega⟩ ⟨l,by omega⟩ ⟨m,by omega⟩ e x y z ⟨h₁,h₂,h₃⟩

include h in
theorem laws [Nonempty C] :
    ∃ (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ),
      System F P S w ∧ Uniform F P S w := by
  obtain ⟨S,w,hg,ht⟩ := ProductCount.laws F P h
  exact ⟨S,w,hg,uniform F P h hg ht⟩

end JointCount
#print axioms JointCount.fixed
#print axioms JointCount.uniform
#print axioms JointCount.laws
