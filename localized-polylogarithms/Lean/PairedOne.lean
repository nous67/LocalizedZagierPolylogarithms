import ProductCount
import ProductTests
import AllCandidates

/-!
# Paired prescriptions with the constant test

The counting statement below needs only the sampled values and their
labels. It sums the actual product probabilities on the equation and
compares with the integral of the three original head densities. The
constructor of the candidate list and all three test witnesses remain
internal to the proof.
-/
noncomputable section
open NumberField Finset Filter Real MeasureTheory WeightFive.FourierCount
open scoped Classical
namespace PairedOne
open GlobalSieve MainData CenterFamily TileScales GluingScreen
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 200000

structure Labels (C : Type*) (k : ℕ) where
  head : C
  tail : Fin k → C

variable {C : Type*} {k l m : ℕ}

def Labels.avoids (x : Labels C k) (T : Finset C) : Prop :=
  x.head ∉ T ∧ ∀ r, x.tail r ∉ T

variable {F : Type} [Field F] [NumberField F] [Fintype C]

/-- Use the common tail alphabet, assigning zero to tuples outside
the prescribed support of any one coordinate. -/
def block (S : C → Finset (𝓞 F)) (x : Labels C k) : ArcTest.Block S k where
  i := x.head
  j := x.tail
  Z p := if ∀ r, (p.2 r).val ∈ S (x.tail r) then 1 else 0

def count (S : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ) (d : Coeff F)
    (A B D : Finset C) (u : C → 𝓞 F) (x : Labels C k) (y : Labels C l)
    (z : Labels C m) : ℂ :=
  let a := block S x
  let b := block S y
  let c := block S z
  ∑ i, ∑ j, ∑ h,
    if TorusSum.frequency a (freeze d.a A u) i + TorusSum.frequency b (freeze d.b B u) j +
       TorusSum.frequency c (freeze d.c D u) h = 0
    then TorusSum.coefficient a w i * TorusSum.coefficient b w j * TorusSum.coefficient c w h
    else 0

/-- The continuous term involves the original densities on their
Euclidean head coordinates and product probability laws on the tails. -/
def main (P : Family (Axis F) C) (H : ℝ) (d : Coeff F)
    (A B D : Finset C) (u : C → 𝓞 F) (x : Labels C k) (y : Labels C l)
    (z : Labels C m) : ℂ :=
  (∫ p, ∫ q, ∫ r, SliceValue.physical
    (SliceValue.multiplier H A.card (freeze d.a A u) p)
    (SliceValue.multiplier H B.card (freeze d.b B u) q)
    (SliceValue.multiplier H D.card (freeze d.c D u) r)
    (fun a => (P.ρ x.head (WithLp.ofLp a) : ℂ))
    (fun b => (P.ρ y.head (WithLp.ofLp b) : ℂ))
    (fun c => (P.ρ z.head (WithLp.ofLp c) : ℂ))
    ∂Measure.pi (fun i => P.μ (z.tail i))
    ∂Measure.pi (fun i => P.μ (y.tail i))
    ∂Measure.pi (fun i => P.μ (x.tail i))) * series d

variable (P : Family (Axis F) C)

private theorem draw_one (S : C → Finset (𝓞 F)) (H : ℝ) (T : Finset C)
    (x : Labels C k) (ht : T.card ≤ k) (hx : x.avoids T) :
    draw S H (ProductTests.one P T x.head x.tail ht hx.1 hx.2) = block S x := by
  unfold draw BlockIntegral.block block
  apply congrArg (ArcTest.Block.mk x.head x.tail)
  funext p
  simp only [ProductTests.one_Z]
  rfl

private theorem density_one (T : Finset C) (x : Labels C k)
    (ht : T.card ≤ k) (hx : x.avoids T) (u : Fin k → Axis F → ℝ) :
    HeadTransform.density (ProductTests.one P T x.head x.tail ht hx.1 hx.2) u =
      fun v => (P.ρ x.head (WithLp.ofLp v) : ℂ) := by
  funext v
  rw [HeadTransform.density,WeightedDensity.value,ProductTests.one_Z,mul_one]
  rfl

/-- Number of tail labels after distinguishing one free head. -/
def tail (R g : ℕ) := 2*R-2*g-1

def Estimate (S : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ)
    (d : Coeff F) (N R t : ℕ) (p : ℝ) : Prop :=
  ∀ (g j v : ℕ), j ≤ g → v ≤ g → g+j+v ≤ 2*N →
    ∀ (A B D : Finset C) (u : C → 𝓞 F),
      A.card = 2*g → B.card = 2*j → D.card = 2*v →
      Disjoint A B → Disjoint A D → Disjoint B D →
      (∀ i ∈ A ∪ B ∪ D, u i ∈ S i) →
    ∀ (x : Labels C (tail R g)) (y : Labels C (tail R j)) (z : Labels C (tail R v)),
      x.avoids (B ∪ D) → y.avoids (A ∪ D) → z.avoids (A ∪ B) →
      ‖((height t ^ (2*R)) ^ Fintype.card (Axis F)) • count S w d A B D u x y z -
        main P (height t) d A B D u x y z‖ ≤ exp (-p*t)

variable (F : Type) [Field F] [NumberField F] (P : Family (Axis F) C)
  {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}

theorem paired (hg : ArcLaws.System F P S w) (ht : ProductCount.Uniform F P S w)
    (d : Coeff F) (N R : ℕ) (hR : 10*N/3+1 ≤ R) {p : ℝ} (hp : 0 ≤ p) :
    ∀ᶠ t : ℕ in atTop, Estimate P (S t) (w t) d N R t p := by
  filter_upwards [hg.sieve 0 0 le_rfl le_rfl,
    ProductCount.paired F P ht d N R hR hp (show (0:ℝ) ≤ 0 from le_rfl)] with t hS h
  intro g j v hj hv hs A B D u eg ej ev hab had hbd hu x y z hx hy hz
  have bound := (ExactCenters.paired_budget hj hv hs hR).1
  have h₁ : (B ∪ D).card ≤ tail R g := by
    unfold tail
    exact (card_union_le _ _).trans (by omega)
  have h₂ : (A ∪ D).card ≤ tail R j := by
    unfold tail
    exact (card_union_le _ _).trans (by omega)
  have h₃ : (A ∪ B).card ≤ tail R v := by
    unfold tail
    exact (card_union_le _ _).trans (by omega)
  have hne : ∀ i, ∀ a ∈ S t i, a ≠ 0 := fun i a ha => (hS.1.valid i a ha).1
  let e := AllCandidates.full d hne (show (0:ℝ) < 1 from zero_lt_one) hab had hbd hu
  let X := ProductTests.one P (B ∪ D) x.head x.tail h₁ hx.1 hx.2
  let Y := ProductTests.one P (A ∪ D) y.head y.tail h₂ hy.1 hy.2
  let Z := ProductTests.one P (A ∪ B) z.head z.tail h₃ hz.1 hz.2
  have bal : ShiftedMain.Balanced (k := tail R g) (l := tail R j) (m := tail R v) e (2*R) := by
    change A.card + tail R g + 1 = 2*R ∧ B.card + tail R j + 1 = 2*R ∧
      D.card + tail R v + 1 = 2*R
    unfold tail
    omega
  have he := h e X Y Z le_rfl (exp_pos _).le bal g j v eg ej ev hj hv hs
    (ProductTests.one_product P _ _ _ _ _ _)
  have hc : EquationReduction.solutions (w t) (height t) e X Y Z =
      count (S t) (w t) d A B D u x y z := by
    unfold EquationReduction.solutions count X Y Z
    rw [draw_one P _ _ _ x h₁ hx,draw_one P _ _ _ y h₂ hy,draw_one P _ _ _ z h₃ hz]
    rfl
  have hm : PhysicalValue.main (height t) e X Y Z = main P (height t) d A B D u x y z := by
    unfold PhysicalValue.main main SliceValue.value X Y Z
    simp only [density_one P _ x h₁ hx,density_one P _ y h₂ hy,density_one P _ z h₃ hz]
    rfl
  rw [hc,hm] at he
  exact he

/-- The laws are selected before the coefficient triple, the number of
frozen pairs and the precision are specified. -/
theorem laws [Nonempty C]
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0) :
    ∃ (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ),
      ArcLaws.System F P S w ∧
      ∀ (d : Coeff F) (N R : ℕ), 10*N/3+1 ≤ R → ∀ p : ℝ, 0 ≤ p →
        ∀ᶠ t : ℕ in atTop, Estimate P (S t) (w t) d N R t p := by
  obtain ⟨S,w,hg,ht⟩ := ProductCount.laws F P h
  exact ⟨S,w,hg,fun d N R hr _ hp => paired F P hg ht d N R hr hp⟩

theorem five (hg : ArcLaws.System F P S w) (ht : ProductCount.Uniform F P S w)
    (d : Coeff F) {p : ℝ} (hp : 0 ≤ p) :
    ∀ᶠ t : ℕ in atTop, Estimate P (S t) (w t) d 5 17 t p :=
  paired F P hg ht d 5 17 (by decide) hp

end PairedOne
#print axioms PairedOne.paired
#print axioms PairedOne.laws
#print axioms PairedOne.five
