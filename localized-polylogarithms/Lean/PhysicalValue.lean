import SpectrumExchange
import MeanBounds
import SliceValue

/-!
# A physical integral formula for the main term

Each block is first averaged over its tail variables. Two square
integrals and the unit bound for the third block justify exchanging
the three averages with frequency integration. Fourier inversion on
the head variables then gives the physical density almost everywhere.
-/

noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount
open scoped Classical

namespace PhysicalValue
open MainData GlobalSieve CenterFamily TileScales ShiftedMain

set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 200000

variable {F : Type} [Field F] [NumberField F] {C : Type*} [Fintype C]
  {P : Family (Axis F) C}

/-- Integrate the density obtained by solving for the third head, then
multiply by the arithmetic singular series. -/
def main {k l m : ℕ} {d : Coeff F} {S : C → Finset (𝓞 F)} {X L : ℝ}
    (H : ℝ) (e : Choice d S X)
    (x : Test F P k (e.B ∪ e.D) L)
    (y : Test F P l (e.A ∪ e.D) L)
    (z : Test F P m (e.A ∪ e.B) L) : ℂ :=
  (∫ u, ∫ v, ∫ w, SliceValue.value H e.A.card e.B.card e.D.card
    (freeze d.a e.A e.u) (freeze d.b e.B e.u) (freeze d.c e.D e.u) x y z u v w
    ∂Measure.pi (fun i => P.μ (z.j i))
    ∂Measure.pi (fun i => P.μ (y.j i))
    ∂Measure.pi (fun i => P.μ (x.j i))) * series d

/-- The identity is uniform in the choices and tests, with no upper
bound on the Lipschitz constant and no displacement cutoff. -/
theorem uniform (F : Type) [Field F] [NumberField F] (P : Family (Axis F) C)
    {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
    (hg : FrozenLaws.Good F P S w) (d : Coeff F) (k l m : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ {X L : ℝ} (e : Choice d (S t) X)
      (x : Test F P k (e.B ∪ e.D) L)
      (y : Test F P l (e.A ∪ e.D) L)
      (z : Test F P m (e.A ∪ e.B) L), 0 ≤ L →
      (∫ β, target (height t) e x y z β) = main (height t) e x y z := by
  obtain ⟨hab,hc⟩ := mul_ne_zero_iff.mp d.ne
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hab
  obtain ⟨_,E₁,_,_,_,_,hx⟩ := MeanBounds.uniform F P h hg ha k
  obtain ⟨_,E₂,_,_,_,_,hy⟩ := MeanBounds.uniform F P h hg hb l
  obtain ⟨_,E₃,_,_,_,_,hz⟩ := MeanBounds.uniform F P h hg hc m
  filter_upwards [hx,hy,hz] with t h₁ h₂ h₃ X L e x y z hL
  have ux := (h₁ e.A e.u
    (fun j hj => e.retained j (mem_union_left _ (mem_union_left _ hj))) x hL).2.2.2
  have uy := (h₂ e.B e.u
    (fun j hj => e.retained j (mem_union_left _ (mem_union_right _ hj))) y hL).2.2.2
  have uz := (h₃ e.D e.u
    (fun j hj => e.retained j (mem_union_right _ hj)) z hL).2.2.2
  letI hμ (i : C) : IsProbabilityMeasure (P.μ i) := P.prob i
  let H := height t
  let a := freeze d.a e.A e.u
  let b := freeze d.b e.B e.u
  let c := freeze d.c e.D e.u
  have ht := SpectrumExchange.exchange (volume : Measure (Axis F → ℝ))
    (Measure.pi fun i => P.μ (x.j i)) (Measure.pi fun i => P.μ (y.j i))
    (Measure.pi fun i => P.μ (z.j i))
    (HeadSplit.slice H e.A.card a x) (HeadSplit.slice H e.B.card b y)
    (HeadSplit.slice H e.D.card c z) (E := E₁) (F := E₂) (G := E₃)
    (HeadSplit.joint H e.A.card a x) (HeadSplit.joint H e.B.card b y)
    (HeadSplit.joint H e.D.card c z)
    (ux.mono fun _ hu => hu.2.2) (uy.mono fun _ hv => hv.2.2) (uz.mono fun _ hw => hw.2.2)
  unfold target main
  rw [integral_mul_const]
  refine congrArg (fun q => q * series d) ?_
  simp_rw [HeadSplit.split]
  refine ht.trans ?_
  apply integral_congr_ae
  filter_upwards [ux] with u hu
  apply integral_congr_ae
  filter_upwards [uy] with v hv
  apply integral_congr_ae
  filter_upwards [uz] with w hw
  exact SliceValue.identity H e.A.card e.B.card e.D.card a b c x y z u v w
    hL hu.1 hv.1 hw.1 hu.2.1 hv.2.1 hw.2.1

end PhysicalValue

#print axioms PhysicalValue.uniform
