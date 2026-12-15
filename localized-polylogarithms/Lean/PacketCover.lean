import Pointwise
import PacketRegions
import ResidualArc

/-!
# A finite measurable cover of the high-value remainder

The filter only retains nonempty packets below the common height cap.
A single loss controls both the pointwise constraint and the size of the list.
-/
noncomputable section
open NumberField Finset Real Filter MeasureTheory WeightFive.FourierCount
open scoped Classical
namespace PacketCover
open MainData GlobalSieve CenterFamily TileScales ShiftedMain ArcLaws EquationReduction
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 200000

variable (F : Type) [Field F] [NumberField F] {C : Type*} [Fintype C]
    (P : Family (Axis F) C)
    {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
    (hg : FrozenLaws.Good F P S w) (d : Coeff F)

include h hg

theorem uniform (g j l r k : ℕ) (hr : g+k+1 = r) (hbudget : 2*(g+j+l)-g+2 ≤ r) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ t : ℕ in atTop,
      ∀ {X Ltest : ℝ} (e : Choice d (S t) X) (x : Test F P k (e.B ∪ e.D) Ltest),
      e.A.card = g → e.B.card = j → e.D.card = l → BlockSplit.Product x →
      ∀ (B b : ℝ) (Δ : ℝ), L ≤ Δ →
      let f := TorusSum.polynomial (draw (S t) (height t) x) (w t) (freeze d.a e.A e.u)
      let U := ResidualArc.remainder (w t) e x r B b t
      let W := fun i => U ∩ PacketRegions.piece F (freeze d.a e.A e.u)
        (freeze d.b e.B e.u) (freeze d.c e.D e.u) r t L f i
      ∃ s : Finset (PacketCount.Index F), (s.card : ℝ) ≤ exp (Δ*t) ∧
        U ⊆ ⋃ i ∈ s, W i ∧ ∀ i ∈ s, MeasurableSet (W i) ∧ (W i).Nonempty ∧
          (2:ℝ)^i.2.2.2 ≤ 2 * (height t ^ (g+j+l))^(Module.finrank ℚ F) *
              PacketDecay.scale (Module.finrank ℚ F) t := by
  obtain ⟨K,hK,hA⟩ := Pointwise.uniform F P h hg d g j l r k hr hbudget
  obtain ⟨J,_,hC⟩ := PacketCount.card F P h hg d (g+j+l)
  let L := max K J
  refine ⟨L,hK.trans (le_max_left _ _),?_⟩
  filter_upwards [hA,hC,PacketCount.mem F P h hg d] with t ha hc hm X M e x he hj hl hx B b Δ hΔ
  let f := TorusSum.polynomial (draw (S t) (height t) x) (w t) (freeze d.a e.A e.u)
  let U := ResidualArc.remainder (w t) e x r B b t
  let W := fun i => U ∩ PacketRegions.piece F (freeze d.a e.A e.u)
    (freeze d.b e.B e.u) (freeze d.c e.D e.u) r t L f i
  let cap := 2 * (height t ^ (g+j+l))^(Module.finrank ℚ F) * PacketDecay.scale (Module.finrank ℚ F) t
  let s := (PacketCount.list e (g+j+l) t).filter
    (fun i => (W i).Nonempty ∧ (2:ℝ)^i.2.2.2 ≤ cap)
  refine ⟨s,?_,?_,?_⟩
  · have hle : s.card ≤ (PacketCount.list e (g+j+l) t).card := card_filter_le _ _
    exact (Nat.cast_le.mpr hle).trans ((hc e).trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hΔ) (Nat.cast_nonneg _))))
  · intro α hα
    have high : BelowThreshold.threshold (Fintype.card (Axis F)) e.B.card e.D.card t ≤ ‖f α‖ :=
      le_of_not_ge hα.2
    obtain ⟨θ,β,heq,hs,hp⟩ := ha e x he hj hl hx α high
    obtain ⟨n,hn,hsn,hns⟩ := PacketCount.bin (ArcHeight.size_one F θ β) hs
    let i : PacketCount.Index F := (ArcHeight.divisor F θ (freeze d.a e.A e.u),
      ArcHeight.divisor F θ (freeze d.b e.B e.u), ArcHeight.divisor F θ (freeze d.c e.D e.u),n)
    have hi : i ∈ PacketCount.list e (g+j+l) t := by
      obtain ⟨hu,hv,hw⟩ := hm e θ
      exact mem_product.mpr ⟨hu,mem_product.mpr ⟨hv,mem_product.mpr ⟨hw,mem_range.mpr hn⟩⟩⟩
    have hw : α ∈ W i := by
      refine ⟨hα,θ,β,heq,rfl,rfl,rfl,hsn,hns,?_⟩
      change ‖f α‖^2 * (2:ℝ)^n ≤ 2*exp (L*t)*(Ideal.absNorm i.1:ℝ)
      calc
        _ ≤ ‖f α‖^2 * (2 * ArcHeight.size F θ β) := by gcongr
        _ = 2 * (‖f α‖^2 * ArcHeight.size F θ β) := by ring
        _ ≤ 2 * (exp (K*t) * (Ideal.absNorm i.1:ℝ)) := mul_le_mul_of_nonneg_left hp (by norm_num)
        _ ≤ _ := by rw [← mul_assoc]; gcongr; exact le_max_left _ _
    have hn' : (2:ℝ)^i.2.2.2 ≤ cap := hns.trans (by unfold cap; rw [mul_assoc]; gcongr)
    exact Set.mem_iUnion₂.mpr ⟨i,mem_filter.mpr ⟨hi,⟨α,hw⟩,hn'⟩,hw⟩
  · intro i hi
    exact ⟨(ResidualArc.measurable _ _ _ _ _ _ _).inter
      (PacketRegions.measurable _ _ _ _ _ _ _ _ _ (continuous_poly _ _ _)),(mem_filter.mp hi).2⟩

end PacketCover
#print axioms PacketCover.uniform
