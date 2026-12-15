import DyadicDecay
import PacketCover
import PacketPair
import PacketDistance

/-!
# Absolute decay of the last part of the counting torus

The exponent b controlling the displacement box is chosen after the
desired error and before the cutoff B on conductor norms. All tests and
choices in the assertion can vary with t.
-/
noncomputable section
open NumberField Finset Real Filter MeasureTheory WeightFive.FourierCount
open scoped Classical
namespace RemainderBound
open MainData GlobalSieve CenterFamily TileScales ShiftedMain ArcLaws EquationReduction
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 200000

variable (F : Type) [Field F] [NumberField F] {C : Type*} [Fintype C]
    (P : Family (Axis F) C)
    {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
    (hg : FrozenLaws.Good F P S w) (d : Coeff F)

include h hg

theorem uniform (k l m r : ℕ) (p : ℝ) (hk : k+1 ≤ r)
    (hbgt : 2*((r-(k+1))+(r-(l+1))+(r-(m+1)))-(r-(k+1))+2 ≤ r) :
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ b B : ℝ, b₀ ≤ b → b < B →
    ∀ᶠ t : ℕ in atTop, ∀ {L : ℝ} (e : Choice d (S t) (exp (B*t)))
      (x : Test F P k (e.B ∪ e.D) L)
      (y : Test F P l (e.A ∪ e.D) L)
      (z : Test F P m (e.A ∪ e.B) L),
      Balanced (k:=k) (l:=l) (m:=m) e r → BlockSplit.Product x →
      e.V = AllCandidates.V (exp (B*t)) (freeze d.a e.A e.u)
        (freeze d.b e.B e.u) (freeze d.c e.D e.u) →
      (height t ^ r) ^ Fintype.card (Axis F) *
        (∫ α in ResidualArc.remainder (w t) e x r B b t,
          ‖triple (w t) (height t) e x y z α‖ ∂prob (Axis F)) ≤ exp (-p*t) := by
  let G := r-(k+1)
  let J := r-(l+1)
  let K := r-(m+1)
  have hr : G+k+1 = r := by unfold G; omega
  obtain ⟨L₀,_,hcover⟩ := PacketCover.uniform F P h hg d G J K r k hr hbgt
  obtain ⟨δ,_,hpair⟩ := PacketPair.uniform F P h hg d l m (G+J+K)
  let Δ := max L₀ δ
  have hh : L₀ ≤ Δ := le_max_left _ _
  have hn : δ ≤ Δ := le_max_right _ _
  have hd : 1 ≤ Module.finrank ℚ F := Module.finrank_pos
  refine ⟨max 1 (PacketDecay.cutoff p Δ+1), le_max_left _ _,?_⟩
  intro b B hb hlt
  have hb₁ : 1 ≤ b := (le_max_left _ _).trans hb
  have hb₂ := le_sub_iff_add_le.mpr ((le_max_right _ _).trans hb)
  filter_upwards [hcover,hpair,PacketDistance.uniform F P hg d hlt,
    DyadicDecay.uniform (Ω := UnitAddTorus (Axis F)) hd p Δ]
    with t hc hp hf hdec L e x y z hbal hx hV
  obtain ⟨ha,hj,hk'⟩ := hbal
  have ea : e.A.card = G := by unfold G; omega
  have ej : e.B.card = J := by unfold J; omega
  have ek : e.D.card = K := by unfold K; omega
  let f := TorusSum.polynomial (draw (S t) (height t) x) (w t) (freeze d.a e.A e.u)
  let u := TorusSum.polynomial (draw (S t) (height t) y) (w t) (freeze d.b e.B e.u)
  let v := TorusSum.polynomial (draw (S t) (height t) z) (w t) (freeze d.c e.D e.u)
  let U := ResidualArc.remainder (w t) e x r B b t
  let W := fun i => U ∩ PacketRegions.piece F (freeze d.a e.A e.u)
    (freeze d.b e.B e.u) (freeze d.c e.D e.u) r t L₀ f i
  obtain ⟨s,hs,hu,hw⟩ := hc e x ea ej ek hx B b Δ hh
  have hcard : Fintype.card (Axis F) = Module.finrank ℚ F := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank]
  rw [hcard]
  refine hdec hb₁ hb₂ s W (prob (Axis F)) U f u v G e.B.card e.D.card r
    (fun i => (2:ℝ)^i.2.2.2) (fun i => Ideal.absNorm i.1)
    (fun i => Ideal.absNorm i.2.1) (fun i => Ideal.absNorm i.2.2.1)
    (by rw [ej,ek]; exact hbgt) hs (ResidualArc.measurable _ _ _ _ _ _ _) hu
    (continuous_poly _ _ _) (continuous_poly _ _ _) (continuous_poly _ _ _) ?_
  intro i hi
  obtain ⟨meas,ne,cap⟩ := hw i hi
  obtain ⟨hd₁,hd₂,hd₃,hfar,hpt⟩ := hf e x r hV L₀ Δ i hh ne
  refine ⟨meas,hd₁,hd₂,hd₃,?_,hfar,hpt,?_⟩
  · rw [ej,ek]; exact cap
  · exact hp e y z r hj hk' f L₀ Δ i (W i) hn meas ne Set.inter_subset_right cap

end RemainderBound
#print axioms RemainderBound.uniform
