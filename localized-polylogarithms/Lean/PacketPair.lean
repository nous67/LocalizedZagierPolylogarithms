import PacketEnergy
import PacketFar
import PacketRegions

/-!
# Two local packet energies and the global cap

For the second block we keep the product of the first and third gcd
ideals in the reduced conductor. For the third block we keep the first
and second ideals instead. The two norm calculations therefore give
exactly the same residual height ratio. All three energy estimates
hold on an arbitrary measurable part of the same packet.
-/
noncomputable section
open NumberField Finset Filter Real MeasureTheory WeightFive.FourierCount
open scoped Classical
namespace PacketPair
open MainData CenterFamily GlobalSieve TileScales

set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F]

section Geometry
variable {a b c : 𝓞 F} {r t : ℕ} {L : ℝ} {f : UnitAddTorus (Axis F) → ℂ}
  {i : PacketCount.Index F} {W : Set (UnitAddTorus (Axis F))}

/-- Each divisor of a nonempty packet divides an actual nonzero conductor. -/
theorem divisors (hW : W.Nonempty) (hw : W ⊆ PacketRegions.piece F a b c r t L f i) :
    i.1 ≠ ⊥ ∧ i.2.1 ≠ ⊥ ∧ i.2.2.1 ≠ ⊥ := by
  obtain ⟨α,hα⟩ := hW
  obtain ⟨θ,_,_,ha,hb,hc,_⟩ := hw hα
  have hn (u : 𝓞 F) : ArcHeight.divisor F θ u ≠ ⊥ :=
    ne_zero_of_dvd_ne_zero (TraceCenter.nonzero F θ) (Ideal.dvd_iff_le.mpr le_sup_left)
  rw [← ha,← hb,← hc]
  exact ⟨hn a,hn b,hn c⟩

theorem reduced (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (hw : W ⊆ PacketRegions.piece F a b c r t L f i) :
    (∀ α ∈ W, ∃ θ β, α = TorusBox.scaled (TraceCenter.center F θ) (height t ^ r) β ∧
      ArcHeight.divisor F θ b = i.2.1 ∧ ArcHeight.reduced F θ b ≤ i.1 * i.2.2.1 ∧
      ArcHeight.size F θ β ≤ (2:ℝ)^i.2.2.2) ∧
    (∀ α ∈ W, ∃ θ β, α = TorusBox.scaled (TraceCenter.center F θ) (height t ^ r) β ∧
      ArcHeight.divisor F θ c = i.2.2.1 ∧ ArcHeight.reduced F θ c ≤ i.1 * i.2.1 ∧
      ArcHeight.size F θ β ≤ (2:ℝ)^i.2.2.2) := by
  constructor
  · intro α hα
    obtain ⟨θ,β,he,ha,hb,hc,hx,_⟩ := hw hα
    refine ⟨θ,β,he,hb,?_,hx⟩
    rw [← ha,← hc]
    exact PacketFar.reduced_le θ hab.symm hbc hac
  · intro α hα
    obtain ⟨θ,β,he,ha,hb,hc,hx,_⟩ := hw hα
    refine ⟨θ,β,he,hc,?_,hx⟩
    rw [← ha,← hb]
    exact PacketFar.reduced_le θ hac.symm hbc.symm hab

end Geometry

private theorem enlarge {t : ℕ} {δ Δ E A : ℝ} (hδ : δ ≤ Δ) (hA : 0 ≤ A)
    (he : E ≤ exp (δ*t)*A) : E ≤ exp (Δ*t)*A :=
  he.trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _))) hA)

variable (F) {C : Type*} [Fintype C] (P : Family (Axis F) C)
  {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}

/-- Uniform control of the three energy inputs of the dyadic packet
estimate. The choice of the first test enters only through the region. -/
theorem uniform
    (h : ∀ j : C, ∀ y ∈ P.Z j, ∀ ν, mixedEmbedding.normAtPlace ν (TileApprox.chart F y) ≠ 0)
    (hg : FrozenLaws.Good F P S w) (d : Coeff F) (l m s : ℕ) :
    ∃ δ : ℝ, 0 ≤ δ ∧ ∀ᶠ t : ℕ in atTop, ∀ {X L : ℝ} (e : Choice d (S t) X)
      (y : Test F P l (e.A ∪ e.D) L) (z : Test F P m (e.A ∪ e.B) L) (r : ℕ),
      e.B.card+l+1 = r → e.D.card+m+1 = r →
      ∀ (f : UnitAddTorus (Axis F) → ℂ) (L₀ Δ : ℝ) (i : PacketCount.Index F)
        (W : Set (UnitAddTorus (Axis F))), δ ≤ Δ → MeasurableSet W → W.Nonempty →
        W ⊆ PacketRegions.piece F (freeze d.a e.A e.u) (freeze d.b e.B e.u)
          (freeze d.c e.D e.u) r t L₀ f i →
        (2:ℝ)^i.2.2.2 ≤ 2 * (height t ^ s)^Module.finrank ℚ F *
          PacketDecay.scale (Module.finrank ℚ F) t →
        let n := Module.finrank ℚ F
        let x := (2:ℝ)^i.2.2.2
        let D := (Ideal.absNorm i.2.1 : ℝ)
        let E := (Ideal.absNorm i.2.2.1 : ℝ)
        let Z := x / ((Ideal.absNorm i.1 : ℝ) * D * E)
        let g := TorusSum.polynomial (draw (S t) (height t) y) (w t) (freeze d.b e.B e.u)
        let j := TorusSum.polynomial (draw (S t) (height t) z) (w t) (freeze d.c e.D e.u)
        (height t ^ r)^n * (∫ α in W, ‖g α‖^2 ∂prob (Axis F)) ≤ exp (Δ*t) * D *
          (1 + x * Z / (D * (height t ^ (r-e.B.card))^n)) ∧
        (height t ^ r)^n * (∫ α in W, ‖j α‖^2 ∂prob (Axis F)) ≤ exp (Δ*t) * E *
          (1 + x * Z / (E * (height t ^ (r-e.D.card))^n)) ∧
        (height t ^ r)^n * (∫ α in W, ‖j α‖^2 ∂prob (Axis F)) ≤ exp (Δ*t) * (height t ^ e.D.card)^n := by
  obtain ⟨hab,hc⟩ := mul_ne_zero_iff.mp d.ne
  have hb := (mul_ne_zero_iff.mp hab).2
  obtain ⟨δ₁,h₁,H₁⟩ := PacketEnergy.uniform F P h hg hb l s
  obtain ⟨δ₂,_,H₂⟩ := PacketEnergy.uniform F P h hg hc m s
  refine ⟨max δ₁ δ₂,h₁.trans (le_max_left _ _),?_⟩
  filter_upwards [H₁,H₂,PacketFar.coprime hg d] with
    t hl hm hcop X L e y z r hr₁ hr₂ f L₀ Δ i W hΔ hW hne hw hx
  obtain ⟨hA,hB,hC⟩ := divisors hne hw
  obtain ⟨hAB,hAC,hBC⟩ := hcop e
  obtain ⟨hred₁,hred₂⟩ := reduced hAB hAC hBC hw
  have hB' (j) (hj : j ∈ e.B) : e.u j ∈ S t j :=
    e.retained j (mem_union_left _ (mem_union_right _ hj))
  have hC' (j) (hj : j ∈ e.D) : e.u j ∈ S t j :=
    e.retained j (mem_union_right _ hj)
  have l₁ := hl e.B e.u hB' r hr₁ y W hW
  have l₂ := hm e.D e.u hC' r hr₂ z W hW
  have hlocal₁ := l₁.2 i.2.1 (i.1*i.2.2.1) hB (mul_ne_zero hA hC) _ hx hred₁
  have hlocal₂ := l₂.2 i.2.2.1 (i.1*i.2.1) hC (mul_ne_zero hA hB) _ hx hred₂
  have hn₁ : (Ideal.absNorm i.2.1 : ℝ) * Ideal.absNorm (i.1*i.2.2.1) =
      (Ideal.absNorm i.1 : ℝ) * Ideal.absNorm i.2.1 * Ideal.absNorm i.2.2.1 := by
    rw [map_mul,Nat.cast_mul]
    ring
  have hn₂ : (Ideal.absNorm i.2.2.1 : ℝ) * Ideal.absNorm (i.1*i.2.1) =
      (Ideal.absNorm i.1 : ℝ) * Ideal.absNorm i.2.1 * Ideal.absNorm i.2.2.1 := by
    rw [map_mul,Nat.cast_mul]
    ring
  have ht : 0 < height t := exp_pos _
  have hδ₁ := (le_max_left δ₁ δ₂).trans hΔ
  have hδ₂ := (le_max_right δ₁ δ₂).trans hΔ
  refine ⟨?_,?_,enlarge hδ₂ (by positivity) l₂.1⟩
  · rw [hn₁,show l+1 = r-e.B.card by omega,mul_assoc (exp _)] at hlocal₁
    rw [mul_assoc (exp _)]
    exact enlarge hδ₁ (by positivity) hlocal₁
  · rw [hn₂,show m+1 = r-e.D.card by omega,mul_assoc (exp _)] at hlocal₂
    rw [mul_assoc (exp _)]
    exact enlarge hδ₂ (by positivity) hlocal₂

end PacketPair
#print axioms PacketPair.divisors
#print axioms PacketPair.reduced
#print axioms PacketPair.uniform
