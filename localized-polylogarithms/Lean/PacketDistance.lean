import PacketFar
import PacketRegions

/-!
# Dyadic height and pointwise bounds on nonempty residual packets

A single witness in a packet fixes all three divisor norms and the
lower bound on its dyadic height. The polynomial estimate is retained
at every point, with any larger common exponential loss.
-/

noncomputable section
open NumberField Finset Filter Real WeightFive.FourierCount
open scoped Classical
namespace PacketDistance
open MainData CenterFamily TileScales

variable (F : Type) [Field F] [NumberField F]

theorem one_le (θ : F) (a : 𝓞 F) :
    1 ≤ (Ideal.absNorm (ArcHeight.divisor F θ a) : ℝ) := by
  have hn : ArcHeight.divisor F θ a ≠ ⊥ :=
    ne_zero_of_dvd_ne_zero (TraceCenter.nonzero F θ) (Ideal.dvd_iff_le.mpr le_sup_left)
  exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hn))

variable {C : Type*} [Fintype C] (P : GlobalSieve.Family (Axis F) C)
    {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}

theorem uniform (hg : FrozenLaws.Good F P S w) (d : Coeff F) {b B : ℝ} (hlt : b < B) :
    ∀ᶠ t : ℕ in atTop, ∀ {k : ℕ} {L : ℝ} (e : Choice d (S t) (exp (B*t)))
      (x : Test F P k (e.B ∪ e.D) L) (r : ℕ),
      e.V = AllCandidates.V (exp (B*t)) (freeze d.a e.A e.u) (freeze d.b e.B e.u)
        (freeze d.c e.D e.u) →
      ∀ (L₀ Δ : ℝ) (i : PacketCount.Index F), L₀ ≤ Δ →
        let f := TorusSum.polynomial (draw (S t) (height t) x) (w t) (freeze d.a e.A e.u)
        let W := ResidualArc.remainder (w t) e x r B b t ∩
          PacketRegions.piece F (freeze d.a e.A e.u) (freeze d.b e.B e.u)
            (freeze d.c e.D e.u) r t L₀ f i
        W.Nonempty →
          1 ≤ (Ideal.absNorm i.1 : ℝ) ∧
          1 ≤ (Ideal.absNorm i.2.1 : ℝ) ∧
          1 ≤ (Ideal.absNorm i.2.2.1 : ℝ) ∧
          exp ((b-1)*t) * ((Ideal.absNorm i.1 : ℝ) * Ideal.absNorm i.2.1 *
            Ideal.absNorm i.2.2.1) ≤ (2:ℝ)^i.2.2.2 ∧
          ∀ α ∈ W, ‖f α‖^2 * (2:ℝ)^i.2.2.2 ≤ 2 * exp (Δ*t) * (Ideal.absNorm i.1 : ℝ) := by
  filter_upwards [PacketFar.bound hg d hlt] with t ht k L e x r hV L₀ Δ i hL
  intro f W hW
  obtain ⟨α,hα,θ,β,he,ha,hb,hc,hs,_,_⟩ := hW
  have hh := (ht e x r hV α hα θ β he).trans hs
  rw [ha,hb,hc] at hh
  refine ⟨?_,?_,?_,hh,?_⟩
  · rw [← ha]
    exact one_le F _ _
  · rw [← hb]
    exact one_le F _ _
  · rw [← hc]
    exact one_le F _ _
  · rintro γ ⟨_,_,_,_,_,_,_,_,_,hf⟩
    exact hf.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg _)))
      (by norm_num)) (Nat.cast_nonneg _))

end PacketDistance
#print axioms PacketDistance.one_le
#print axioms PacketDistance.uniform
