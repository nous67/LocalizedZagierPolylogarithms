import FrozenLaws
import RatioDecay
import UnitRatio

/-!
# Uniform density of units for every frozen assignment

One threshold works for every subset of labels, every choice of its
frozen values and every allowed divisor of the resulting modulus.
-/
noncomputable section
open NumberField Finset Filter Real Module.Free
open scoped Classical
namespace FrozenRatio
open TileScales

theorem uniform (F : Type) [Field F] [NumberField F] {C : Type*} [Fintype C] [Nonempty C]
    (P : GlobalSieve.Family (ChooseBasisIndex ℤ (𝓞 F)) C)
    {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ w, mixedEmbedding.normAtPlace w (TileApprox.chart F y) ≠ 0)
    (hg : FrozenLaws.Good F P S w) {b : ℝ} (hb : 0 ≤ b) :
    ∀ᶠ t : ℕ in atTop, ∀ (T : Finset C) (f : Ideal (𝓞 F)),
      FrozenLaws.Allowed F (S t) (exp (b*t)) T f →
      (Ideal.absNorm f : ℝ) / Nat.card (𝓞 F ⧸ f)ˣ ≤ 2 * exp (b*t) := by
  obtain ⟨_,R,_,hR,hbox⟩ := SupportWindow.bounds F P h
  filter_upwards [hg 0 b le_rfl hb, RatioDecay.bound (Module.finrank ℚ F) (Fintype.card C) b,
    TileLaws.eventual F C hR hb, eventually_gt_atTop (0 : ℕ)] with t G hs ht ht0
  have hw : 1 < exp ((t:ℝ)^2) := Real.one_lt_exp_iff.mpr (by positivity)
  rintro T f ⟨D,z,hD,hn,hz,hf⟩
  let K := (10*Module.finrank ℚ F+1)*t
  refine UnitRatio.bound (K := K) hf hD hn hw (fun j hj => (G.1.valid j _ (hz j hj)).1)
    (fun j hj => (G.1.valid j _ (hz j hj)).2.1) ?_ ?_
  · intro j hj
    obtain ⟨hne,hr,hmem⟩ := G.1.valid j _ (hz j hj)
    exact ProductFibers.omega_le hw hne hr
      ((ProductFibers.norm_le (R := R * height t)
        (fun σ => (hbox _ (exp_pos _) j _ hmem σ).2)).trans_lt ht.2.2.1)
  · refine le_trans ?_ hs
    gcongr
    exact card_le_univ _

end FrozenRatio
#print axioms FrozenRatio.uniform
