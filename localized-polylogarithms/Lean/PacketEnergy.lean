import BelowMajor
import HitTransport
import FrozenSize
import PacketHits
import PacketRatio

/-!
# Local and global energy for a free group with prescribed multipliers

A free group of length `k+1` costs one inverse ambient volume for each
factor. A prescribed product is first removed from the frequency by
transport along the torus endomorphism. The image packing estimate
then controls the restricted multiplicity, while the principal norm
in the denominator cancels the volume of the prescribed factors.
-/
noncomputable section
open NumberField Finset Filter Real MeasureTheory WeightFive.FourierCount
open scoped Classical
namespace PacketEnergy
open MainData CenterFamily GlobalSieve TileScales
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000

variable {F : Type} [Field F] [NumberField F] {C : Type*} [Fintype C]

/-- Lower bound for the degree of the covering by multiplication. -/
theorem norm_lower {a : 𝓞 F} {R : ℝ} (hr : 0 ≤ R)
    (h : ∀ σ : F →+* ℂ, R ≤ ‖σ (algebraMap (𝓞 F) F a)‖) :
    R ^ Module.finrank ℚ F ≤ (Ideal.absNorm (Ideal.span {a}) : ℝ) := by
  rw [IdealPacking.norm_eq, ← InfinitePlace.sum_mult_eq, ← prod_pow_eq_pow_sum]
  exact prod_le_prod (fun _ _ => by positivity) fun v _ => pow_le_pow_left₀ hr (h v.embedding) _

private theorem normalize {d s m r : ℕ} {H E Z : ℝ} (hh : 0 < H)
    (hr : s+m = r) (he : E ≤ Z/H^(d*m)) :
    (H^r)^d * E ≤ Z * (H^s)^d := by
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  rw [← hr,pow_add,mul_pow,← pow_mul H m,Nat.mul_comm m]
  exact le_of_eq (by field_simp)

variable (F) (P : Family (Axis F) C) {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}
  (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
  (hg : FrozenLaws.Good F P S w)

include h hg

/-- Arbitrary tests from the major-arc family are allowed. No splitting
of the mask or bound on the Lipschitz parameter is used here. -/
theorem unscaled (k : ℕ) :
    ∃ Δ : ℝ, 0 ≤ Δ ∧ ∀ᶠ t : ℕ in atTop, ∀ {T : Finset C} {L : ℝ}
      (v : Test F P k T L) (z : 𝓞 F), z ≠ 0 →
      (∫ α, ‖TorusSum.polynomial (draw (S t) (height t) v) (w t) z α‖^2 ∂prob (Axis F)) ≤
        exp (Δ*t)/(height t)^(Module.finrank ℚ F*(k+1)) := by
  obtain ⟨Δ,hΔ,hE⟩ := FreeEnergy.uniform F P h hg (k+1)
  refine ⟨Δ,hΔ,?_⟩
  filter_upwards [hE, hg 0 0 le_rfl le_rfl] with t he G T L v z hz
  have hv := BlockIntegral.admissible G.1 v.i v.j v.count v.head v.tail
    (abs_nonneg L) v.Z v.norm (fun y hy u hu => (v.lip y hy u hu).trans
      (mul_le_mul_of_nonneg_right (le_abs_self L) dist_nonneg))
  obtain ⟨i,g,hg',heq⟩ := BelowMajor.represent (draw (S t) (height t) v)
    (w t) z (n := k+1) rfl hv.2.2.2.1
  rw [heq]
  exact he i z hz g hg'

/-- The scaled global bound on any subset, uniform over every nonzero
coefficient and all possible prescribed lengths. -/
theorem global_bound (k : ℕ) :
    ∃ Δ : ℝ, 0 ≤ Δ ∧ ∀ᶠ t : ℕ in atTop, ∀ {T : Finset C} {L : ℝ}
      (v : Test F P k T L) (z : 𝓞 F), z ≠ 0 → ∀ s r : ℕ, s+k+1 = r →
      ∀ U : Set (UnitAddTorus (Axis F)),
      (height t ^ r)^Module.finrank ℚ F *
        (∫ α in U, ‖TorusSum.polynomial (draw (S t) (height t) v) (w t) z α‖^2 ∂prob (Axis F)) ≤
      exp (Δ*t) * (height t ^ s)^Module.finrank ℚ F := by
  obtain ⟨Δ,hΔ,hE⟩ := unscaled F P h hg k
  refine ⟨Δ,hΔ,?_⟩
  filter_upwards [hE] with t he T L v z hz s r hr U
  have hc : Continuous (TorusSum.polynomial (draw (S t) (height t) v) (w t) z) :=
    continuous_poly _ _ _
  have hi := (hc.norm.pow 2).integrable_of_hasCompactSupport
    (μ := prob (Axis F)) (HasCompactSupport.of_compactSpace _)
  exact normalize (show 0 < height t from exp_pos _) (m := k+1) (by omega)
    ((setIntegral_le_integral hi (Eventually.of_forall fun _ => sq_nonneg _)).trans (he v z hz))

/-- Local and global energy with the same loss constant. Only membership
in the indicated packet is required. Centers need not be unique, and
there is no separation or disjointness condition on the source arcs. -/
theorem uniform {a : 𝓞 F} (ha : a ≠ 0) (k s₀ : ℕ) :
    ∃ Δ : ℝ, 0 ≤ Δ ∧ ∀ᶠ t : ℕ in atTop,
      ∀ (T : Finset C) (u : C → 𝓞 F), (∀ j ∈ T, u j ∈ S t j) →
      ∀ r : ℕ, T.card+k+1 = r → ∀ {T' : Finset C} {L : ℝ}
      (v : Test F P k T' L) (U : Set (UnitAddTorus (Axis F))), MeasurableSet U →
      let d := Module.finrank ℚ F
      let z := freeze a T u
      let Y := height t ^ r
      let E := Y^d * (∫ α in U, ‖TorusSum.polynomial (draw (S t) (height t) v)
        (w t) z α‖^2 ∂prob (Axis F))
      E ≤ exp (Δ*t) * (height t ^ T.card)^d ∧
      ∀ D J : Ideal (𝓞 F), D ≠ ⊥ → J ≠ ⊥ → ∀ x : ℝ,
        x ≤ 2 * (height t ^ s₀)^d * PacketDecay.scale d t →
        (∀ α ∈ U, ∃ θ β, α = TorusBox.scaled (TraceCenter.center F θ) Y β ∧
          ArcHeight.divisor F θ z = D ∧ ArcHeight.reduced F θ z ≤ J ∧ ArcHeight.size F θ β ≤ x) →
        E ≤ exp (Δ*t) * (Ideal.absNorm D : ℝ) *
          (1 + x * (x / ((Ideal.absNorm D : ℝ) * Ideal.absNorm J)) /
            (Ideal.absNorm D * (height t ^ (k+1))^d)) := by
  let d := Module.finrank ℚ F
  obtain ⟨δ,_,hfree⟩ := unscaled F P h hg k
  obtain ⟨Γ,hΓ,hglobal⟩ := global_bound F P h hg k
  obtain ⟨c,A,hc,hA,hfrozen⟩ := FrozenSize.uniform F P h hg ha
  have hB : 0 < A+1 := by positivity
  obtain ⟨Δ,hΔ,hnet⟩ := PacketRatio.uniform d δ (ImageBins.constant F) (A+1) c
    (ImageBins.nonneg F) hB.le hc
  refine ⟨max Δ Γ, hΔ.trans (le_max_left _ _), ?_⟩
  filter_upwards [hfree,hglobal,hfrozen,hnet,DyadicBins.cost F s₀] with
    t he glob frozen net hcost T u hu r hr T' L v U hm
  obtain ⟨hz,hσ,_⟩ := frozen T u hu
  let z := freeze a T u
  let H := height t
  have hH : 0 < H := exp_pos _
  have hY : 0 < H ^ r := by positivity
  have hcmp (b : ℝ) (hb : b ≤ max Δ Γ) :
      exp (b*t) ≤ exp (max Δ Γ * t) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))
  constructor
  · exact (glob v z hz T.card r hr U).trans
      (mul_le_mul_of_nonneg_right (hcmp Γ (le_max_right _ _)) (pow_nonneg (pow_nonneg hH.le _) _))
  intro D J hD hJ x hx hU
  have hd : 0 < (Ideal.absNorm D : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hD))
  have hj : 0 < (Ideal.absNorm J : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hJ))
  have hterm : 0 ≤ 1 + x * (x / ((Ideal.absNorm D : ℝ) * Ideal.absNorm J)) /
      (Ideal.absNorm D * (H ^ (k+1))^d) := by
    rw [← mul_div_assoc, ← sq]
    positivity
  rcases U.eq_empty_or_nonempty with hem | ⟨α,hα⟩
  · rw [hem,setIntegral_empty,mul_zero]
    exact mul_nonneg (mul_nonneg (exp_pos _).le hd.le) hterm
  obtain ⟨θ,β,_,_,_,hx'⟩ := hU α hα
  have hpos := zero_lt_one.trans_le ((ArcHeight.size_one F θ β).trans hx')
  have hupper (ν : InfinitePlace F) :
      ‖ν.embedding (algebraMap (𝓞 F) F z)‖ ≤ (A+1)*H^T.card :=
    (hσ ν.embedding).2.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (by positivity))
  have hnorm := norm_lower (show 0 ≤ c*H^T.card by positivity) (fun σ => (hσ σ).1)
  have hhit := PacketHits.bound F hY hpos (show 0 < (A+1)*H^T.card by positivity)
    hz hJ hD (hx.trans (DyadicBins.cover d s₀ t)) hupper hU
  have hp := HitTransport.polynomial hz hm hhit (draw (S t) H v) (w t)
  have hpow : H^r = H^(T.card+(k+1)) := by rw [← hr,Nat.add_assoc]
  have bound := net T.card (k+1) hH hpow hd hj hnorm (Nat.cast_nonneg _) hcost
    (he v 1 one_ne_zero) hp
  exact bound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hcmp Δ (le_max_left _ _)) hd.le) hterm)

end PacketEnergy
#print axioms PacketEnergy.norm_lower
#print axioms PacketEnergy.unscaled
#print axioms PacketEnergy.global_bound
#print axioms PacketEnergy.uniform
