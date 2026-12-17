import PositionBounds

/-! Equation (30) at the block lengths in the draft, from separated
position laws, archimedean box bounds and the actual product expansion. -/

noncomputable section
open NumberField Finset Real Filter WeightFive.FourierCount
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
namespace ArithmeticLocalization.Frequency.Factors
variable {F I : Type} [Field F] [NumberField F] [Fintype I]

open Inverse Lifts
variable {D : I → Draw F} {b T X E Δ : ℝ} {K r : ℕ} {p : Trial F}

def shortLength (K : ℕ) := 2*K+3

theorem space {d : ℕ} (hx : 1 ≤ X) (hs : X ≤ T^d) (K : ℕ) :
    X^2 * (X^(K:ℝ))^2 ≤ (T^shortLength K)^d := by
  rw [Real.rpow_natCast,← pow_mul,← pow_add,← pow_mul T,Nat.mul_comm (shortLength K),pow_mul]
  exact (pow_le_pow_right₀ hx (by unfold shortLength; omega : 2 + K * 2 ≤ shortLength K)).trans
    (pow_le_pow_left₀ (zero_le_one.trans hx) hs _)

theorem approximate (hx : 1 ≤ X) (hl : 1 ≤ log X) (he : 0 ≤ E)
    (ht : 1 ≤ T) (hs : X ≤ T^Module.finrank ℚ F) (hy : 0 < p.a.Y)
    (hb : 1 ≤ b) (hΔ : (r:ℝ)*E+1 ≤ Δ) (hP : (log X)^Δ ≤ X)
    (hc : Inverse.cost F (radius F b r) ≤ log X)
    (hn : Lifts.norm p.e.a ≤ X^(K:ℝ))
    (hd : Laws D b T (log X) E) (hp : Represents p.x D)
    (hg : Balanced p.e.a p.a.Y b T (Fintype.card I))
    (hlo : 3*shortLength K ≤ Fintype.card I) (hhi : Fintype.card I ≤ r) :
    Approx p X (X^(K:ℝ)) ((log X)^Δ) (X^(3*(K:ℝ)+2)) := by
  obtain ⟨s,h₁,h₂⟩ := cut_size (I := I) (k := shortLength K) (by omega)
  let u := Fintype.card (Subtype s)
  let v := Fintype.card {i // ¬s i}
  have huv : u+v = Fintype.card I := by rw [show v = _ from h₂]; exact h₁
  have hl' := zero_lt_one.trans_le hl
  have ht' := zero_lt_one.trans_le ht
  have hx' := zero_lt_one.trans_le hx
  have hw : (T^v)^2 ≤ T^u := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ ht (by dsimp [u,v]; omega)
  have hv : X^2 * (X^(K:ℝ))^2 ≤ (T^v)^Module.finrank ℚ F := by
    rw [show v = _ from h₂]
    exact space hx hs K
  have hcost : Inverse.cost F (radius F b r) * (gain (log X) E u * gain (log X) E v) ≤ (log X)^Δ := by
    rw [gain,gain,← pow_add,huv]
    exact raise_loss hl he hhi hc hΔ
  have ha := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp p.e.ne).1).1
  intro α _ hα
  have hq : 1 / (X * (X^(K:ℝ))^2) < ‖p.first α‖^2 := lt_of_not_ge hα
  rw [Trial.first,hp.cut s] at hq ⊢
  obtain ⟨θ,β,eq,_,hsize,hf⟩ := Inverse.pointwise (hd.pair hb ht hl hhi s)
    (radius_large F hb r).1 (one_le_pow₀ ht) hw hy ha (hg.fit hb ht' huv r)
    hx' (by positivity) hn hv hcost hP α hq
  refine ⟨θ,β,eq,hsize.trans_eq ?_,hf⟩
  rw [← Real.rpow_mul_natCast hx'.le, mul_comm (X^2),
    show X^2 = X^(2:ℝ) by norm_num, ← Real.rpow_add hx']
  congr 1
  push_cast
  ring

end ArithmeticLocalization.Frequency.Factors
#print axioms ArithmeticLocalization.Frequency.Factors.approximate
