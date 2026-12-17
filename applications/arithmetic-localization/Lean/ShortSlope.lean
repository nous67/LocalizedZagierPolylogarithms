import DifferenceBudget

/-! A pointwise inverse statement for the finite polynomial kernel.
The displacement is in trace-dual coordinates at the actual scale Y. -/

noncomputable section
open NumberField Finset Real Filter WeightFive.FourierCount TraceCenter
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
namespace ArithmeticLocalization.Frequency.Inverse
variable {F : Type} [Field F] [NumberField F]

open ArcHeight TraceLift
variable {R V C Y U q : ℝ} {M : ℕ} {a : 𝓞 F}

def Fit (a : 𝓞 F) (Y R V U : ℝ) :=
  ∀ v : InfinitePlace F,
    Y * width F ≤ ‖v.embedding (algebraMap (𝓞 F) F a)‖ * (R * V * U)

theorem slope (α : UnitAddTorus (Axis F)) (D : Finset (𝓞 F))
    (hr : 1 ≤ R) (hv : 1 ≤ V) (hu : V^2 ≤ U) (hy : 0 < Y)
    (hM : Module.finrank ℚ F < M) (hc : 0 ≤ C)
    (hne : a ≠ 0) (ha : Fit a Y R V U)
    (hb : ∀ w ∈ D, ∀ v : InfinitePlace F, ‖v.embedding (algebraMap (𝓞 F) F w)‖ ≤ R * V)
    (hq : 2 * C * 3^M * budget F R < q)
    (hm : ∀ f : 𝓞 F → Axis F, q ≤ C *
      ∑ w ∈ D, (3/(1+U*ChordLift.defect a α w (f w)))^M) :
    ∃ (θ : F) (β : Axis F → ℝ), α = TorusBox.scaled (center F θ) Y β ∧
      q * ((Ideal.absNorm (reduced F θ a) : ℝ) * volume F β) ≤
        2 * C * 3^M * budget F R * V^Module.finrank ℚ F := by
  have hv' := zero_lt_one.trans_le hv
  have hr' := zero_lt_one.trans_le hr
  have hu' : 0 < U := lt_of_lt_of_le (by positivity) hu
  have hw := width_nonneg F
  obtain ⟨z,f,l,hz,_,hl,he⟩ := ChordLift.approximate a α
  let δ := fun w => ChordLift.defect a α w (f w)
  have hd (w) : 0 ≤ δ w := norm_nonneg _
  have hd' (w) := mul_nonneg hu'.le (hd w)
  obtain ⟨small,gap⟩ := discard D hr hv hM.le hc hq hb
  have ht := Bilinear.mass D _ hd' M hv'.le hc (hm f) small
  obtain ⟨θ,hs,_⟩ := SlopeCount.center F D _ hd' M hv'.le hc (hm f) small l
    (lift F z) hne (by positivity) (by positivity) gap (fun w _ => hl w) hb (by
      intro w h v
      have he' : δ w * V^2 ≤ V := by
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_right hu (hd w)).trans (mem_filter.mp h).2.2
      have hδ : δ w ≤ 1/V := by
        rw [le_div_iff₀ hv']
        apply (mul_le_mul_iff_left₀ hv').mp
        rwa [one_mul,mul_assoc,← sq]
      exact (he w v).trans ((mul_le_mul_of_nonneg_left hδ hw).trans_eq (by ring)))
  let β := Y • (z - coord F θ)
  refine ⟨θ,β,(translate F θ α z hz hy.ne').symm,?_⟩
  have hp := weighted hy hr' hv' hu' z θ a (Bilinear.good D (fun w => U * δ w) V)
    l δ hM (fun v => ⟨norm_pos_iff.mpr ((map_ne_zero_iff _ v.embedding.injective).mpr
      ((map_ne_zero_iff _ RingOfIntegers.coe_injective).mpr hne)),ha v⟩)
    (fun w h => (mem_filter.mp h).2.1) hd (fun w h => hb w (mem_filter.mp h).1)
    (fun w h => (hs w h).1) (fun w h => (hs w h).2.1) he
  have hn : 0 < (Ideal.absNorm (reduced F θ a) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (reduced_ne F θ a)))
  have h := ht.trans (mul_le_mul_of_nonneg_left hp (by positivity))
  rw [← mul_div_assoc] at h
  let d := Module.finrank ℚ F
  calc
    _ ≤ _ := (le_div_iff₀ (mul_pos hn (zero_lt_one.trans_le (volume_one F β)))).mp h
    _ = 2 * C * 3^M * (2 * 8^d * R^d) * V^d := by dsimp only [d]; rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)) (by positivity)

end ArithmeticLocalization.Frequency.Inverse
#print axioms ArithmeticLocalization.Frequency.Inverse.slope
