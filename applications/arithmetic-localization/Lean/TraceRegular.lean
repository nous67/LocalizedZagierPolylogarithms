import RationalTorus

/-! Regular full arcs under the degree-independent condition
Y^d ≥ X^(7K+5), the same one used for the local square integrals. -/

noncomputable section
open NumberField Finset Real Filter WeightFive.FourierCount TraceCenter
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
namespace ArithmeticLocalization.Frequency.TraceArcs
variable {F : Type} [Field F] [NumberField F]

open TraceLift Canonical

theorem scale (F : Type) [Field F] [NumberField F] {K : ℝ} (hk : 0 ≤ K) (B : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, 0 < Y → X^(7*K+5) ≤ Y^Module.finrank ℚ F →
      2 * (lowerWidth F * (log X)^B) < Y := by
  let d := Module.finrank ℚ F
  filter_upwards [log_power (B*d),eventually_gt_atTop ((2*lowerWidth F)^d),
    eventually_ge_atTop 1,tendsto_log_atTop.eventually (eventually_gt_atTop 0)]
    with X hl hw hx hlog Y hy hg
  by_contra! hn
  have hx' := zero_lt_one.trans_le hx
  apply (lt_irrefl (Y^d))
  calc
    _ ≤ (2 * (lowerWidth F * (log X)^B))^d := pow_le_pow_left₀ hy.le hn _
    _ = (2 * lowerWidth F)^d * (log X)^(B*d) := by
      rw [← mul_assoc,mul_pow,Real.rpow_mul_natCast hlog.le]
    _ < X * X := (mul_lt_mul_of_pos_right hw (by positivity)).trans_le (mul_le_mul_of_nonneg_left hl hx'.le)
    _ = X^(2:ℝ) := by norm_num; ring
    _ ≤ X^(7*K+5) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    _ ≤ _ := hg

theorem regular (F : Type) [Field F] [NumberField F] {K B : ℝ} (hk : 0 ≤ K) (hb : 0 ≤ B) :
    ∀ᶠ X : ℝ in atTop, ∀ (e : MainData.Coeff F) (Y : ℝ), 0 < Y →
      size e ≤ X^(3*K) → X^(7*K+5) ≤ Y^Module.finrank ℚ F →
      (full e ((log X)^B) Y).Regular := by
  filter_upwards [scale F hk B,Lifts.scale_gap (F := F) K,log_power B,
    eventually_ge_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with X hs hg hl hx hlog e Y hy he hY
  let L := (log X)^B
  have hx' := zero_lt_one.trans_le hx
  have hL := Real.one_le_rpow hlog hb
  have h₁ := one_le_mul_of_one_le_of_one_le hL (size_one e)
  have hw := hs Y hy hY
  have hg' := hg (1 : 𝓞 F) Y hy hY (by simpa [Lifts.norm] using Real.one_le_rpow hx hk)
  refine ⟨hy,fun q _ => compact q,fun q _ b h j =>
    (Real.norm_eq_abs _).symm.le.trans_lt ((norm_le_pi_norm b j).trans_lt
      ((Canonical.radius h).trans_lt (show lowerWidth F * (log X)^B < Y/2 by linarith))),?_⟩
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,eq⟩
  have ne (k : TorusUnion.Index (full e L Y).ne) :
      TorusExact.conductor (TorusUnion.point k) ≠ ⊥ := by
    rw [TorusUnion.exact_level]
    exact (full e L Y).ne _ k.1.property
  have bound' (k : TorusUnion.Index (full e L Y).ne) (b : Space F)
      (h : b ∈ (full e L Y).A k.1.val) :
      (Ideal.absNorm (TorusExact.conductor (TorusUnion.point k)) : ℝ) *
        ArcHeight.volume F b ≤ X^(3*K+2) := by
    rw [TorusUnion.exact_level]
    have hn := ((TileIndex.mem F (zero_lt_one.trans_le h₁) _).mp k.1.property).2
    calc
      _ ≤ L * size e * L := mul_le_mul hn (Canonical.bound h)
        (zero_le_one.trans (ArcHeight.volume_one F b)) (zero_le_one.trans h₁)
      _ ≤ X * X^(3*K) * X := mul_le_mul (mul_le_mul hl he
        (zero_le_one.trans (size_one e)) hx'.le) hl (zero_le_one.trans hL) (by positivity)
      _ = _ := by rw [Real.rpow_add hx']; norm_num; ring
  exact hij (TorusUnion.injective _ (same (ne i) (ne j) hy (by positivity)
    (bound' i u hu) (bound' j v hv) hg' eq.symm))

end ArithmeticLocalization.Frequency.TraceArcs
#print axioms ArithmeticLocalization.Frequency.TraceArcs.regular
