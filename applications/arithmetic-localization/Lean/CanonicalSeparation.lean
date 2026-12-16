import CanonicalArcs
import ConductorRange

/-! An alternative separation argument for the full arcs. For the
applications with freely chosen block length, take r large relative to
the field degree as well. This allows integer annihilators on the torus. -/
noncomputable section
open Filter Finset NumberField Real TorusExact TraceLift
open scoped Classical Topology
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 220000
namespace ArithmeticLocalization.Frequency.Canonical
variable {F : Type} [Field F] [NumberField F] {L Y : ℝ} {e : MainData.Coeff F}
    {q : Ideal (𝓞 F)} {b : Space F}

theorem regular (hl : 1 ≤ L)
    (gap : 2 * (lowerWidth F * L) * (L * size e)^2 < Y) :
    (full e L Y).Regular := by
  have hr := mul_nonneg (lowerWidth_nonneg F) (zero_le_one.trans hl)
  have hx := one_le_mul_of_one_le_of_one_le hl (size_one e)
  have hs : 2 * (lowerWidth F * L) < Y :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hx)).trans_lt gap
  have hy : 0 < Y := lt_of_le_of_lt (by positivity) hs
  have coord {q : Ideal (𝓞 F)} {b : Space F}
      (hb : b ∈ (full e L Y).A q) (j) : |b j| ≤ lowerWidth F * L :=
    (Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm b j).trans (radius hb))
  refine ⟨hy,fun q _ => compact q,fun q _ b hb j =>
    (coord hb j).trans_lt (show lowerWidth F * L < Y/2 by linarith),?_⟩
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
  have ne (k : TorusUnion.Index (full e L Y).ne) :
      TorusExact.conductor (TorusUnion.point k) ≠ ⊥ := by
    rw [TorusUnion.exact_level]
    exact (full e L Y).ne _ k.1.property
  have norm (k : TorusUnion.Index (full e L Y).ne) :
      (Ideal.absNorm (TorusExact.conductor (TorusUnion.point k)) : ℝ) ≤ L * size e := by
    rw [TorusUnion.exact_level]
    exact ((TileIndex.mem F (zero_lt_one.trans_le hx) _).mp k.1.property).2
  have heq := TorusSeparation.unique hx hr hy gap (ne i) (norm i) (ne j) (norm j)
    (β := u) (γ := v) (coord hu) (coord hv) he.symm
  exact hij (TorusUnion.injective _ heq.1)

theorem eventual (F : Type) [Field F] [NumberField F] {B : ℝ} (hb : 0 ≤ B) (K : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ (e : MainData.Coeff F) (Y : ℝ), size e ≤ X^(3*K) →
      X^(6*K+4) ≤ Y → (full e ((log X)^B) Y).Regular := by
  filter_upwards [eventually_gt_atTop (2 * lowerWidth F), log_power B,
    eventually_gt_atTop 0, tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
      with X hw hl hx hlog e Y hn hy
  have h₁ := Real.one_le_rpow hlog hb
  have h₂ := zero_lt_one.trans_le h₁
  have h₃ := zero_lt_one.trans_le (size_one e)
  have h₄ := lowerWidth_nonneg F
  apply regular h₁
  calc
    _ = (2 * lowerWidth F) * ((log X)^B)^3 * (size e)^2 := by ring
    _ < X * ((log X)^B)^3 * (size e)^2 := by gcongr
    _ ≤ X * X^3 * (X^(3*K))^2 := by gcongr
    _ = X^(6*K+4) := by
      rw [← Real.rpow_mul_natCast hx.le, show X * X^3 = X^(4:ℝ) by
        norm_num; ring, ← Real.rpow_add hx]
      congr 1
      push_cast
      ring
    _ ≤ Y := hy

end ArithmeticLocalization.Frequency.Canonical
#print axioms ArithmeticLocalization.Frequency.Canonical.regular
#print axioms ArithmeticLocalization.Frequency.Canonical.eventual
