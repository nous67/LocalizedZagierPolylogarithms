import LocalSquares
import CanonicalArcs
import PacketFar

/-! The complementary factor of a denominator is large outside the
full arcs. This proves the bound needed for the first block on each
group using only the two other gcds as labels. -/
noncomputable section
open NumberField Finset WeightFive.FourierCount TorusMultiply TraceCenter
open scoped Classical
set_option maxHeartbeats 2100000
namespace ArithmeticLocalization.Frequency.Lifts
variable {F : Type} [Field F] [NumberField F] {A : 𝓞 F} {Y H : ℝ}
    {β γ : Space F} {u v : F}

open ArcHeight
variable {e : MainData.Coeff F} {R U f : ℝ}

theorem inside {θ : F} (h : level θ ∈ (Canonical.full e R Y).selected β) :
    TorusBox.scaled (center F θ) Y β ∈ (Canonical.full e R Y).region := by
  obtain ⟨hq,hβ⟩ := mem_filter.mp h
  let a := Canonical.full e R Y
  have hθ : center F θ ∈ TorusSum.finiteCenters (a.ne _ hq) :=
    (TorusSum.mem_finiteCenters _ _).mpr rfl
  let i : TorusUnion.Index a.ne := ⟨⟨level θ,hq⟩,⟨center F θ,hθ⟩⟩
  exact Set.mem_iUnion.mpr ⟨i,β,hβ,rfl⟩

theorem positive (θ : F) (x : 𝓞 F) :
    0 < (Ideal.absNorm (divisor F θ x) : ℝ) :=
  zero_lt_one.trans_le (Canonical.norm_one
    (ne_bot_of_le_ne_bot (TraceCenter.nonzero F θ) le_sup_left))

theorem outside {θ : F} (hr : 0 < R)
    (ho : TorusBox.scaled (center F θ) Y β ∉ (Canonical.full e R Y).region) :
    (Ideal.absNorm (divisor F θ e.b) : ℝ) * Ideal.absNorm (divisor F θ e.c) * R *
      Ideal.absNorm (divisor F θ e.a) ≤ ArcHeight.size F θ β := by
  obtain ⟨D,hD⟩ := PacketFar.factor θ e.ab e.ac e.bc
  have hq : level θ ∣ D * Ideal.span {e.a} * Ideal.span {e.b} * Ideal.span {e.c} := by
    unfold level
    conv_lhs => rw [hD.eq]
    exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul dvd_rfl
      (Ideal.dvd_iff_le.mpr le_sup_right)) (Ideal.dvd_iff_le.mpr le_sup_right))
        (Ideal.dvd_iff_le.mpr le_sup_right)
  have hd : R ≤ (Ideal.absNorm D : ℝ) * ArcHeight.volume F β := by
    by_contra! ht
    exact ho (inside (Canonical.admits hr (TraceCenter.nonzero F θ) hD.ne hq ht.le))
  unfold ArcHeight.size divisor
  rw [hD.norm]
  push_cast
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity))
    (by positivity)).trans_eq (by ring)

theorem first {θ : F} (hr : 0 < R) (hu : 0 ≤ U)
    (ho : TorusBox.scaled (center F θ) Y β ∉ (Canonical.full e R Y).region)
    (hf : f * ArcHeight.size F θ β ≤ U * Ideal.absNorm (divisor F θ e.a)) :
    f ≤ U / ((Ideal.absNorm (divisor F θ e.b) : ℝ) * Ideal.absNorm (divisor F θ e.c) * R) := by
  have hsize := zero_lt_one.trans_le (ArcHeight.size_one F θ β)
  refine ((le_div_iff₀ hsize).mpr hf).trans ?_
  rw [div_le_div_iff₀ hsize (mul_pos (mul_pos (positive θ e.b) (positive θ e.c)) hr)]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (outside hr ho) hu)

end ArithmeticLocalization.Frequency.Lifts
#print axioms ArithmeticLocalization.Frequency.Lifts.first
