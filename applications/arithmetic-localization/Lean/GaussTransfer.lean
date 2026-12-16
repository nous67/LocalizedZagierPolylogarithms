import UnitParseval
import LocalEuler

/-! Equation (38) in Arithmetic Localization and the corresponding identity
in Common Prime Cutoff. The sample weight may include the entire smooth
test and archimedean phase. -/
noncomputable section
open Finset
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1600000

namespace ArithmeticLocalization.Units
variable {R : Type*} [CommRing R] [Fintype R]

variable {ι : Type*} [Fintype ι] (x : ι → Rˣ) (w : ι → ℂ)
    (ψ : AddChar R ℂ)

def sample (θ : AddChar R ℂ) : ℂ := ∑ i, w i * θ (x i)

def moment (χ : MulChar R ℂ) : ℂ := ∑ i, w i * conj (χ (x i))

def main (θ : AddChar R ℂ) : ℂ := LocalEuler.avg θ 1 * ∑ i, w i

theorem principal (θ : AddChar R ℂ) :
    LocalEuler.avg θ 1 = gaussSum (1 : MulChar R ℂ) θ / (Fintype.card Rˣ : ℂ) := by
  have h (a : R) : (if IsUnit a then (1 : ℂ) else 0) = (1 : MulChar R ℂ) a := by
    split_ifs with ha
    · obtain ⟨u,rfl⟩ := ha
      rw [MulChar.one_apply_coe]
    · rw [MulChar.map_nonunit _ ha]
  unfold LocalEuler.avg
  simp_rw [h, MulChar.sum_one_eq_card_units, one_mul]
  congr 1
  unfold gaussSum
  refine sum_congr rfl fun a _ => ?_
  rw [← h, ite_mul, one_mul, zero_mul]

theorem invariant (u : Rˣ) : LocalEuler.avg (ψ.mulShift u) 1 = LocalEuler.avg ψ 1 := by
  have h := gaussSum_mulShift (1 : MulChar R ℂ) ψ u
  rw [MulChar.one_apply_coe, one_mul] at h
  rw [principal, principal, h]

theorem twist (χ : MulChar R ℂ) (u : Rˣ) :
    (∑ v : Rˣ, (ψ.mulShift v) u * χ v) = conj (χ u) * gaussSum χ ψ := by
  have h : gaussSum χ (ψ.mulShift u) = conj (χ u) * gaussSum χ ψ := by
    change _ = star (χ u) * _
    rw [MulChar.star_apply', ← gaussSum_mulShift χ ψ u, ← mul_assoc,
      ← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply_coe, one_mul]
  rw [← h, gaussSum]
  refine Fintype.sum_of_injective Units.val Units.val_injective _ _ ?_ ?_
  · intro r hr
    rw [χ.map_nonunit (fun ⟨a,ha⟩ => hr ⟨a,ha⟩), zero_mul]
  · intro v
    rw [AddChar.mulShift_apply, AddChar.mulShift_apply, mul_comm (v : R), mul_comm]

theorem diagonal (χ : MulChar R ℂ) :
    transform (fun u : Rˣ => sample x w (ψ.mulShift u)) χ =
      moment x w χ * gaussSum χ ψ := by
  simp only [transform, sample, sum_mul]
  rw [sum_comm, moment, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [mul_assoc, ← mul_sum, twist]

theorem centered (χ : MulChar R ℂ) :
    transform (fun u : Rˣ => sample x w (ψ.mulShift u) - main w (ψ.mulShift u)) χ =
      if χ = 1 then 0 else moment x w χ * gaussSum χ ψ := by
  have hχ : (∑ u : Rˣ, χ u) = ∑ r, χ r :=
    Fintype.sum_of_injective Units.val Units.val_injective _ _
      (fun _ hr => χ.map_nonunit (fun ⟨a,ha⟩ => hr ⟨a,ha⟩)) (fun _ => rfl)
  unfold transform
  simp only [main, invariant, sub_mul, sum_sub_distrib]
  rw [← mul_sum, hχ]
  change transform _ χ - _ = _
  rw [diagonal]
  split_ifs with h
  · subst χ
    rw [MulChar.sum_one_eq_card_units, principal]
    simp only [moment, MulChar.one_apply_coe, map_one, mul_one]
    have hp : (Fintype.card Rˣ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp
    ring
  · rw [MulChar.sum_eq_zero_of_ne_one h, mul_zero, sub_zero]

theorem shifts (hp : ψ.IsPrimitive) (f : AddChar R ℂ → ℝ) :
    (∑ θ : AddChar R ℂ with θ.IsPrimitive, f θ) = ∑ u : Rˣ, f (ψ.mulShift u) := by
  have hb : Function.Bijective ψ.mulShift :=
    (Fintype.bijective_iff_injective_and_card ψ.mulShift).2
      ⟨AddChar.to_mulShift_inj_of_isPrimitive hp, AddChar.card_eq.symm⟩
  symm
  refine sum_bij (fun u _ => ψ.mulShift u) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u _
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro a ha he
    have he' : ψ.mulShift ((u : R) * a) = 1 := by
      ext z
      simpa only [AddChar.mulShift_apply, mul_assoc] using DFunLike.congr_fun he z
    apply hp _ he'
    exact fun h => ha (u.isUnit.mul_left_cancel (h.trans (mul_zero _).symm))
  · exact fun _ _ _ _ he => Units.val_injective (hb.injective he)
  · intro θ hθ
    obtain ⟨r,rfl⟩ := hb.surjective θ
    obtain ⟨u,rfl⟩ : IsUnit r := by
      by_contra hr
      exact AddChar.not_isPrimitive_mulShift ψ hr (mem_filter.mp hθ).2
    exact ⟨u, mem_univ _, rfl⟩

theorem identity [Fintype (MulChar R ℂ)] (hp : ψ.IsPrimitive) :
    (∑ θ : AddChar R ℂ with θ.IsPrimitive, ‖sample x w θ - main w θ‖ ^ 2) =
      ∑ χ : MulChar R ℂ with χ ≠ 1,
        ‖gaussSum χ ψ‖ ^ 2 / (Fintype.card Rˣ : ℝ) * ‖moment x w χ‖ ^ 2 := by
  rw [shifts ψ hp]
  have h := parseval (fun u : Rˣ => sample x w (ψ.mulShift u) - main w (ψ.mulShift u))
  have hφ : (Fintype.card Rˣ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ hφ
  rw [← h, mul_sum, sum_filter]
  refine sum_congr rfl fun χ _ => ?_
  rw [centered]
  by_cases he : χ = 1
  · simp [he]
  simp only [he, ne_eq, not_false_eq_true, if_true, if_false, norm_mul, mul_pow]
  field_simp

end ArithmeticLocalization.Units
#print axioms ArithmeticLocalization.Units.identity
