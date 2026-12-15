import TileScales

/-! # Quantitative decay after mixing the tile laws

The two geometric errors are absorbed by asking for one additional
unit of exponential precision. The factor M^d cancels from the atom
cap against the upper bound on a tile's continuous mass.
-/
noncomputable section
open Filter Real
namespace TileDecay

theorem bounds (d m : ℕ) (hm : 0 < m) {A D : ℝ} (ha : 0 ≤ A) (hd : 0 ≤ D) :
    ∀ᶠ t : ℕ in Filter.atTop,
      let H := TileScales.height t
      let M := (TileScales.side d t : ℝ)
      let h := M/H
      let L := exp (t:ℝ)
      let cap := 2*L*(m:ℝ)^((10*d+1)*t)/M^d
      D*h ≤ 1/2 ∧ exp (-(A+1)*t) + D*h + D*h ≤ exp (-A*t) ∧
      (2*D*h^d)*cap ≤ exp ((((10*(d:ℝ)+1)*Real.log m)+2)*t) / H^d := by
  filter_upwards [TileScales.side_bounds d (A+1),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (4*D))]
    with t hs ht
  obtain ⟨_,_,_,hM,hmesh⟩ := hs
  let M := (TileScales.side d t : ℝ)
  let H := TileScales.height t
  let h := M/H
  have hh : 0 < H := exp_pos _
  have h₁ : 1 + 2*D ≤ exp (t:ℝ) :=
    (show 1 + 2*D ≤ (t:ℝ)+1 by linarith only [ht,hd]).trans (Real.add_one_le_exp _)
  have h₂ : exp (-(A+1)*t) + D*h + D*h ≤ exp (-A*t) := by
    have hD : D*h ≤ D*exp (-(A+1)*t) := mul_le_mul_of_nonneg_left hmesh hd
    calc
      _ ≤ (1+2*D) * exp (-(A+1)*t) := by linarith only [hD]
      _ ≤ exp t * exp (-(A+1)*t) := mul_le_mul_of_nonneg_right h₁ (exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  refine ⟨?_,h₂,?_⟩
  · have he : exp (-A*t) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (Nat.cast_nonneg _))
    change D*h ≤ 1/2
    linarith only [h₂.trans he, exp_pos (-(A+1)*t)]
  · have h4 : 4*D ≤ exp (t:ℝ) := (show 4*D ≤ (t:ℝ)+1 by linarith only [ht]).trans
      (Real.add_one_le_exp _)
    have hp : 0 < (m:ℝ) := by exact_mod_cast hm
    have hM' : 0 < M := hM
    let k := (10*d+1)*t
    calc
      _ = 4*D * (exp (t:ℝ)*(m:ℝ)^k) / H^d := by
        change (2*D*(M/H)^d)*(2*exp (t:ℝ)*(m:ℝ)^k/M^d) = _
        rw [div_pow]
        field_simp
        ring
      _ ≤ exp (t:ℝ) * (exp (t:ℝ)*(m:ℝ)^k) / H^d :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h4 (by positivity)) (by positivity)
      _ = _ := by
        have hk : (m:ℝ)^k = exp ((k:ℝ)*Real.log m) := by
          rw [Real.exp_nat_mul,Real.exp_log hp]
        rw [hk, ← Real.exp_add, ← Real.exp_add]
        have hcast : (k:ℝ) = (10*(d:ℝ)+1)*(t:ℝ) := by simp [k]
        rw [hcast,show (t:ℝ) + (t + (10*(d:ℝ)+1)*t * Real.log m) =
            ((10*(d:ℝ)+1)*Real.log m+2)*t by ring]

end TileDecay
#print axioms TileDecay.bounds
