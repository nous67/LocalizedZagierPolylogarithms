import ZagierLiterature

/-!
# Changing the normalization of the Borel determinant

Write n = i+2, d = [F:ℚ], r = number of retained places. The exponent
n*d-r in Kupers, Rudenko and Sierra (26) becomes n*(d-r) in the real or imaginary coordinates
of the Beilinson regulator. We isolate the column change as a hypothesis.
The absolute determinant version also allows a rational change of lattice.
-/
noncomputable section
open NumberField Module PeriodCriterion ZagierIntegral
open scoped Classical
namespace BBDR
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 4200

theorem retained_le_degree (F : Type) [Field F] [NumberField F] (m : ℕ) :
    Fintype.card (Place F m) ≤ finrank ℚ F := by
  rw [card_places, ← InfinitePlace.card_add_two_mul_card_eq_rank]
  split <;> omega

theorem borel_exponent (i d r : ℕ) (h : r ≤ d) :
    (i+2) * d - r = (i+2) * (d-r) + (i+1) * r := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  exact Nat.sub_eq_of_eq_add (by ring)

/-- The power of two left over after the period twists and division by two
per column is 2^(i*r). Its exponent can be zero, in particular for r = 0. -/
theorem borel_scalar (i d r : ℕ) (h : r ≤ d) :
    Real.pi ^ ((i+2) * (d-r)) * (((2 * Real.pi) ^ (i+1) / 2) ^ r) =
      (2:ℝ) ^ (i*r) * Real.pi ^ ((i+2) * d - r) := by
  have hc : (2 * Real.pi) ^ (i+1) / 2 = 2^i * Real.pi ^ (i+1) := by
    rw [mul_pow, pow_succ (2:ℝ)]
    ring
  rw [hc, mul_pow, ← pow_mul, ← pow_mul, borel_exponent i d r h, pow_add]
  ring

variable (F : Type) [Field F] [NumberField F] (i : ℕ) (R : Input F i)
    (B : Place F (i+2) → Reg F i)

/-- A Borel formula in normalized coordinates, with exponent n*d-r. -/
def borelVolume : Prop :=
  ∃ q : ℚ, q ≠ 0 ∧
    (dedekindZeta F (↑(i+2:ℕ))).re * Real.sqrt |(NumberField.discr F : ℝ)| =
      (q:ℝ) * Real.pi ^ ((i+2) * finrank ℚ F - Fintype.card (Place F (i+2))) *
        |(basis F i).det B|

/-- A determinant comparison suffices, including when the two bases of
the rational target differ by a rational matrix. -/
theorem Input.volume_iff_borel_of_det (u : ℚ) (hu : u ≠ 0)
    (hdet : |(basis F i).det (fun j => project F i (R.regulator (R.k j)))| =
      (u:ℝ) * (((2 * Real.pi) ^ (i+1) / 2) ^ Fintype.card (Place F (i+2))) *
        |(basis F i).det B|) :
    R.volume F i ↔ borelVolume F i B := by
  let r := Fintype.card (Place F (i+2))
  let d := finrank ℚ F
  let a : ℚ := u * 2^(i*r)
  have ha : a ≠ 0 := mul_ne_zero hu (pow_ne_zero _ (by norm_num))
  have he (q : ℚ) :
      (q:ℝ) * Real.pi ^ ((i+2) * (d-r)) *
        |(basis F i).det (fun j => project F i (R.regulator (R.k j)))| =
      ((q*a:ℚ):ℝ) * Real.pi ^ ((i+2) * d - r) * |(basis F i).det B| := by
    rw [hdet]
    unfold a
    push_cast
    have hscale := borel_scalar i d r (retained_le_degree F (i+2))
    change (q:ℝ) * Real.pi ^ ((i+2) * (d-r)) * ((u:ℝ) *
      ((2 * Real.pi) ^ (i+1) / 2) ^ r * |(basis F i).det B|) = _
    linear_combination (q:ℝ) * (u:ℝ) * |(basis F i).det B| * hscale
  constructor
  · rintro ⟨q,hq,h⟩
    exact ⟨q*a,mul_ne_zero hq ha,h.trans (he q)⟩
  · rintro ⟨q,hq,h⟩
    refine ⟨q/a,div_ne_zero hq ha,?_⟩
    have hdiv := he (q/a)
    rw [div_mul_cancel₀ q ha] at hdiv
    exact h.trans hdiv.symm

theorem Input.volume_iff_borel
    (hc : ∀ j, project F i (R.regulator (R.k j)) =
      ((2 * Real.pi) ^ (i+1) / 2) • B j) :
    R.volume F i ↔ borelVolume F i B := by
  apply R.volume_iff_borel_of_det F i B 1 one_ne_zero
  rw [funext hc, IntegralCycles.det_scaled (basis F i) B
    (fun _ => (2 * Real.pi) ^ (i+1) / 2), Finset.prod_const, Finset.card_univ,
    abs_mul, abs_of_pos (by positivity : 0 <
      ((2 * Real.pi) ^ (i+1) / 2) ^ Fintype.card (Place F (i+2))), Rat.cast_one, one_mul]

theorem Input.volume_of_borel
    (hc : ∀ j, project F i (R.regulator (R.k j)) =
      ((2 * Real.pi) ^ (i+1) / 2) • B j)
    (q : ℚ) (hq : q ≠ 0)
    (hz : (dedekindZeta F (↑(i+2:ℕ))).re * Real.sqrt |(NumberField.discr F : ℝ)| =
      (q:ℝ) * Real.pi ^ ((i+2) * finrank ℚ F - Fintype.card (Place F (i+2))) *
        |(basis F i).det B|) :
    R.volume F i :=
  (R.volume_iff_borel F i B hc).mpr ⟨q,hq,hz⟩

end BBDR

#print axioms BBDR.retained_le_degree
#print axioms BBDR.borel_exponent
#print axioms BBDR.borel_scalar
#print axioms BBDR.Input.volume_iff_borel_of_det
#print axioms BBDR.Input.volume_iff_borel
#print axioms BBDR.Input.volume_of_borel

