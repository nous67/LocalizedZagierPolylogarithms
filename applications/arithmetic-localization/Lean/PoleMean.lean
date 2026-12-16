import PoleShifts

/-! Combining the individual shifts without imposing any hypothesis
on the prime or ramification. Nonunits are removed exactly as in §4. -/
noncomputable section
open IsDedekindDomain Finset
open scoped Classical
set_option maxHeartbeats 2500000
namespace ArithmeticLocalization.PrimePower
variable {R S : Type*} [CommRing R] [CommRing S]

open NumberField Ring
variable {ι : Type*} [Fintype ι]

def wave (s : ι → R) (f : ι → R → ℂ) (x : R) :=
  if ∀ i, IsUnit (x+s i) then ∏ i, f i (x+s i) else 0

theorem wave_units {s : ι → R} {f : ι → R → ℂ} {x : R} (h : wave s f x ≠ 0) :
    ∀ i, IsUnit (x+s i) := by
  by_contra hh
  exact h (if_neg hh)

theorem wave_norm (s : ι → R) (f : ι → R → ℂ) (hf : ∀ i y, ‖f i y‖ ≤ 1) (x : R) :
    ‖wave s f x‖ ≤ 1 := by
  unfold wave
  split
  · rw [norm_prod]
    exact prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => hf i _)
  · simp

omit [Fintype ι] in
theorem phase_sum (ψ : AddChar S ℂ) (z : ι → S) (s : Finset ι) :
    ψ (∑ j ∈ s, z j) = ∏ j ∈ s, ψ (z j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, ψ.map_add_eq_mul, ih]

theorem shift_wave {π : R →+* S} (B : Band π)
    (s : ι → R) (f : ι → R → ℂ) (ψ : AddChar S ℂ) (g : ι → R → S)
    (he : ∀ i x, IsUnit x → ∀ h, f i (x+B.u h) = f i x * ψ (g i x * h))
    (x : R) (h : S) :
    wave s f (x+B.u h) = wave s f x * ψ ((∑ i, g i (x+s i)) * h) := by
  have hu : (∀ i, IsUnit (x + B.u h + s i)) ↔ ∀ i, IsUnit (x + s i) := by
    apply forall_congr'
    intro i
    rw [add_right_comm, B.iff_unit]
  unfold wave
  rw [if_congr hu rfl rfl]
  split
  next hv =>
    rw [sum_mul, phase_sum, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by rw [add_right_comm, he i _ (hv i)]
  · rw [zero_mul]

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    {d m t a b D : ℕ}

abbrev residue (v : HeightOneSpectrum (𝓞 F)) (r : ℕ) := 𝓞 F ⧸ (v.asIdeal^r)

theorem poles (hm : 0 < m) (hd : 0 < D)
    {s w : ι → 𝓞 F} {i : ι} (hi : s i = 0) (hw : w i ∉ v.asIdeal^(a+1))
    (hs : ∀ j, j ≠ i → s j ∉ v.asIdeal^(b+1))
    (budget : a + (Fintype.card ι - 1)*((t+1)*b) < (m+1)/2)
    (degree : (t+1)*(Fintype.card ι - 1) ≤ D)
    [Fintype (residue v (d+m))] [Fintype (residue v m)]
    (f : ι → residue v (d+m) → ℂ) (hf : ∀ i y, ‖f i y‖ ≤ 1)
    (B : Band (Ideal.Quotient.factor
      (Ideal.pow_le_pow_right (I := v.asIdeal) (Nat.le_add_left m d))))
    (ψ : AddChar (residue v m) ℂ) (hp : ψ.IsPrimitive)
    (step : ∀ i x, IsUnit x → ∀ h, f i (x+B.u h) = f i x *
      ψ (Ideal.Quotient.mk _ (w i) *
      (Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := v.asIdeal) (Nat.le_add_left m d))
        (inverse x))^(t+1) * h)) :
    ‖∑ x, wave (fun j => Ideal.Quotient.mk _ (s j)) f x‖ /
      (Ideal.absNorm v.asIdeal : ℝ)^(d+m) ≤ D / (Ideal.absNorm v.asIdeal : ℝ)^(m ⌈/⌉ (2*D)) := by
  let π := Ideal.Quotient.factor
    (Ideal.pow_le_pow_right (I := v.asIdeal) (Nat.le_add_left m d))
  let sh := fun j => Ideal.Quotient.mk (v.asIdeal^(d+m)) (s j)
  refine stationary v hm (Nat.le_add_left _ d) hd hi hw hs budget degree
    (wave sh f) (wave_norm _ _ hf) ψ hp B.u
    (fun x j => π (inverse (x + sh j))) ?_ ?_
  · intro y hy j
    have hu := wave_units hy j
    have he := congrArg π (inverse_mul_cancel _ hu)
    rw [map_mul, map_one] at he
    unfold sh at *
    rw [← Ideal.Quotient.factor_mk (Ideal.pow_le_pow_right
      (I := v.asIdeal) (Nat.le_add_left m d)) (y + s j), map_add (Ideal.Quotient.mk _)]
    exact he
  · exact shift_wave B sh f ψ
      (fun j x => Ideal.Quotient.mk _ (w j) * π (inverse x)^(t+1)) step

end ArithmeticLocalization.PrimePower
#print axioms ArithmeticLocalization.PrimePower.poles
