import CommonBalanced

/-! Concrete rational input set for Theorem 1.1, using the reduced
numerator and denominator and the ordinary finite valuations. -/
open ArithmeticLocalization
open scoped Classical
noncomputable section
namespace CommonPrimeCutoff.Padding
set_option maxHeartbeats 1300000
variable {ι : Type} {X B n : ℕ}

def Smooth (X a : ℕ) : Prop := 0 < a ∧ ∀ q : ℕ, q.Prime → q ∣ a → q ≤ X

theorem Smooth.mul {a b : ℕ} (ha : Smooth X a) (hb : Smooth X b) : Smooth X (a*b) :=
  ⟨mul_pos ha.1 hb.1,fun q hq h => (hq.dvd_mul.mp h).elim (ha.2 q hq) (hb.2 q hq)⟩

theorem Smooth.prod {I : Type} {f : I → ℕ} (s : Finset I) (h : ∀ i ∈ s, Smooth X (f i)) :
    Smooth X (∏ i ∈ s, f i) := by
  refine ⟨Finset.prod_pos (fun i hi => (h i hi).1),fun q hq he => ?_⟩
  obtain ⟨i,hi,hq'⟩ := (hq.prime.dvd_finset_prod_iff _).mp he
  exact (h i hi).2 q hq hq'

theorem Admissible.smooth {p : ι → ℕ} {P : Finset ι} {a : Fin 3 → ℕ}
    (h : Admissible p P X B n a) (hpX : ∀ i, p i ≤ X) (j : Fin 3) : Smooth X (a j) := by
  refine ⟨h.pos j,fun q hq hd => ?_⟩
  obtain ⟨i,_,rfl⟩ := h.support j q hq hd
  exact hpX i

def height (x : ℚ) := max x.num.natAbs x.den

def isUnitAt (X : ℕ) (x : ℚ) : Prop :=
  x ≠ 0 ∧ ∀ q : ℕ, q.Prime → X < q → padicValRat q x = 0

theorem unit_ratio {a c : ℕ} (ha : Smooth X a) (hc : Smooth X c) :
    isUnitAt X ((a:ℚ) / c) := by
  have ha' : (a:ℚ) ≠ 0 := by exact_mod_cast ha.1.ne'
  have hc' : (c:ℚ) ≠ 0 := by exact_mod_cast hc.1.ne'
  refine ⟨div_ne_zero ha' hc',fun q hq hX => ?_⟩
  letI : Fact q.Prime := ⟨hq⟩
  rw [padicValRat.div ha' hc',padicValRat.of_nat,padicValRat.of_nat,
    padicValNat.eq_zero_of_not_dvd (fun hd => hX.not_ge (ha.2 q hq hd)),
    padicValNat.eq_zero_of_not_dvd (fun hd => hX.not_ge (hc.2 q hq hd)),sub_self]

theorem height_ratio {a c : ℕ} (hc : 0 < c) (h : a ≤ c) : height ((a:ℚ) / c) ≤ c := by
  let x := (a:ℚ) / c
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ 1 := by
    apply (div_le_one (by exact_mod_cast hc : (0:ℚ) < c)).mpr
    exact_mod_cast h
  have e : x.num ≤ (x.den : ℤ) := by
    have h' : (x.num : ℚ) ≤ (x.den : ℚ) := by
      rw [← Rat.den_mul_eq_num]
      exact mul_le_of_le_one_right (by positivity) hx'
    exact_mod_cast h'
  have hden : x.den ∣ c := by
    have he := Rat.den_dvd (a:ℤ) (c:ℤ)
    rw [Rat.divInt_eq_div,Int.cast_natCast,Int.cast_natCast] at he
    exact_mod_cast he
  have hh := Nat.le_of_dvd hc hden
  change max x.num.natAbs x.den ≤ c
  have hnum := Rat.num_nonneg.mpr hx
  omega

def Points (X H : ℕ) (η : ℝ) := {x : ℚ // 0 < x ∧ x < 1 ∧
  |(x:ℝ) - 1/2| < η ∧ isUnitAt X x ∧ isUnitAt X (1-x) ∧ height x ≤ H}

theorem ratio_point {a b c H : ℕ} {η : ℝ} (ha : Smooth X a) (hb : Smooth X b)
    (hc : Smooth X c) (e : a+b = c) (hη : |(((a:ℚ) / c : ℚ):ℝ) - 1/2| < η) (hH : c ≤ H) :
    ∃ x : Points X H η, x.val = (a:ℚ) / c ∧ 1 - x.val = (b:ℚ) / c := by
  have hc' : (0:ℚ) < c := by exact_mod_cast hc.1
  have he : 1 - (a:ℚ) / c = (b:ℚ) / c := by
    rw [← div_self hc'.ne',← sub_div]
    congr 1
    exact sub_eq_iff_eq_add'.mpr (by exact_mod_cast e.symm)
  have hab : a < c := by have := hb.1; omega
  refine ⟨⟨(a:ℚ) / c,div_pos (by exact_mod_cast ha.1) hc',
    (div_lt_one hc').mpr (by exact_mod_cast hab),hη,unit_ratio ha hc,?_,
    (height_ratio hc.1 hab.le).trans hH⟩,rfl,he⟩
  rw [he]
  exact unit_ratio hb hc

end CommonPrimeCutoff.Padding
#print axioms CommonPrimeCutoff.Padding.unit_ratio
#print axioms CommonPrimeCutoff.Padding.height_ratio
#print axioms CommonPrimeCutoff.Padding.ratio_point
