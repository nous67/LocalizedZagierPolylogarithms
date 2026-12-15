import NumberFieldScreen

/-!
# One family of laws for every fixed precision and conductor range

The supports are in integral-basis coordinates. The embedded values
avoid the origin separately at each infinite place. The common deletion
also preserves all the congruence estimates after normalization.
-/
noncomputable section
open NumberField Finset Filter Real
namespace ScreenedLaws
open NumberFieldScreen TileScales GlobalSieve GluingScreen
variable (F : Type) [Field F] [NumberField F] {C : Type*} [Fintype C] [Nonempty C]
open scoped Classical
open Module.Free
set_option maxHeartbeats 1700000
variable (P : GlobalSieve.Family (ChooseBasisIndex ℤ (𝓞 F)) C)

/-- Simultaneous versions of the rectangle law and primitive-character
cancellation. The two bounds use different scales for their moduli. -/
theorem laws (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ w, mixedEmbedding.normAtPlace w (TileApprox.chart F y) ≠ 0) :
    ∃ (T : ℕ → C → Finset (𝓞 F)) (v : ℕ → C → 𝓞 F → ℝ),
      (∀ A B : ℝ, 0 ≤ A → 0 ≤ B → ∀ᶠ t : ℕ in atTop,
        GlobalSieve.Discrete (RingOfIntegers.basis F) P (height t) (exp ((t:ℝ)^2))
          (2*atomCap F C t) (exp (B*t)) (exp (-A*t)) (T t) (v t)) ∧
      ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → ∀ᶠ t : ℕ in atTop,
        NumberFieldScreen.Cancellation (AmbientTile.scaled (RingOfIntegers.basis F) (height t))
          ((height t)^B) (exp (-A*t)) (T t) (v t) := by
  let b := RingOfIntegers.basis F
  let z := fun t => AmbientTile.scaled b (height t)
  let d := Module.finrank ℚ F
  let E : ℝ := (10*(d:ℝ)+1)*Real.log (Fintype.card C)+2
  obtain ⟨l,R,hl,hR,hbox⟩ := SupportWindow.bounds F P h
  obtain ⟨S,w,hw,hstable⟩ := GlobalPruning.laws b P
  let good := fun (t k : ℕ) (T : C → Finset (𝓞 F)) =>
    Screen (z t) ((height t)^k) (exp (-(k:ℝ)*t)) (S t) (w t) T
  have h1 (t : ℕ) : 1 ≤ height t := one_le_exp_iff.mpr (by positivity)
  have mono (t i j : ℕ) (T : C → Finset (𝓞 F)) (hij : i ≤ j) (hg : good t j T) :
      good t i T := hg.mono (pow_le_pow_right₀ (h1 t) hij)
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr hij)) (by positivity)))
  have avail (k : ℕ) : ∀ᶠ t : ℕ in atTop, ∃ T, good t k T := by
    filter_upwards [hw 0 0 le_rfl le_rfl, NumberFieldScreen.fixed F C hl hR (Nat.cast_nonneg k) k E]
      with t g hfix
    refine hfix (S t) (w t) (z t) ?_ ?_ ?_ g.atom g.total
    · intro x hx
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
      exact (g.valid i _ hi).1
    · intro x hx
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
      exact (g.valid i _ hi).2.1
    · intro x hx
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
      exact hbox _ (exp_pos _) i x (g.valid i x hi).2.2
  obtain ⟨T,hT⟩ := TileSieve.diagonal (Y := fun _ => C → Finset (𝓞 F)) good mono avail
  have result (A B : ℝ) : ∀ᶠ t : ℕ in atTop,
      Screen (z t) ((height t)^B) (exp (-A*t)) (S t) (w t) (T t) := by
    obtain ⟨k,hk⟩ := exists_nat_gt (max A B)
    obtain ⟨ha,hb⟩ := max_lt_iff.mp hk
    filter_upwards [hT k] with t ht
    refine ht.mono ?_ (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ha.le) (by positivity)))
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le (h1 t) hb.le
  refine ⟨T,fun t => GlobalPruning.condition (T t) (w t),hstable T ?_ ?_,?_⟩
  · filter_upwards [hT 0] with t ht
    exact ht.subset
  · intro A _
    filter_upwards [result A 0] with t ht
    exact ht.loss
  · intro A B _ _
    filter_upwards [result A B] with t ht
    exact ht.cancel

end ScreenedLaws
#print axioms ScreenedLaws.laws
