import SlopeCount
import TorusMultiply
import TorusBox

/-!
# Field slopes, integral coordinates and exact conductors

The torus point of a rational slope uses its trace pairing with the
integral basis. Its annihilator is computed with the actual inverse
different. All identities include the unit conductor.
-/
noncomputable section
open NumberField WeightFive.FourierCount TorusExact Finset
open scoped Classical
namespace TraceCenter
set_option maxHeartbeats 1200000
variable (F : Type) [Field F] [NumberField F]

def pairing (θ : F) (x : 𝓞 F) : ℝ :=
  (Algebra.trace ℚ F (θ * algebraMap (𝓞 F) F x) : ℝ)

def coord (θ : F) (i : Axis F) : ℝ :=
  pairing F θ (RingOfIntegers.basis F i)

def center (θ : F) : UnitAddTorus (Axis F) :=
  fun i => ((coord F θ i : ℝ) : UnitAddCircle)

theorem add (θ : F) (x y : 𝓞 F) :
    pairing F θ (x+y) = pairing F θ x + pairing F θ y := by
  simp [pairing,mul_add]

theorem trace_phase (θ : F) (x : 𝓞 F) :
    phase (coords F) x (center F θ) =
      (AddCircle.toCircle ((pairing F θ x : ℝ) : UnitAddCircle) : ℂ) := by
  let b := RingOfIntegers.basis F
  have hp : pairing F θ x = ∑ j, coords F x j • coord F θ j := by
    let f : 𝓞 F →+ ℝ := ⟨⟨pairing F θ, by simp [pairing]⟩,add F θ⟩
    have ha := congrArg f (b.sum_repr x)
    rw [map_sum] at ha
    simp only [map_zsmul] at ha
    exact ha.symm
  rw [hp]
  change (∏ j, fourier (coords F x j) (center F θ j)) = _
  suffices ∀ s : Finset (Axis F), (∏ j ∈ s, fourier (coords F x j) (center F θ j)) =
      (AddCircle.toCircle (((∑ j ∈ s, coords F x j • coord F θ j) : ℝ) : UnitAddCircle) : ℂ)
    from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, AddCircle.coe_add, AddCircle.coe_zsmul,
      AddCircle.toCircle_add, Circle.coe_mul, ih, fourier_apply]
    rfl

theorem trivial_iff (θ : F) (x : 𝓞 F) :
    phase (coords F) x (center F θ) = 1 ↔
    Algebra.trace ℚ F (θ * algebraMap (𝓞 F) F x) ∈ (algebraMap ℤ ℚ).range := by
  rw [trace_phase]
  have hzero (z : UnitAddCircle) : (AddCircle.toCircle z : ℂ) = 1 ↔ z = 0 := by
    change (AddCircle.toCircle z : ℂ) = ((1 : Circle) : ℂ) ↔ _
    rw [Subtype.coe_inj, ← AddCircle.toCircle_zero]
    exact (AddCircle.injective_toCircle one_ne_zero).eq_iff
  rw [hzero,AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨n,?_⟩
    rw [zsmul_eq_mul,mul_one,pairing] at hn
    change (n : ℚ) = _
    exact_mod_cast hn
  · rintro ⟨n,hn⟩
    refine ⟨n,?_⟩
    rw [zsmul_eq_mul,mul_one,pairing,← hn]
    change (n:ℝ) = ((n:ℚ):ℝ)
    simp

theorem mem (θ : F) (x : 𝓞 F) : x ∈ conductor (center F θ) ↔
    algebraMap (𝓞 F) F x * θ ∈ SlopeCount.dual F := by
  simp only [mem_conductor, SlopeCount.mem_dual, trivial_iff, map_mul,
    mul_comm (algebraMap (𝓞 F) F x) θ, mul_assoc]

theorem nonzero (θ : F) : conductor (center F θ) ≠ ⊥ := by
  obtain ⟨x,y,hy,hyθ⟩ := IsFractionRing.div_surjective (A:=𝓞 F) θ
  have h : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hy' : algebraMap (𝓞 F) F y ≠ 0 := by
    exact (map_ne_zero_iff _ RingOfIntegers.coe_injective).mpr h
  have hm : y ∈ conductor (center F θ) := by
    rw [mem,←hyθ,mul_div_cancel₀ _ hy']
    change algebraMap (𝓞 F) F x ∈ Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 F) F)
    have hl : (1 : Submodule (𝓞 F) F) ≤ Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 F) F) := by
      apply Submodule.one_le_traceDual_one
    exact hl (Submodule.mem_one.mpr ⟨x,rfl⟩)
  exact fun he => h (by simpa only [he,Ideal.mem_bot] using hm)

theorem mem_reduced (θ : F) (A w : 𝓞 F) :
    w ∈ conductor (TorusMultiply.multiply A (center F θ)) ↔
      algebraMap (𝓞 F) F w * (algebraMap (𝓞 F) F A * θ) ∈ SlopeCount.dual F := by
  rw [TorusMultiply.conductor_multiply,Ideal.mem_colon_singleton,mem,map_mul,mul_assoc]

theorem translate (θ : F) (α : UnitAddTorus (Axis F)) (u : Axis F → ℝ)
    (hu : ∀ i, (u i : UnitAddCircle) = α i) {Y : ℝ} (hY : Y ≠ 0) :
    TorusBox.scaled (center F θ) Y (Y • (u - coord F θ)) = α := by
  funext i
  change center F θ i + (((Y • (u - coord F θ)) i / Y : ℝ) : UnitAddCircle) = α i
  rw [Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ hY,Pi.sub_apply,
    AddCircle.coe_sub,hu,center,add_sub_cancel]

end TraceCenter
#print axioms TraceCenter.trace_phase
#print axioms TraceCenter.trivial_iff
#print axioms TraceCenter.mem
#print axioms TraceCenter.nonzero
#print axioms TraceCenter.mem_reduced
#print axioms TraceCenter.translate
