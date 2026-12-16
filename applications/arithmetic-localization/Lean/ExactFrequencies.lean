import FrequencyModule
import PrimitiveSelection
import ArcCompare

/-! Exact denominators in one common period. The finsets use the same
exact additive characters as the project's arc decomposition. -/
noncomputable section
open Finset NumberField
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

namespace ArithmeticLocalization.Frequency
variable {F : Type} [Field F] [NumberField F]
    {I q : Ideal (𝓞 F)} {V : Finset (Ideal (𝓞 F))}

def lift (I : Ideal (𝓞 F)) (χ : AddChar (𝓞 F ⧸ q) ℂ) : AddChar (𝓞 F ⧸ I) ℂ :=
  if h : I ≤ q then χ.compAddMonoidHom (Ideal.Quotient.factor h).toAddMonoidHom else 1

def level (I q : Ideal (𝓞 F)) := (ArcCompare.exactSet q).image (lift I)

def centers (I : Ideal (𝓞 F)) (V : Finset (Ideal (𝓞 F))) := V.biUnion (level I)

omit [NumberField F] in
theorem apply_lift (h : I ≤ q) (χ : AddChar (𝓞 F ⧸ q) ℂ) (z : 𝓞 F ⧸ I) :
    lift I χ z = χ (Ideal.Quotient.factor h z) := by rw [lift, dif_pos h]; rfl

omit [NumberField F] in
theorem lift_injective (h : I ≤ q) :
    Function.Injective (lift I : AddChar (𝓞 F ⧸ q) ℂ → _) := by
  intro χ ψ e
  ext z
  obtain ⟨x,rfl⟩ := Ideal.Quotient.factor_surjective h z
  rw [← apply_lift h, e, apply_lift h]

theorem conductor (h : I ≤ q) (hq : q ≠ ⊥) (θ : AddChar (𝓞 F ⧸ I) ℂ)
    (hθ : θ ∈ level I q) (a : 𝓞 F) :
    a ∈ q ↔ ∀ b : 𝓞 F, θ (Ideal.Quotient.mk I (a * b)) = 1 := by
  obtain ⟨χ,hχ,rfl⟩ := mem_image.mp hθ
  have hp := (ConductorImage.exact_iff_primitive χ).mp ((ArcCompare.mem hq χ).mp hχ)
  simp_rw [apply_lift h, Ideal.Quotient.factor_mk, map_mul]
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨fun he b => by rw [he, zero_mul, AddChar.map_zero_eq_one], fun he => ?_⟩
  by_contra hn
  obtain ⟨z,hz⟩ := AddChar.ne_one_iff.mp (hp hn)
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact hz (he b)

theorem disjoint (h : ∀ q ∈ V, I ≤ q) (hv : ∀ q ∈ V, q ≠ ⊥) :
    (V : Set (Ideal (𝓞 F))).PairwiseDisjoint (level I) := by
  intro q hq r hr hne
  apply Finset.disjoint_left.mpr
  intro θ hθ kθ
  apply hne
  ext a
  exact (conductor (h q hq) (hv q hq) θ hθ a).trans
    (conductor (h r hr) (hv r hr) θ kθ a).symm

theorem detected (h : ∀ q ∈ V, I ≤ q) {P : Ideal (𝓞 F) → Prop}
    (hp : ∀ q ∈ V, ∀ f, q ≤ f → P f) (a : 𝓞 F) :
    ∀ θ ∈ project (centers I V) (Ideal.Quotient.mk I a), Units.Detected P θ := by
  intro θ hθ
  obtain ⟨ψ,hψ,rfl⟩ := mem_image.mp hθ
  obtain ⟨q,hq,hψ⟩ := mem_biUnion.mp hψ
  obtain ⟨χ,_,rfl⟩ := mem_image.mp hψ
  refine ⟨q,h q hq,hp q hq,?_⟩
  intro y z e
  simp only [AddChar.mulShift_apply, apply_lift (h q hq), map_mul, e]

omit [NumberField F] in
theorem average [Fintype (𝓞 F ⧸ I)] [Fintype (𝓞 F ⧸ q)] (h : I ≤ q)
    (χ : AddChar (𝓞 F ⧸ q) ℂ) (a : 𝓞 F) :
    LocalEuler.avg ((lift I χ).mulShift (Ideal.Quotient.mk I a)) 1 =
      UnitDescent.average q a χ := by
  rw [Units.principal, ← Units.units_sum, UnitDescent.average,
    UnitDescent.pullback _ (PrimitiveOrthogonality.reduce_surjective h)]
  apply congrArg (· / (Fintype.card (𝓞 F ⧸ I)ˣ : ℂ))
  refine sum_congr rfl fun u _ => ?_
  rw [MulChar.one_apply_coe, one_mul, AddChar.mulShift_apply, apply_lift h, map_mul,
    Ideal.Quotient.factor_mk]
  rfl

theorem euler [Fintype (𝓞 F ⧸ I)] (h : ∀ q ∈ V, I ≤ q) (hv : ∀ q ∈ V, q ≠ ⊥)
    (a b c : 𝓞 F) :
    let κ := Ideal.Quotient.mk I
    let f := fun θ : AddChar (𝓞 F ⧸ I) ℂ => LocalEuler.avg θ 1
    triple (centers I V) (κ a) (κ b) (κ c) f f f =
      ∑ q ∈ V, LocalEuler.idealTerm F q a b c := by
  dsimp only
  rw [triple, centers, sum_biUnion (disjoint h hv)]
  refine sum_congr rfl fun q hq => ?_
  letI : Finite (𝓞 F ⧸ q) := Ideal.finiteQuotientOfFreeOfNeBot q (hv q hq)
  letI : Fintype (𝓞 F ⧸ q) := Fintype.ofFinite _
  have he : ArcCompare.exactSet q = univ.filter ExactLevel.Exact := by
    ext χ
    simp [ArcCompare.mem (hv q hq)]
  rw [level, sum_image (lift_injective (h q hq)).injOn, he,
    ← UnitDescent.block q (hv q hq)]
  exact sum_congr rfl fun χ _ => by simp only [average (h q hq)]

end ArithmeticLocalization.Frequency
#print axioms ArithmeticLocalization.Frequency.detected
#print axioms ArithmeticLocalization.Frequency.euler
