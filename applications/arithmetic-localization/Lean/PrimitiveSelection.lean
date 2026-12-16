import CommonModulus
import PrimitiveOrthogonality

/-! Projecting to a set of additive frequencies modulo I only detects
primitive characters whose conductors divide an occurring denominator.
The same primitive character is counted once over the whole selection. -/
noncomputable section
open Finset PrimitiveOrthogonality
open scoped Classical ComplexConjugate
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

namespace ArithmeticLocalization.Units
variable {O : Type*} [CommRing O] {I : Ideal O} [Fintype (O ⧸ I)]

abbrev Mode (O : Type*) [CommRing O] := Σ f : Ideal O, MulChar (O ⧸ f) ℂ

def Good (P : Ideal O → Prop) (ξ : Mode O) :=
  P ξ.1 ∧ Primitive ξ.2 ∧ ξ.2 ≠ 1

def Detected (P : Ideal O → Prop) (θ : AddChar (O ⧸ I) ℂ) : Prop :=
  ∃ J : Ideal O, ∃ h : I ≤ J, (∀ f, J ≤ f → P f) ∧
    ∀ y z, Ideal.Quotient.factor h y = Ideal.Quotient.factor h z → θ y = θ z

variable {P : Ideal O → Prop} {T : Finset (AddChar (O ⧸ I) ℂ)}

theorem descends (χ : MulChar (O ⧸ I) ℂ) {θ : AddChar (O ⧸ I) ℂ}
    (ht : Detected P θ) (hg : gaussSum χ θ ≠ 0) (hn : χ ≠ 1) :
    ∃ ξ : Mode O, Good P ξ ∧ ∃ h : I ≤ ξ.1, Factors χ h ξ.2 := by
  obtain ⟨J,hJ,hP,hθ⟩ := ht
  have hk : ∀ u : (O ⧸ I)ˣ, Ideal.Quotient.factor hJ u.val = 1 → χ u.val = 1 := by
    intro u hu
    have he : θ.mulShift u = θ := by
      ext z
      rw [AddChar.mulShift_apply]
      apply hθ
      rw [map_mul, hu, one_mul]
    have h := gaussSum_mulShift χ θ u
    rw [he] at h
    exact mul_right_cancel₀ hg (h.trans (one_mul _).symm)
  obtain ⟨φ,hφ⟩ := (factors_iff χ hJ).mpr hk
  obtain ⟨f,⟨hf,ψ,hψ,hχ⟩,_⟩ := conductor χ
  refine ⟨⟨f,ψ⟩, ⟨hP _ (least hψ hχ hφ), hψ, ?_⟩, hf, hχ⟩
  change ψ ≠ 1
  rintro rfl
  apply hn
  apply MulChar.ext
  intro u
  rw [hχ u, MulChar.one_apply_coe]
  obtain ⟨v,hv⟩ := u.isUnit.map (Ideal.Quotient.factor hf)
  rw [← hv, MulChar.one_apply_coe]

variable {ι : Type*} [Fintype ι] (m : ι → O) (w : ι → ℂ)
    (x : ι → (O ⧸ I)ˣ)

def primitiveMoment (ξ : Mode O) :=
  ∑ i, w i * conj (ξ.2 (Ideal.Quotient.mk ξ.1 (m i)))

theorem selection [Fintype (MulChar (O ⧸ I) ℂ)]
    (hx : ∀ i, (x i).val = Ideal.Quotient.mk I (m i)) (ht : ∀ θ ∈ T, Detected P θ) :
    ∃ A : Finset (Mode O), (∀ ξ ∈ A, Good P ξ) ∧
      (∑ χ ∈ active T, ‖moment x w χ‖) = ∑ ξ ∈ A, ‖primitiveMoment m w ξ‖ := by
  have chooseMode (χ : ↥(active T)) : ∃ ξ : Mode O, Good P ξ ∧
      ∃ h : I ≤ ξ.1, Factors χ.val h ξ.2 := by
    obtain ⟨hn, θ, hθ, hg⟩ := (mem_filter.mp χ.property).2
    exact descends χ.val (ht θ hθ) hg hn
  choose q hq hrel using chooseMode
  have hi : Function.Injective q := by
    intro χ η he
    obtain ⟨h,hχ⟩ := hrel χ
    have hη := hrel η
    rw [← he] at hη
    obtain ⟨_,hη⟩ := hη
    exact Subtype.ext (MulChar.ext fun u => (hχ u).trans (hη u).symm)
  refine ⟨(active T).attach.image q, ?_, ?_⟩
  · intro ξ hξ
    obtain ⟨χ,_,rfl⟩ := mem_image.mp hξ
    exact hq χ
  rw [sum_image (fun _ _ _ _ h => hi h), ← sum_attach]
  refine sum_congr rfl fun χ _ => ?_
  obtain ⟨h,hχ⟩ := hrel χ
  congr 1
  unfold moment primitiveMoment
  exact sum_congr rfl fun i _ => by rw [hχ (x i), hx, Ideal.Quotient.factor_mk]

theorem by_conductor (hx : ∀ i, (x i).val = Ideal.Quotient.mk I (m i))
    (ht : ∀ θ ∈ T, Detected P θ) {D : ℝ}
    (hm : ∀ A : Finset (Mode O), (∀ ξ ∈ A, Good P ξ) →
      (∑ ξ ∈ A, ‖primitiveMoment m w ξ‖) ≤ D) :
    (∑ θ ∈ T, ‖sample x w θ - main w θ‖ ^ 2) ≤ ratio (O ⧸ I) * D^2 := by
  letI : Fintype (MulChar (O ⧸ I) ℂ) := Fintype.ofFinite _
  obtain ⟨A,hA,he⟩ := selection m w x hx ht
  refine (simultaneous x w T).trans ?_
  rw [he]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) (hm A hA) 2)
    (by unfold ratio; positivity)

end ArithmeticLocalization.Units
#print axioms ArithmeticLocalization.Units.by_conductor
