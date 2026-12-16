import SourceZagier

/-!
Ordinary higher Kronecker formula, the forward implication of the rank
criterion. The index i denotes weight i+2. The input on partial zeta
derivatives is independent of the localized spanning calculation.
-/
noncomputable section
open scoped Classical TensorProduct
open Module NumberField PeriodCriterion ZagierIntegral BBDR.Published
namespace HigherKronecker
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 3000

variable {H : Type} [Field H] [NumberField H] {i : ℕ}
  {V : Type} [AddCommGroup V] [Module ℚ V]

/-- A rational linear combination of actual integral cycles. This is a
presentation of an allowable rational sum, with no denominator bound. -/
structure SumCycle (H : Type) [Field H] [NumberField H] (i : ℕ) (η : ℝ) where
  z : Place H (i+2) → NativeCycle H standard i
  q : Place H (i+2) → ℚ
  local_support : ∀ j x, x ∈ (z j).val.support → region H η x.val

variable {η : ℝ}

def classOf (g : NativeQuot H standard i →+ V) (w : SumCycle H i η) : V :=
  ∑ j, w.q j • g (nativeMk H standard i (w.z j))

def periodAt (w : SumCycle H i η) (σ : H →+* ℂ) : ℝ :=
  ∑ j, (w.q j : ℝ) * component (i+2) (vector H i (standard i) (w.z j).val σ)

def axis (H : Type) [Field H] (i : ℕ) (σ : H →+* ℂ) : target H i →ₗ[ℚ] ℝ :=
  ((readAxis (i+2)).comp
    ((LinearMap.proj σ : AllComplex H →ₗ[ℝ] ℂ).comp (target H i).subtype)).restrictScalars ℚ

theorem represent (g : NativeQuot H standard i →+ V)
    (hr : Result H standard i g η) (u : V) :
    ∃ w : SumCycle H i η, classOf g w = u := by
  obtain ⟨_,z,hs,⟨b,hb⟩,_⟩ := hr
  refine ⟨⟨z,b.repr u,hs⟩,?_⟩
  simpa only [classOf,← hb] using b.sum_repr u

theorem diagram_sum (r : V →ₗ[ℚ] target H i) (g : NativeQuot H standard i →+ V)
    (hg : Diagram H standard i r g) (w : SumCycle H i η) (σ : H →+* ℂ) :
    axis H i σ (r (classOf g w)) =
      ((i+1).factorial : ℝ) * periodAt w σ := by
  rw [classOf,map_sum,map_sum,periodAt,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,map_smul,← Rat.cast_smul_eq_qsmul ℝ,smul_eq_mul]
  change _ * readAxis (i+2) ((r (g (nativeMk H standard i (w.z j)))).val σ) = _
  rw [hg,Pi.smul_apply,map_nsmul,nsmul_eq_mul,readAxis_apply]
  ring

def sign (i : ℕ) : ℝ := (-1 : ℝ) ^ ((i+1)/2)

private theorem normalize (i : ℕ) (D d z p : ℝ)
    (he : ((-1:ℝ)^(i+1)/2) * d =
      sign i * ((i+1).factorial : ℝ) / (2*Real.pi)^(i+1) * p)
    (hf : z = (-1:ℝ)^(i+1) * (2*Real.pi)^(2*(i+2)-1) * D /
       ((i+1).factorial : ℝ)^2 * d) :
    z = 2 * sign i * (2*Real.pi)^(i+2) / ((i+1).factorial : ℝ) * D * p := by
  have hn : (2*Real.pi:ℝ) ≠ 0 := by positivity
  have hn' : ((i+1).factorial : ℝ) ≠ 0 := by positivity
  have e : (-1:ℝ)^(i+1) * d =
      2 * (sign i * ((i+1).factorial : ℝ) / (2*Real.pi)^(i+1) * p) := by
    rw [← he]; ring
  rw [hf,show 2*(i+2)-1 = (i+1)+(i+2) by omega,pow_add]
  calc
    _ = ((-1:ℝ)^(i+1) * d) * ((2*Real.pi)^(i+1) * (2*Real.pi)^(i+2)) * D /
          ((i+1).factorial : ℝ)^2 := by ring
    _ = _ := by rw [e]; field_simp

/-- Deninger's vector in the real regulator coordinates used in §2. -/
def SpecialVector {A : Type} (σ : A → (H →+* ℂ)) (r : V →ₗ[ℚ] target H i)
    (deriv : A → ℝ) : Prop :=
  ∃ κ : V, ∀ a, deriv a = sign i / (2*Real.pi)^(i+1) * axis H i (σ a) (r κ)

/-- A single cycle works for all classes. The functional equation is
entered at the special value, before any sign or factorial cancellation. -/
theorem ordinary {A : Type} (σ : A → (H →+* ℂ)) (D : ℝ) (deriv zeta : A → ℝ)
    (r : V →ₗ[ℚ] target H i) (g : NativeQuot H standard i →+ V)
    (hr : Result H standard i g η) (hg : Diagram H standard i r g)
    (hs : SpecialVector σ r deriv)
    (hf : ∀ a, zeta a = (-1:ℝ)^(i+1) * (2*Real.pi)^(2*(i+2)-1) *
      D ^ ((1:ℝ)/2 - (i+2:ℕ)) / ((i+1).factorial : ℝ)^2 * deriv a) :
    ∃ w : SumCycle H i η, ∀ a,
      zeta a = 2 * sign i * (2*Real.pi)^(i+2) / ((i+1).factorial : ℝ) *
        D ^ ((1:ℝ)/2 - (i+2:ℕ)) * periodAt w (σ a) := by
  obtain ⟨κ,hκ⟩ := hs
  obtain ⟨w,hw⟩ := represent g hr (((-1:ℚ)^(i+1)/2) • κ)
  refine ⟨w,fun a => normalize i _ _ _ _ ?_ (hf a)⟩
  have e := diagram_sum r g hg w (σ a)
  rw [hw,map_smul,map_smul,← Rat.cast_smul_eq_qsmul ℝ,smul_eq_mul] at e
  push_cast at e
  rw [hκ]
  linear_combination sign i / (2*Real.pi)^(i+1) * e

/-- Route through the main project's all-weight theorem. There is no
separate prime counting or local spanning hypothesis here. -/
theorem from_zagier
    (K : ℕ → Type) [∀ n, AddCommGroup (K n)] [∀ n, Module ℚ (K n)]
    (ρ : ∀ j, K (j+2) →ₗ[ℚ] target H j)
    (ψ : ∀ j, NativeQuot H standard j →+ K (j+2))
    (hb : ∀ j, BBDR.Published.Borel H j (ρ j))
    (hg : ∀ j, Diagram H standard j (ρ j) (ψ j))
    {A : Type} (σ : A → (H →+* ℂ)) (D : ℝ) (deriv zeta : A → ℝ)
    (hs : SpecialVector σ (ρ i) deriv)
    (hf : ∀ a, zeta a = (-1:ℝ)^(i+1) * (2*Real.pi)^(2*(i+2)-1) *
      D ^ ((1:ℝ)/2 - (i+2:ℕ)) / ((i+1).factorial : ℝ)^2 * deriv a)
    (hη : 0 < η) :
    ∃ w : SumCycle H i η, ∀ a,
      zeta a = 2 * sign i * (2*Real.pi)^(i+2) / ((i+1).factorial : ℝ) *
        D ^ ((1:ℝ)/2 - (i+2:ℕ)) * periodAt w (σ a) :=
  ordinary σ D deriv zeta (ρ i) (ψ i)
    (BBDR.Published.zagier_all_weights H standard K ρ ψ hb hg i η hη) (hg i) hs hf

end HigherKronecker
#print axioms HigherKronecker.represent
#print axioms HigherKronecker.diagram_sum
#print axioms HigherKronecker.from_zagier
