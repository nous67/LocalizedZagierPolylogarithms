import ProductIntegral
import FrozenLaws

/-!
# Uniform product quadrature for the same sequence of frozen laws

The support and weights are fixed before the test and the label map.
An exponentially fine grid suffices for any fixed growth rate of the
Lipschitz constants and any fixed requested precision.
-/

noncomputable section
open Filter Real NumberField Module.Free MeasureTheory Finset
open scoped Classical

namespace UniformIntegral
open GlobalSieve TileScales AmbientTile

private theorem grid (n d : ℕ) {R P b : ℝ} (hr : 0 ≤ R) (hp : 0 ≤ P) (hb : 0 ≤ b) :
    ∃ M A : ℝ, 0 ≤ A ∧ ∀ᶠ t : ℕ in atTop,
      (n:ℝ) * (2 * exp (b*t) * exp (-M*t) +
        ((⌊2*R/exp (-M*t)⌋₊:ℝ)+1)^d * exp (-A*t)) ≤ exp (-P*t) := by
  let M := b+P+1
  let A := d*M+P+1
  have hm : 0 ≤ M := by unfold M; positivity
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨M,A,ha,?_⟩
  have hlarge : ∀ᶠ t : ℕ in atTop, (n:ℝ) * (2+(2*R+1)^d) ≤ (t:ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop _)
  filter_upwards [hlarge] with t ht
  have hmesh : ((⌊2*R/exp (-M*t)⌋₊:ℝ)+1)^d ≤
      (2*R+1)^d * exp ((d:ℝ)*M*t) := by
    rw [neg_mul,exp_neg,div_inv_eq_mul,mul_assoc (d:ℝ),exp_nat_mul,← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [add_mul (2*R) 1,one_mul]
    exact add_le_add (Nat.floor_le (by positivity)) (one_le_exp (by positivity))
  have h₁ : exp (b*t) * exp (-M*t) = exp (-(P+1)*t) := by
    rw [← exp_add]
    unfold M
    congr 1
    ring
  have h₂ : exp ((d:ℝ)*M*t) * exp (-A*t) = exp (-(P+1)*t) := by
    rw [← exp_add]
    unfold A
    congr 1
    ring
  have h₃ : (n:ℝ) * (2+(2*R+1)^d) ≤ exp t :=
    ht.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hmesh (exp_pos (-A*t)).le)) (Nat.cast_nonneg n)).trans ?_
  rw [mul_assoc 2, h₁, mul_assoc ((2*R+1)^d), h₂, ← add_mul, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right h₃ (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

variable {F : Type} [Field F] [NumberField F] {C : Type*} [Fintype C]
  {P : Family (ChooseBasisIndex ℤ (𝓞 F)) C} {S : ℕ → C → Finset (𝓞 F)}
  {w : ℕ → C → 𝓞 F → ℝ}

/-- Any fixed finite list of labels admits uniform quadrature for every
bounded complex test with the specified Lipschitz growth on the support. -/
theorem approximate (I : Type*) [Fintype I] (hg : FrozenLaws.Good F P S w)
    {P₀ b : ℝ} (hp : 0 ≤ P₀) (hb : 0 ≤ b) :
    ∀ᶠ t : ℕ in atTop, ∀ (label : I → C)
      (Z : (I → ChooseBasisIndex ℤ (𝓞 F) → ℝ) → ℂ),
      (∀ y, (∀ i, y i ∈ P.Z (label i)) → ‖Z y‖ ≤ 1) →
      (∀ y, (∀ i, y i ∈ P.Z (label i)) → ∀ z, (∀ i, z i ∈ P.Z (label i)) →
        ‖Z y - Z z‖ ≤ exp (b*t) * dist y z) →
      ‖(∑ x : ∀ i, ↥(S t (label i)), ((∏ i, w t (label i) (x i) : ℝ) : ℂ) *
         Z (fun i => scaled (RingOfIntegers.basis F) (height t) (x i))) -
        ∫ y, Z y ∂Measure.pi (fun i => P.μ (label i))‖ ≤ exp (-P₀*t) := by
  obtain ⟨M,A,ha,hgrid⟩ :=
    grid (Fintype.card I) (Fintype.card (ChooseBasisIndex ℤ (𝓞 F))) P.hR hp hb
  filter_upwards [hg A 0 ha le_rfl, hgrid] with t h ht
  intro label Z hZ hl
  exact (ProductIntegral.approximate h.1 (by simp) label (exp_pos (-M*t))
    (exp_pos (b*t)).le Z hZ hl).trans ht

end UniformIntegral
#print axioms UniformIntegral.approximate
