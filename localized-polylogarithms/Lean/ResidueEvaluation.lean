import FrozenMix
import ResidueEnergy

/-!
# Evaluation of the free product on additive characters

The first factor and the remaining tuple have deterministic multiplicative
residues. Testing their joint mass against an additive character gives the
ordinary weighted character sum of the product in the ring of integers.
The residues of tuples with zero weight are immaterial.
-/
noncomputable section
open NumberField Finset
open scoped Classical

namespace ResidueEvaluation
open GluingScreen MixingTransfer FrozenMix

/-- Integration against the joint mass of two deterministic residue maps. -/
theorem push {Ω Ξ G : Type*} [Fintype Ω] [Fintype Ξ] [CommGroup G] [Fintype G]
    (a : Ω → ℝ) (b : Ξ → ℝ) (u : Ω → G) (v : Ξ → G) (Z : Ω × Ξ → ℂ) (g : G → ℂ) :
    (∑ r, mass (joint (ModeLift.residueLaw a u) (ModeLift.residueLaw b v)) Z r * g r) =
      ∑ x, ∑ y, (a x : ℂ) * (b y : ℂ) * Z (x,y) * g (u x * v y) := by
  simp only [mass, sum_mul]
  rw [sum_comm, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have he (r : G) : joint (ModeLift.residueLaw a u) (ModeLift.residueLaw b v) (x,y) r =
      if u x * v y = r then a x * b y else 0 := by
    unfold joint
    rw [sum_eq_single (u x)]
    · have heq : v y = r / u x ↔ u x * v y = r := eq_div_iff_mul_eq''
      simp only [ModeLift.residueLaw, if_true, heq, mul_ite, mul_zero]
    · intro t _ h
      simp [ModeLift.residueLaw, Ne.symm h]
    · simp
  simp_rw [he]
  rw [sum_eq_single (u x * v y)]
  · simp
  · intro t _ h
    simp [Ne.symm h]
  · simp

variable {F : Type} [Field F] {C : Type*} [Fintype C] {k : ℕ}
    (S : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ) (i : C) (j : Fin k → C)
    (f : Ideal (𝓞 F)) [Fintype (𝓞 F ⧸ f)]
    (u : ↥(S i) → (𝓞 F ⧸ f)ˣ) (v : (Fin k → ↥(sites S)) → (𝓞 F ⧸ f)ˣ)

private lemma tail_nonneg (hw : ∀ c, ∀ x ∈ S c, 0 ≤ w c x)
    (r : Fin k) (y : ↥(sites S)) : 0 ≤ extend S w (j r) y := by
  unfold extend
  split
  · exact hw _ _ ‹_›
  · exact le_rfl

/-- Summing over all unit residues removes the residue constraints. -/
theorem total (Z : ↥(S i) × (Fin k → ↥(sites S)) → ℂ) :
    (∑ r, mass (joint (ModeLift.residueLaw (fun x => w i x.val) u) (tailLaw S w j f v)) Z r) =
      ∑ x : ↥(S i), ∑ y : Fin k → ↥(sites S),
        (w i x.val : ℂ) * ((∏ r, extend S w (j r) (y r) : ℝ) : ℂ) * Z (x,y) := by
  simpa only [tailLaw, mul_one] using push (fun x => w i x.val)
    (fun y => ∏ r, extend S w (j r) (y r)) u v Z (fun _ => 1)

/-- The transform in the additive energy bound is an arithmetic sum over
the free factors. Only positive tail weights need correct unit lifts. -/
theorem transform
    (hu : ∀ x, (u x).val = Ideal.Quotient.mk f x.val)
    (hv : ∀ y, 0 < (∏ r, extend S w (j r) (y r)) →
      (v y).val = Ideal.Quotient.mk f (∏ r, (y r).val))
    (hw : ∀ c, ∀ x ∈ S c, 0 ≤ w c x)
    (Z : ↥(S i) × (Fin k → ↥(sites S)) → ℂ) (ψ : AddChar (𝓞 F ⧸ f) ℂ) :
    ResidueEnergy.transform
      (mass (joint (ModeLift.residueLaw (fun x => w i x.val) u) (tailLaw S w j f v)) Z) ψ =
      ∑ x : ↥(S i), ∑ y : Fin k → ↥(sites S),
        (w i x.val : ℂ) * ((∏ r, extend S w (j r) (y r) : ℝ) : ℂ) * Z (x,y) *
          ψ (Ideal.Quotient.mk f (x.val * ∏ r, (y r).val)) := by
  refine (push (fun x => w i x.val) (fun y => ∏ r, extend S w (j r) (y r))
    u v Z (fun t => ψ t.val)).trans ?_
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have hn : 0 ≤ ∏ r, extend S w (j r) (y r) :=
    prod_nonneg fun r _ => tail_nonneg S w j hw r (y r)
  rcases hn.eq_or_lt with hz | hp
  · rw [← hz]
    simp
  · rw [Units.val_mul, hu x, hv y hp, map_mul (Ideal.Quotient.mk f)]

/-- A bounded test against normalized free factors has total mass at most
one in norm. No regularity of the test or compatibility of the lifts is used. -/
theorem mass_le_one (hw : ∀ c, ∀ x ∈ S c, 0 ≤ w c x) (ht : ∀ c, ∑ x ∈ S c, w c x = 1)
    (Z : ↥(S i) × (Fin k → ↥(sites S)) → ℂ) (hZ : ∀ a, ‖Z a‖ ≤ 1) :
    ‖∑ r, mass (joint (ModeLift.residueLaw (fun x => w i x.val) u)
      (tailLaw S w j f v)) Z r‖ ≤ 1 := by
  refine FirstSlice.mass_le_one ?_ ?_ Z hZ
  · apply ModeLift.law (fun x : ↥(S i) => w i x.val) u (fun x => hw i x.val x.property)
    rw [Finset.sum_coe_sort (S i) (w i)]
    exact (ht i).le
  · exact ProductLaw.law (sites S) k f (fun r => extend S w (j r)) v
      (tail_nonneg S w j hw) (fun r => prob S w ht (j r))

end ResidueEvaluation
#print axioms ResidueEvaluation.push
#print axioms ResidueEvaluation.total
#print axioms ResidueEvaluation.transform
#print axioms ResidueEvaluation.mass_le_one
