import TorusExact
import ArcCompare

/-!
# Exact center sums of the lattice Fourier polynomials

Source characters are enumerated once at the original modulus.
The displaced identities apply to arbitrary torus displacements,
including zero, before any analytic approximation.
-/

noncomputable section
open NumberField WeightFive.FourierCount TorusCharacter TorusExact Finset
open scoped Classical
namespace TorusSum

variable {F : Type} [Field F] [NumberField F] {q : Ideal (𝓞 F)}

def finiteCenters (hq : q ≠ ⊥) : Finset (UnitAddTorus (Axis F)) :=
  (ArcCompare.exactSet q).image (center hq)

theorem mem_finiteCenters (hq : q ≠ ⊥) (θ : UnitAddTorus (Axis F)) :
    θ ∈ finiteCenters hq ↔ conductor θ = q := by
  rw [finiteCenters, mem_image]
  constructor
  · rintro ⟨χ,hχ,rfl⟩
    exact conductor_center hq χ ((ArcCompare.mem hq χ).mp hχ)
  · intro h
    exact ⟨character θ h.ge,(ArcCompare.mem hq _).mpr (exact_character θ h),
      center_character hq θ h.ge⟩

theorem card_le (hq : q ≠ ⊥) : (finiteCenters hq).card ≤ Ideal.absNorm q := by
  let e : ↥(finiteCenters hq) ≃ {θ : UnitAddTorus (Axis F) // conductor θ = q} :=
    Equiv.subtypeEquivRight (fun θ => mem_finiteCenters hq θ)
  have h := (Nat.card_congr e).le.trans (exact_card_le hq)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using h

/-- Reindex a sum over exact residue characters without any multiplicity. -/
theorem sum (hq : q ≠ ⊥) (f : UnitAddTorus (Axis F) → ℂ) :
    (∑ χ ∈ ArcCompare.exactSet q, f (center hq χ)) = ∑ θ ∈ finiteCenters hq, f θ := by
  rw [finiteCenters, sum_image (center_injective hq).injOn]

section Blocks
open ArcTest GluingScreen
variable {C : Type*} [Fintype C] {S : C → Finset (𝓞 F)} {k l m : ℕ}

variable (v : Block S k) (w : C → 𝓞 F → ℝ)

def frequency (a : 𝓞 F) (t : ↥(S v.i) × (Fin k → ↥(sites S))) :=
  a * (t.1.val * ∏ j, (t.2 j).val)

def coefficient (t : ↥(S v.i) × (Fin k → ↥(sites S))) :=
  (w v.i t.1.val : ℂ) * ((∏ j, extend S w (v.j j) (t.2 j) : ℝ) : ℂ) * v.Z t

/-- The Fourier polynomial of a free block with its prescribed multiplier. -/
def polynomial (a : 𝓞 F) :=
  poly (coords F) (frequency v a) (coefficient v w)

theorem wave_eq (hq : q ≠ ⊥) (a : 𝓞 F) (χ : AddChar (𝓞 F ⧸ q) ℂ) :
    wave v w q a χ = polynomial v w a (center hq χ) := by
  rw [polynomial,poly,Fintype.sum_prod_type]
  simp only [phase_center]
  rfl

/-- Absorb a displacement in the complex test of the block. -/
def shift (a : 𝓞 F) (τ : UnitAddTorus (Axis F)) : Block S k :=
  { v with Z := fun t => v.Z t * phase (coords F) (frequency v a t) τ }

theorem wave_shift (hq : q ≠ ⊥) (a : 𝓞 F) (χ : AddChar (𝓞 F ⧸ q) ℂ)
    (τ : UnitAddTorus (Axis F)) :
    wave (shift v a τ) w q a χ = polynomial v w a (center hq χ + τ) := by
  rw [polynomial,poly,Fintype.sum_prod_type]
  simp only [wave,shift,coefficient,frequency,phase_add_right,phase_center]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  ac_rfl

variable (x : Block S k) (y : Block S l) (z : Block S m)

theorem block_eq (hq : q ≠ ⊥) (a b c : 𝓞 F) :
    ArcCompare.block w x y z q a b c =
      ∑ θ ∈ finiteCenters hq, polynomial x w a θ * polynomial y w b θ * polynomial z w c θ := by
  rw [← TorusSum.sum, ArcCompare.block]
  exact sum_congr rfl fun χ _ => by
    rw [ArcCompare.value,wave_eq x w hq,wave_eq y w hq,wave_eq z w hq]

theorem block_shift (hq : q ≠ ⊥) (a b c : 𝓞 F) (τ : UnitAddTorus (Axis F)) :
    ArcCompare.block w (shift x a τ) (shift y b τ) (shift z c τ) q a b c =
      ∑ θ ∈ finiteCenters hq, polynomial x w a (θ+τ) * polynomial y w b (θ+τ) *
        polynomial z w c (θ+τ) := by
  rw [← TorusSum.sum, ArcCompare.block]
  exact sum_congr rfl fun χ _ => by
    rw [ArcCompare.value,wave_shift x w hq,wave_shift y w hq,wave_shift z w hq]

end Blocks
end TorusSum
#print axioms TorusSum.mem_finiteCenters
#print axioms TorusSum.card_le
#print axioms TorusSum.sum
#print axioms TorusSum.wave_eq
#print axioms TorusSum.wave_shift
#print axioms TorusSum.block_eq
#print axioms TorusSum.block_shift
