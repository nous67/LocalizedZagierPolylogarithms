import RoughCube

/-! # A single coloring and probability weights for all test moduli -/
noncomputable section
open scoped Classical
open NumberField Finset Filter Real
namespace TileStatement
open RoughPrime
variable {F : Type} [Field F] [NumberField F] {C : Type*}

abbrev Sample (F : Type) [Field F] (C : Type*) :=
  (Pr F → C) × (C → 𝓞 F → 𝓞 F → ℝ)

/-- Z indexes the translates. T z is the full cube. The weights have
finite support even though their common ambient type is the whole ring.
At a fixed scale X and ε only affect the congruence condition. -/
structure Good (Z : Finset (𝓞 F)) (T : 𝓞 F → Finset (𝓞 F))
    (W cap X ε : ℝ) (a : Sample F C) : Prop where
  support : ∀ i z x, a.2 i z x ≠ 0 → z ∈ Z ∧ x ∈ T z ∧ x ≠ 0 ∧ rough F W x
  color : ∀ i z x, a.2 i z x ≠ 0 → ∀ p : Pr F, x ∈ p.asIdeal → a.1 p = i
  pairwise : ∀ i j, i ≠ j → ∀ z y x u, a.2 i z x ≠ 0 → a.2 j y u ≠ 0 → IsCoprime x u
  atom : ∀ i z x, 0 ≤ a.2 i z x ∧ a.2 i z x ≤ cap
  total : ∀ i z, z ∈ Z → ∑ x ∈ T z, a.2 i z x = 1
  residue : ∀ i z, z ∈ Z → ∀ q : Ideal (𝓞 F), q ≠ ⊥ → (Ideal.absNorm q : ℝ) ≤ X →
    ∀ v : 𝓞 F ⧸ q, IsUnit v →
    |(∑ x ∈ (T z).filter (fun x => Ideal.Quotient.mk q x = v), a.2 i z x) -
      1 / (Nat.card (𝓞 F ⧸ q)ˣ : ℝ)| ≤ ε

theorem Good.mono {Z : Finset (𝓞 F)} {T : 𝓞 F → Finset (𝓞 F)}
    {W cap X ε X' ε' : ℝ} {a : Sample F C} (g : Good Z T W cap X ε a)
    (hx : X' ≤ X) (he : ε ≤ ε') : Good Z T W cap X' ε' a :=
  ⟨g.support, g.color, g.pairwise, g.atom, g.total,
   fun i z hz q hq hn v hv => (g.residue i z hz q hq (hn.trans hx) v hv).trans he⟩

end TileStatement
#print axioms TileStatement.Good.mono
