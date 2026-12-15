import TorusMultiply
import TorusUnion
import ConductorFiber
import ArcTransport

/-!
# Collision multiplicity at a fixed gcd

The conductor ideals of the source frequencies may vary. Two source
points over the same image differ by a frequency of level dividing
the fixed gcd ideal. Translation into this level gives the sharp
upper bound by its absolute norm.
-/

noncomputable section
open NumberField WeightFive.FourierCount TorusExact TorusMultiply Finset
open scoped Classical
namespace CollisionMultiplicity

variable {F : Type} [Field F] [NumberField F]

theorem kills (a : 𝓞 F) (θ : UnitAddTorus (Axis F)) :
    a ∈ conductor θ ↔ multiply a θ = 0 := by
  rw [← Ideal.span_singleton_le_iff_mem, ← mem_ker, AddMonoidHom.mem_ker]

/-- Annihilator of an arbitrary integral ideal in the coordinate torus. -/
def level (D : Ideal (𝓞 F)) : AddSubgroup (UnitAddTorus (Axis F)) where
  carrier := {θ | D ≤ conductor θ}
  zero_mem' := by
    intro x _
    exact (kills x _).mpr (map_zero _)
  add_mem' := by
    intro θ τ hθ hτ x hx
    rw [kills,map_add,(kills x θ).mp (hθ hx),(kills x τ).mp (hτ hx),zero_add]
  neg_mem' := by
    intro θ hθ x hx
    rw [kills,map_neg,(kills x θ).mp (hθ hx),neg_zero]

theorem card {D : Ideal (𝓞 F)} (hD : D ≠ ⊥) :
    Nat.card (level D) = Ideal.absNorm D := level_card hD

theorem finite {D : Ideal (𝓞 F)} (hD : D ≠ ⊥) : Finite (level D) :=
  Nat.finite_of_card_ne_zero (by rw [card hD]; exact mt Ideal.absNorm_eq_zero_iff.mp hD)

theorem collision {A : 𝓞 F} {D : Ideal (𝓞 F)} (hD : D ≠ ⊥)
    {θ φ : UnitAddTorus (Axis F)}
    (hθ : conductor θ ⊔ Ideal.span {A} = D)
    (hφ : conductor φ ⊔ Ideal.span {A} = D)
    (he : multiply A θ = multiply A φ) : θ - φ ∈ level D := by
  change D ≤ conductor (θ - φ)
  rw [← ConductorFiber.gcd_inter hD hθ hφ]
  apply sup_le
  · intro x hx
    rw [kills,map_sub,(kills x θ).mp hx.1,(kills x φ).mp hx.2,sub_self]
  · rw [Ideal.span_singleton_le_iff_mem,kills,map_sub,he,sub_self]

/-- The multiplicity input to the arc transport estimate. -/
theorem bound {ι : Type*} [Fintype ι] (A : 𝓞 F) {D : Ideal (𝓞 F)} (hD : D ≠ ⊥)
    (θ : ι → UnitAddTorus (Axis F)) (hi : Function.Injective θ)
    (hg : ∀ i, conductor (θ i) ⊔ Ideal.span {A} = D) (τ : UnitAddTorus (Axis F)) :
    (univ.filter fun i => multiply A (θ i) = τ).card ≤ Ideal.absNorm D := by
  letI := finite hD
  letI := Fintype.ofFinite (level D)
  rw [← card hD,Nat.card_eq_fintype_card]
  convert ArcTransport.centre_multiplicity (label := fun i => multiply A (θ i))
    (level D) hi (fun i j => collision hD (hg i) (hg j)) τ using 1
  congr 1
  ext i
  simp

/-- The entire fiber with the specified gcd is finite, even before
selecting a finite family of candidate conductors. -/
theorem fiber (A : 𝓞 F) {D : Ideal (𝓞 F)} (hD : D ≠ ⊥) (τ : UnitAddTorus (Axis F)) :
    let s := {θ : UnitAddTorus (Axis F) |
      conductor θ ⊔ Ideal.span {A} = D ∧ multiply A θ = τ}
    s.Finite ∧ s.ncard ≤ Ideal.absNorm D := by
  intro s
  rcases s.eq_empty_or_nonempty with he|⟨φ,hφ⟩
  · simp [he]
  let f : ↥s → level D := fun θ => ⟨θ.val - φ, collision hD θ.property.1 hφ.1
    (θ.property.2.trans hφ.2.symm)⟩
  have hi : Function.Injective f := by
    intro θ ψ h
    have he : θ.val - φ = ψ.val - φ := congrArg (fun u : level D => u.val) h
    exact Subtype.ext (sub_left_injective he)
  letI := finite hD
  rw [← Nat.card_coe_set_eq, ← card hD]
  exact ⟨Set.finite_coe_iff.mp (Finite.of_injective f hi),Nat.card_le_card_of_injective f hi⟩

/-- Specialization to the exact centers indexed by a set of conductors. -/
theorem centers (A : 𝓞 F) {D : Ideal (𝓞 F)} (hD : D ≠ ⊥)
    {V : Finset (Ideal (𝓞 F))} (hV : ∀ q ∈ V, q ≠ ⊥)
    (hg : ∀ q ∈ V, q ⊔ Ideal.span {A} = D) (τ : UnitAddTorus (Axis F)) :
    (univ.filter fun i : TorusUnion.Index hV =>
      multiply A (TorusUnion.point i) = τ).card ≤ Ideal.absNorm D := by
  apply bound A hD _ (TorusUnion.injective hV) _ τ
  intro i
  rw [TorusUnion.exact_level]
  exact hg _ i.1.property

end CollisionMultiplicity
#print axioms CollisionMultiplicity.kills
#print axioms CollisionMultiplicity.card
#print axioms CollisionMultiplicity.finite
#print axioms CollisionMultiplicity.collision
#print axioms CollisionMultiplicity.bound
#print axioms CollisionMultiplicity.fiber
#print axioms CollisionMultiplicity.centers
