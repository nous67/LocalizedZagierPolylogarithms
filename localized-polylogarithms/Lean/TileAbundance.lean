import TileStatement
import TileLaws
import TileScales

/-!
# Coprime representatives from a single sequence of tile laws

The global support is the finite union of the tile supports at the given
label and scale, with a validity filter that has no effect whenever the
laws hold. Thus its roughness and coprimality are unconditional even at
early scales. Each supported unit class has plentiful representatives.
-/
noncomputable section
open NumberField Finset Real Filter
open scoped Classical
namespace TileAbundance
open TileStatement RoughPrime TileScales

variable {F : Type} [Field F] [NumberField F] {C : Type*}

/-- A common candidate set for every choice of modulus and accuracy. -/
def candidates (Z : Finset (𝓞 F)) (T : 𝓞 F → Finset (𝓞 F))
    (W : ℝ) (a : Sample F C) (i : C) : Finset (𝓞 F) :=
  (Z.biUnion fun z => (T z).filter fun x => 0 < a.2 i z x).filter fun x =>
    x ≠ 0 ∧ rough F W x ∧ ∀ p : Pr F, x ∈ p.asIdeal → a.1 p = i

variable {Z : Finset (𝓞 F)} {T : 𝓞 F → Finset (𝓞 F)} {W cap X ε : ℝ}
    {a : Sample F C} {i j : C} {z x y : 𝓞 F}

theorem valid (hx : x ∈ candidates Z T W a i) :
    x ≠ 0 ∧ rough F W x ∧ ∀ p : Pr F, x ∈ p.asIdeal → a.1 p = i :=
  (mem_filter.mp hx).2

theorem coprime (hij : i ≠ j) (hx : x ∈ candidates Z T W a i)
    (hy : y ∈ candidates Z T W a j) : IsCoprime x y :=
  TileLaws.coprime (valid hx).1 fun p hp hq =>
    hij (((valid hx).2.2 p hp).symm.trans ((valid hy).2.2 p hq))

theorem mem_candidates (g : Good Z T W cap X ε a) (hx : 0 < a.2 i z x) :
    x ∈ candidates Z T W a i := by
  obtain ⟨hz,hxt,hn,hr⟩ := g.support i z x hx.ne'
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hxt,hx⟩⟩,
    hn,hr,g.color i z x hx.ne'⟩

/-- The finite support bound before the choice of scales. -/
theorem finite_lower (g : Good Z T W cap X ε a) (i : C) (hz : z ∈ Z)
    {q : Ideal (𝓞 F)} (hq : q ≠ ⊥) (hn : (Ideal.absNorm q : ℝ) ≤ X)
    (v : 𝓞 F ⧸ q) (hv : IsUnit v) :
    1/(Nat.card (𝓞 F ⧸ q)ˣ : ℝ) - ε ≤
      (((T z ∩ candidates Z T W a i).filter fun x => Ideal.Quotient.mk q x = v).card : ℝ) *
        cap := by
  have h := TileLaws.support_lower _ _ (g.atom i z) (g.residue i z hz q hq hn v hv)
  refine h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_))
    ((g.atom i z 0).1.trans (g.atom i z 0).2))
  intro x hx
  obtain ⟨hmem,hp⟩ := mem_filter.mp hx
  obtain ⟨ht,he⟩ := mem_filter.mp hmem
  exact mem_filter.mpr ⟨mem_inter.mpr ⟨ht, mem_candidates g hp⟩,he⟩

theorem totient_bound {q : Ideal (𝓞 F)} (hq : q ≠ ⊥) (hn : (Ideal.absNorm q : ℝ) ≤ X) :
    0 < (Nat.card (𝓞 F ⧸ q)ˣ : ℝ) ∧ (Nat.card (𝓞 F ⧸ q)ˣ : ℝ) ≤ X := by
  letI : Finite (𝓞 F ⧸ q) := (Ideal.absNorm_ne_zero_iff q).mp
    (mt Ideal.absNorm_eq_zero_iff.mp hq)
  have h : Nat.card (𝓞 F ⧸ q)ˣ ≤ Nat.card (𝓞 F ⧸ q) :=
    Nat.card_le_card_of_injective Units.val Units.val_injective
  exact ⟨Nat.cast_pos.mpr Nat.card_pos, (Nat.cast_le.mpr h).trans hn⟩

/-- Uniform abundance over all admissible translates and unit classes,
with the same sets of representatives for every requested exponent. -/
structure Rich (d : ℕ) (Z : ℕ → Finset (𝓞 F)) (T : ℕ → 𝓞 F → Finset (𝓞 F))
    (U : ℕ → C → Finset (𝓞 F)) : Prop where
  valid : ∀ t i x, x ∈ U t i → x ≠ 0 ∧ rough F (exp ((t:ℝ)^2)) x
  pairwise : ∀ t i j, i ≠ j → ∀ x ∈ U t i, ∀ y ∈ U t j, IsCoprime x y
  lower : ∀ B ε : ℝ, 0 ≤ B → 0 < ε → ∀ᶠ t : ℕ in atTop,
    ∀ i z, z ∈ Z t → ∀ q : Ideal (𝓞 F),
      q ≠ ⊥ → (Ideal.absNorm q : ℝ) ≤ exp (B*t) →
      ∀ v : 𝓞 F ⧸ q, IsUnit v → (height t)^((d:ℝ)-ε) ≤
        (((T t z ∩ U t i).filter fun x => Ideal.Quotient.mk q x = v).card:ℝ)
  strong : ∀ B : ℝ, 0 ≤ B → ∀ᶠ t : ℕ in atTop,
    ∀ i z, z ∈ Z t → ∀ q : Ideal (𝓞 F),
      q ≠ ⊥ → (Ideal.absNorm q : ℝ) ≤ exp (B*t) →
      ∀ v : 𝓞 F ⧸ q, IsUnit v → (height t)^d * exp (-tau t/2) ≤
        (((T t z ∩ U t i).filter fun x => Ideal.Quotient.mk q x = v).card:ℝ)

/-- A single sequence of tile laws yields a single sequence of finite
coprime sets, with simultaneous lower bounds for every fixed exponent. -/
theorem abundant [Fintype C] [Nonempty C] (d : ℕ)
    (Z : ℕ → Finset (𝓞 F)) (T : ℕ → 𝓞 F → Finset (𝓞 F)) (a : ℕ → Sample F C)
    (avail : ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → ∀ᶠ t : ℕ in atTop,
      Good (Z t) (T t) (exp ((t:ℝ)^2))
        (2*exp (t:ℝ)*(Fintype.card C:ℝ)^((10*d+1)*t)/(side d t:ℝ)^d)
        (exp (B*t)) (exp (-A*t)) (a t)) :
    ∃ U : ℕ → C → Finset (𝓞 F), Rich d Z T U := by
  let U := fun t : ℕ => candidates (Z t) (T t) (exp ((t:ℝ)^2)) (a t)
  have hm : 1 ≤ Fintype.card C := Fintype.card_pos
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · intro t i x hx
    exact ⟨(valid hx).1,(valid hx).2.1⟩
  · intro t i j hij x hx y hy
    exact coprime hij hx hy
  · intro B ε hB he
    filter_upwards [avail (B+1) B (by positivity) hB,
      TileScales.support d (Fintype.card C) B hm he] with t g hsupport
    intro i z hz q hq hn v hv
    obtain ⟨hp,hb⟩ := totient_bound hq hn
    exact hsupport _ _ _ hp hb le_rfl (finite_lower g i hz hq hn v hv)
  · intro B hB
    filter_upwards [avail (B+1) B (by positivity) hB,
      TileScales.strong_support d (Fintype.card C) B hm] with t g hsupport
    intro i z hz q hq hn v hv
    obtain ⟨hp,hb⟩ := totient_bound hq hn
    exact hsupport _ _ _ hp hb le_rfl (finite_lower g i hz hq hn v hv)

end TileAbundance
#print axioms TileAbundance.valid
#print axioms TileAbundance.coprime
#print axioms TileAbundance.finite_lower
#print axioms TileAbundance.totient_bound
#print axioms TileAbundance.abundant
