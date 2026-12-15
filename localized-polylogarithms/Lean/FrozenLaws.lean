import FrozenNorm
import FreeCancellation

/-!
# One sequence simultaneously handling every frozen assignment

The modulus can be any divisor of the product of a small integral
ideal and the frozen principal ideals. The free tests include all modes
on units, including imprimitive modes induced from a small factor.
-/
noncomputable section
open NumberField Finset Filter Real Module.Free
open scoped Classical
namespace FrozenLaws
open TileScales GlobalSieve FreeCancellation
set_option maxHeartbeats 1600000
variable (F : Type) [Field F] [NumberField F] {C : Type*} [Fintype C] [Nonempty C]
  (P : Family (ChooseBasisIndex ℤ (𝓞 F)) C)

def Allowed (S : C → Finset (𝓞 F)) (X : ℝ) (T : Finset C) (f : Ideal (𝓞 F)) : Prop :=
  ∃ (D : Ideal (𝓞 F)) (z : C → 𝓞 F), D ≠ ⊥ ∧ (Ideal.absNorm D : ℝ) ≤ X ∧
    (∀ j ∈ T, z j ∈ S j) ∧ f ∣ D * ∏ j ∈ T, Ideal.span {z j}

def Good (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ) : Prop :=
  ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → ∀ᶠ t : ℕ in atTop,
    GlobalSieve.Discrete (RingOfIntegers.basis F) P (height t) (exp ((t:ℝ)^2))
      (2*atomCap F C t) (exp (B*t)) (exp (-A*t)) (S t) (w t) ∧
    ∀ (T : Finset C) (f : Ideal (𝓞 F)), Allowed F (S t) (exp (B*t)) T f →
      f ≠ ⊥ ∧ ∀ i ∉ T, Tests (RingOfIntegers.basis F) (height t) (exp (-A*t)) (S t) (w t) i f

def Screened (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ) : Prop :=
  ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → ∀ᶠ t : ℕ in atTop,
    NumberFieldScreen.Cancellation (AmbientTile.scaled (RingOfIntegers.basis F) (height t))
      ((height t)^B) (exp (-A*t)) (S t) (w t)

theorem laws (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ w, mixedEmbedding.normAtPlace w (TileApprox.chart F y) ≠ 0) :
    ∃ (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ), Good F P S w ∧ Screened F S w := by
  obtain ⟨l,R,_,hR,hbox⟩ := SupportWindow.bounds F P h
  obtain ⟨S,w,hd,hc⟩ := ScreenedLaws.laws F P h
  refine ⟨S,w,?_,hc⟩
  intro A B ha hb
  let m := 1+2*Module.finrank ℚ F * Fintype.card C
  filter_upwards [hd A B ha hb, hd (A+B) B (by positivity) hb, hc A m ha (Nat.cast_nonneg _),
    FrozenNorm.bound (F := F) C R B hR] with t G G' hscr hnorm
  refine ⟨G, ?_⟩
  rintro T f ⟨D,z,hD,hx,hz,hf⟩
  obtain ⟨hf0,hsize⟩ := hnorm.2 T z D f hD hx
    (fun j hj => (G.valid j _ (hz j hj)).1)
    (fun j hj σ => (hbox _ (exp_pos _) j _ (G.valid j _ (hz j hj)).2.2 σ).2) hf
  have hs : exp (B*t) * exp (-(A+B)*t) ≤ exp (-A*t) := by
    rw [← exp_add]
    apply le_of_eq
    congr 1
    ring
  rw [Real.rpow_natCast] at hscr
  exact ⟨hf0, fun _ hi => FreeCancellation.bound G' hscr hs hnorm.1 hD hx hz hf hf0 hsize hi⟩

end FrozenLaws
#print axioms FrozenLaws.laws
