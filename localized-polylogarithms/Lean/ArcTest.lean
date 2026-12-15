import SimultaneousMix
import TriangleApprox
import ResidueEvaluation
import CenterVariance

/-!
# One free product tested at exact additive centers

The model is zero at moduli containing a large prime. At all other
moduli it is the unmodulated expectation times the unit average.
Both pieces admit the same uniform squared error.
-/
noncomputable section
open NumberField Finset Filter Real Module.Free
open scoped Classical
namespace ArcTest
open GluingScreen FrozenLaws GlobalSieve TileScales ResidueEnergy
set_option maxHeartbeats 1200000
variable {F : Type} [Field F] {C : Type*} [Fintype C] {k : ℕ}

structure Block (S : C → Finset (𝓞 F)) (k : ℕ) where
  i : C
  j : Fin k → C
  Z : ↥(S i) × (Fin k → ↥(sites S)) → ℂ

variable {S : C → Finset (𝓞 F)} (v : Block S k) (w : C → 𝓞 F → ℝ)

def mean : ℂ :=
  ∑ x : ↥(S v.i), ∑ y : Fin k → ↥(sites S),
    (w v.i x.val : ℂ) * ((∏ r, extend S w (v.j r) (y r) : ℝ) : ℂ) * v.Z (x,y)

def wave (q : Ideal (𝓞 F)) (a : 𝓞 F) (χ : AddChar (𝓞 F ⧸ q) ℂ) : ℂ :=
  ∑ x : ↥(S v.i), ∑ y : Fin k → ↥(sites S),
    (w v.i x.val : ℂ) * ((∏ r, extend S w (v.j r) (y r) : ℝ) : ℂ) * v.Z (x,y) *
      χ (Ideal.Quotient.mk q (a * (x.val * ∏ r, (y r).val)))

def reduced (r : Ideal (𝓞 F)) (χ : AddChar (𝓞 F ⧸ r) ℂ) : ℂ :=
  ∑ x : ↥(S v.i), ∑ y : Fin k → ↥(sites S),
    (w v.i x.val : ℂ) * ((∏ j, extend S w (v.j j) (y j) : ℝ) : ℂ) * v.Z (x,y) *
      χ (Ideal.Quotient.mk r (x.val * ∏ j, (y j).val))

theorem wave_eq {q r : Ideal (𝓞 F)} {a : 𝓞 F}
    (ha : q = (q ⊔ Ideal.span {a}) * r) (χ : AddChar (𝓞 F ⧸ q) ℂ) :
    wave v w q a χ = reduced v w r (ConductorImage.descend a ha χ) := rfl

variable [NumberField F]

def Large (W : ℝ) (q : Ideal (𝓞 F)) : Prop :=
  ∃ p : RoughPrime.Pr F, q ≤ p.asIdeal ∧ W < (Ideal.absNorm p.asIdeal : ℝ)

def model (W : ℝ) (r : Ideal (𝓞 F)) [Fintype (𝓞 F ⧸ r)] (χ : AddChar (𝓞 F ⧸ r) ℂ) : ℂ :=
  if Large W r then 0 else mean v w * unitAverage χ


def Admissible (H X : ℝ) (T : Finset C) : Prop :=
  T.card ≤ k ∧ v.i ∉ T ∧ (∀ r, v.j r ∉ T) ∧ (∀ a, ‖v.Z a‖ ≤ 1) ∧
    ∀ x y : ↥(S v.i), ∀ a, ‖v.Z (x,a)-v.Z (y,a)‖ ≤ X *
      dist (AmbientTile.scaled (RingOfIntegers.basis F) H x.val)
        (AmbientTile.scaled (RingOfIntegers.basis F) H y.val)

theorem control {H X δ W : ℝ} {T : Finset C}
    (hw : ∀ i, ∀ x ∈ S i, 0 ≤ w i x) (ht : ∀ i, ∑ x ∈ S i, w i x = 1)
    (hv : Admissible v H X T) {r : Ideal (𝓞 F)} [Fintype (𝓞 F ⧸ r)]
    (he : SimultaneousMix.Estimates S w H X (δ^2) W r v.i v.j)
    (hr : (Ideal.absNorm r : ℝ) / Nat.card (𝓞 F ⧸ r)ˣ ≤ 2*X)
    (hδ : δ^2 ≤ X)
    (U : Finset (AddChar (𝓞 F ⧸ r) ℂ)) (hu : ∀ χ ∈ U, ExactLevel.Exact χ) :
    TriangleApprox.Control U (reduced v w r) (model v w W r) (3*X) δ := by
  obtain ⟨u,z,hu',hz,h⟩ := he
  have h₀ := h v.Z hv.2.2.2.1 hv.2.2.2.2
  let m := MixingTransfer.mass (MixingTransfer.joint
    (ModeLift.residueLaw (fun x => w v.i x.val) u) (FrozenMix.tailLaw S w v.j r z)) v.Z
  have hmass : ‖∑ x, m x‖ ≤ 1 :=
    ResidueEvaluation.mass_le_one S w v.i v.j r u z hw ht v.Z hv.2.2.2.1
  have hmean : mean v w = ∑ x, m x :=
    (ResidueEvaluation.total S w v.i v.j r u z v.Z).symm
  have htrans : reduced v w r = transform m :=
    funext fun ψ => (ResidueEvaluation.transform S w v.i v.j r u z hu' hz hw v.Z ψ).symm
  have hn : Fintype.card (𝓞 F ⧸ r) = Ideal.absNorm r := Nat.card_eq_fintype_card.symm
  have hen : (Fintype.card (𝓞 F ⧸ r) : ℝ) * (∑ x, ‖MixingTransfer.center m x‖ ^ 2) ≤ δ^2 := by
    rw [hn]; exact h₀.1
  rw [Nat.card_eq_fintype_card, ← hn] at hr
  have hx : 0 ≤ X := (sq_nonneg _).trans hδ
  rw [htrans]
  constructor
  · exact (CenterVariance.total U m hmass hen).trans
      ((add_le_add hδ hr).trans (by linarith))
  · by_cases hl : Large W r
    · simp [model,hl,hx]
    · simp only [model,if_neg hl,hmean]
      exact (CenterVariance.main U m hmass).trans (hr.trans (by linarith))
  · by_cases hl : Large W r
    · simp only [model,if_pos hl,sub_zero]
      exact h₀.2 hl U hu
    · simp only [model,if_neg hl,hmean]
      exact CenterVariance.error U m hen

end ArcTest
#print axioms ArcTest.wave_eq
#print axioms ArcTest.control
