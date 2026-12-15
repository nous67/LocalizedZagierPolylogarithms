import ProductFibers
import ProductCube
import ResidueCancellation
import ScreenPrune
import TileIndex
/-!
# Primitive conductors exceeding a correlation threshold

Use an auxiliary product of k copies of a single subprobability. The
ambient basis cube may have arbitrary origin. Bounds on the atom mass,
the number of generators of an ideal and the off-diagonal character
correlations are applied before invoking the finite amplification lemma.
-/
open NumberField Finset
open scoped Classical
noncomputable section
namespace PrimitiveFlags
variable {F : Type} [Field F] [NumberField F]

abbrev Tests (q : Ideal (𝓞 F)) := {χ : MulChar (𝓞 F ⧸ q) ℂ // PrimitiveOrthogonality.Primitive χ}

def values (S : Finset (𝓞 F)) (X : ℝ) (q : ↥(TileIndex.moduli F X)) (χ : Tests q.val)
    (x : S) : ℂ := χ.val (Ideal.Quotient.mk q.val x.val)

theorem norm_le (S : Finset (𝓞 F)) (X : ℝ) (q : ↥(TileIndex.moduli F X))
    (χ : Tests q.val) (x : S) : ‖values S X q χ x‖ ≤ 1 := by
  letI := TileIndex.finite_quotient F q
  exact PrimitiveOrthogonality.norm_le_one χ.val _

theorem size (S : Finset (𝓞 F)) (k : ℕ) {l A H W X δ L D : ℝ} {K : ℕ}
    (hl : 0 < l) (ha : 0 ≤ A) (hH : 0 < H) (hW : 1 < W) (hX : 0 < X) (hδ : 0 < δ)
    (hL : 0 ≤ L) (hd : 1 ≤ D)
    (hK : (A*H)^Module.finrank ℚ F < W^(K+1))
    (hr : ∀ x ∈ S, RoughPrime.rough F W x)
    (hb : ∀ x ∈ S, ∀ σ : F →+* ℂ, l*H ≤ ‖σ (algebraMap (𝓞 F) F x)‖ ∧
      ‖σ (algebraMap (𝓞 F) F x)‖ ≤ A*H)
    (z : 𝓞 F) (M : ℕ) (hm : H^k ≤ (M:ℝ)) (hM : (M:ℝ) ≤ D * H^k)
    (cube : ∀ y : Fin k → ↥S, ∏ i, (y i).val ∈
          TileProgression.points (RingOfIntegers.basis F) z M)
    (p : S → ℝ) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ L) (hs : ∑ x, p x ≤ 1) :
    let d := Module.finrank ℚ F
    let U := (TileWindow.centers F (A/l) 1 1).card
    let V := (D * H^k)^d * (((U:ℝ) * 2^(k*K))^k * L^k)
    (d:ℝ)*X^2 / H^k * V ≤ δ^(2*k) / 2 →
    ((ScreenPrune.flags p (values S X) δ).card : ℝ) ≤ 2*V/δ^(2*k) := by
  intro d U V hsmall
  let b := RingOfIntegers.basis F
  let T := TileProgression.points b z M
  let C := ((U:ℝ) * 2^(k*K))^k * L^k
  let ε := (d:ℝ)*X^2 / H^k
  let f : (Fin k → ↥S) → ↥T := fun y => ⟨∏ i, (y i).val, cube y⟩
  have hdim : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 F)) = d :=
    (Module.finrank_eq_card_basis b).symm.trans (RingOfIntegers.rank F)
  have hm' : 0 < (M:ℝ) := (pow_pos hH k).trans_le hm
  have hm0 : 0 < M := by exact_mod_cast hm'
  have card : (Fintype.card ↥T : ℝ) = (M:ℝ)^d := by
    rw [Fintype.card_coe, TileProgression.card_points, hdim, Nat.cast_pow]
  letI : Nonempty ↥T := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_coe, TileProgression.card_points]
    exact pow_pos hm0 _)
  have hV : (Fintype.card ↥T:ℝ)*C ≤ V := by
    rw [card]
    exact mul_le_mul (pow_le_pow_left₀ hm'.le hM d) (le_refl C)
      (show 0 ≤ C by unfold C; positivity)
      (pow_nonneg (mul_nonneg (zero_le_one.trans hd) (pow_pos hH k).le) d)
  have he : 0 ≤ ε := by unfold ε; positivity
  have hmultip : ∀ q : ↥(TileIndex.moduli F X), ∀ χ : Tests q.val, ∀ y : Fin k → ↥S,
      values T X q χ (f y) = ∏ i, values S X q χ (y i) := by
    intro q χ y
    change χ.val (Ideal.Quotient.mk q.val (∏ i, (y i).val)) = _
    rw [map_prod, map_prod]
    rfl
  refine (ScreenPrune.flags_bound f p (values T X) (values S X) (M := C) (ε := ε)
    (fun y => (hp y).1)
    (ProductFibers.box S f Subtype.val (fun _ => rfl) hW hl ha hH hK hr hb p hL hp)
    (ProductFibers.total_le f p (fun y => (hp y).1) hs)
    he hδ (norm_le T X) hmultip ?_
    ((mul_le_mul_of_nonneg_left hV he).trans hsmall)).trans ?_
  · intro q r hqr χ ψ
    have hi := (TileIndex.mem F hX q.val).mp q.property
    have hj := (TileIndex.mem F hX r.val).mp r.property
    have h := ResidueCancellation.offdiag b z M hm0 hi.1 hj.1
      (fun eq => hqr (Subtype.ext eq)) hi.2 hj.2 χ.val ψ.val χ.property ψ.property
    rw [hdim] at h
    exact h.trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hH k) hm)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hV (by norm_num))
      (by positivity)

end PrimitiveFlags
#print axioms PrimitiveFlags.norm_le
#print axioms PrimitiveFlags.size
