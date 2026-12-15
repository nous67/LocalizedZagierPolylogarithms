import TileBridge
import TileAbundance
import TileWindow
import RoughAsymptotic

/-!
# Simultaneous probability laws and coprime representatives over number fields

The inputs are a number field, any integral basis, a finite nonempty
set of labels, and a nonnegative window radius. The finite ideal and
characteristic-zero estimates are proved in the imported files.
-/
noncomputable section
open scoped Classical
open NumberField Finset Filter Real
namespace SiftedLaws
open TileStatement TileScales RoughPrime

variable {F : Type} [Field F] [NumberField F] {J : Type*} [Fintype J]

def windows (F : Type) [Field F] [NumberField F] (K : ℝ) (t : ℕ) :=
  TileWindow.centers F K (height t) (side (Module.finrank ℚ F) t)

variable (b : Module.Basis J ℤ (𝓞 F))

def tilesAt (t : ℕ) (z : 𝓞 F) :=
  TileProgression.points b (side (Module.finrank ℚ F) t • z) (side (Module.finrank ℚ F) t)

theorem eventually_nonzero (F : Type) [Field F] [NumberField F] :
    ∀ᶠ t : ℕ in atTop, ∀ x : 𝓞 F, rough F (exp ((t:ℝ)^2)) x → x ≠ 0 := by
  obtain ⟨p⟩ := TileIndex.prime F
  filter_upwards [eventually_ge_atTop (SingularProduct.primeNorm F p)]
    with t ht x hx
  have h : (SingularProduct.primeNorm F p:ℝ) ≤ exp ((t:ℝ)^2) := by
    have ht' : (SingularProduct.primeNorm F p:ℝ) ≤ (t:ℝ) := by exact_mod_cast ht
    exact ht'.trans (le_trans (by nlinarith [sq_nonneg ((t:ℝ)-1/2)])
      (Real.add_one_le_exp ((t:ℝ)^2)))
  rintro rfl
  exact hx p ((SingularProduct.mem_primesUpTo F (exp_pos _) p).mpr h) (zero_mem _)

variable (C : Type*) [Fintype C] [Nonempty C] {K : ℝ}

def cap (F : Type) [Field F] [NumberField F] (C : Type*) [Fintype C] (t : ℕ) :=
  let d := Module.finrank ℚ F
  2 * exp (t:ℝ) * (Fintype.card C : ℝ)^((10*d+1)*t) / (side d t : ℝ)^d

/-- Simultaneous bounds at fixed precision. All translates in the
window and all moduli and unit classes use the very same coloring. -/
theorem fixed (hK : 0 ≤ K) {P : ℝ} (hp : 0 ≤ P) :
    ∀ᶠ t : ℕ in atTop, ∃ a : Sample F C,
      Good (windows F K t) (tilesAt b t) (exp ((t:ℝ)^2)) (cap F C t)
        (exp (P*t)) (exp (-P*t)) a := by
  let d := Module.finrank ℚ F
  have heq : Fintype.card J = d := by
    rw [← Module.finrank_eq_card_basis b, RingOfIntegers.rank]
  have hA := TileWindow.radius_nonneg b hK
  filter_upwards [side_bounds d 0, eventually_nonzero F, TileWindow.count F hK,
      TileIndex.tests F (Fintype.card C) hp,
      TileScales.tests (D := 0) le_rfl hp, TileLaws.eventual F C hA hp,
      RoughCube.mass b (P+4), RoughCube.uniform b P (P+4),
      eventually_gt_atTop 0] with t hs hn hwin htests hcut hnum hmass hcls ht
  let M := side d t
  have hH : 0 < height t := exp_pos _
  have hM : 0 < M := by exact_mod_cast hs.2.2.2.1
  have hw : 1 < exp ((t:ℝ)^2) := Real.one_lt_exp_iff.mpr (by positivity)
  have hz := hwin (height t) hH M hs.2.1
  have htc := htests _ hz
  obtain ⟨hδ,he,hk,hbudget⟩ := hnum
  have hN : 0 < (M:ℝ)^d := by positivity
  have hcost := hbudget M _ hs.2.1 (by positivity) htc
  have hraw (z : 𝓞 F) (_hz : z ∈ windows F K t) :
      1 / exp (t:ℝ) - exp (-(P+4)*t) ≤
      ((sifted F (exp ((t:ℝ)^2)) (tilesAt b t z)).card : ℝ)/(M:ℝ)^d := by
    have h := hmass (M • z) M hs.1
    rw [heq] at h
    exact h
  have hc (z : 𝓞 F) (_hz : z ∈ windows F K t) (q : Ideal (𝓞 F))
      (hq : q ≠ ⊥) (hq' : (Ideal.absNorm q : ℝ) ≤ exp (P*t)) :
      ∃ m : ℝ, ∀ v : 𝓞 F ⧸ q, IsUnit v →
        |(((sifted F (exp ((t:ℝ)^2)) (tilesAt b t z)).filter
          (fun x => Ideal.Quotient.mk q x = v)).card : ℝ)/(M:ℝ)^d - m| ≤ exp (-(P+4)*t) := by
    refine ⟨model F (exp ((t:ℝ)^2)) q, fun v hv => ?_⟩
    have h := hcls (M • z) M hs.1 q hq hq' v hv
    rw [heq] at h
    exact h
  obtain ⟨a,ha⟩ := TileBridge.build C (windows F K t) (tilesAt b t) hw hA hH hN
    (exp_pos _) (exp_pos _) hδ (exp_pos _) hcut.1 hn
    (fun _ hz _ hx => TileWindow.points b hH hM hs.2.2.1 hz hx) hk hraw hc hcost
  exact ⟨a,ha.mono le_rfl he⟩

/-- Theorem 7.3. One sequence before choosing the congruence and
accuracy exponents. The color map is defined on all prime ideals. -/
theorem tiles (hK : 0 ≤ K) :
    ∃ a : ℕ → Sample F C, ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → ∀ᶠ t : ℕ in atTop,
      Good (windows F K t) (tilesAt b t) (exp ((t:ℝ)^2)) (cap F C t)
        (exp (B*t)) (exp (-A*t)) (a t) := by
  let good (t i : ℕ) (a : Sample F C) := Good (windows F K t) (tilesAt b t)
    (exp ((t:ℝ)^2)) (cap F C t) (exp ((i:ℝ)*t)) (exp (-(i:ℝ)*t)) a
  have mono (t i j : ℕ) (a : Sample F C) (hij : i ≤ j) (h : good t j a) : good t i a := by
    have hij' : (i:ℝ) ≤ j := by exact_mod_cast hij
    exact h.mono (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hij' (by positivity)))
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hij') (by positivity)))
  obtain ⟨a,ha⟩ := TileSieve.diagonal (Y := fun _ => Sample F C) good mono
    (fun i => fixed b C hK (Nat.cast_nonneg i))
  refine ⟨a, fun A B _ _ => ?_⟩
  obtain ⟨j,hj⟩ := exists_nat_gt (max A B)
  obtain ⟨hA,hB⟩ := max_lt_iff.mp hj
  filter_upwards [ha j] with t ht
  exact ht.mono (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hB.le (by positivity)))
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hA.le) (by positivity)))

/-- Theorem 7.2, including the stronger H^d exp(-t^(3/2)/2) estimate. -/
theorem representatives (hK : 0 ≤ K) :
    ∃ U : ℕ → C → Finset (𝓞 F),
      TileAbundance.Rich (Module.finrank ℚ F) (windows F K) (tilesAt b) U := by
  obtain ⟨a,ha⟩ := tiles b C hK
  exact TileAbundance.abundant _ _ _ a ha

end SiftedLaws
#print axioms SiftedLaws.eventually_nonzero
#print axioms SiftedLaws.fixed
#print axioms SiftedLaws.tiles
#print axioms SiftedLaws.representatives
