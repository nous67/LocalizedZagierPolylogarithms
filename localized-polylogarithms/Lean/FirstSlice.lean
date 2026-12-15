import LabelGrid
import FreeCancellation

/-!
# Lipschitz weights in residue mixing over a number field

The free single-label tests on unit characters are the only cancellation
input. The rest of the tuple may have an arbitrary finite law satisfying
the unweighted atom cap. The weight is defined only on the actual
finite alphabet and regularity is used solely in the first variable.
-/

noncomputable section
open NumberField Finset MixingTransfer UnitMixing
open scoped Classical
namespace FirstSlice

variable {F : Type} [Field F] {C J Ξ : Type*} [Fintype J] [Fintype Ξ]
  {b : Module.Basis J ℤ (𝓞 F)} {H δ R B η L : ℝ}
  {S : C → Finset (𝓞 F)} {w : C → 𝓞 F → ℝ}
  {i : C} {f : Ideal (𝓞 F)} [Fintype (𝓞 F ⧸ f)ˣ]

omit [Fintype J] [Fintype Ξ] in
theorem law (hw : ∀ x ∈ S i, 0 < w i x) (ht : ∑ x ∈ S i, w i x = 1)
    (u : ↥(S i) → (𝓞 F ⧸ f)ˣ) :
    Law (ModeLift.residueLaw (fun x => w i x.val) u) := by
  apply ModeLift.law (fun x : ↥(S i) => w i x.val) u (fun x => (hw x.val x.property).le)
  rw [Finset.sum_coe_sort (S i) (w i)]
  exact ht.le

/-- Quantitative version of the unit mixing estimate of Proposition 7.7. -/
theorem mix {n : ℕ} (h : FreeCancellation.Tests b H δ S w i f)
    (hw : ∀ x ∈ S i, 0 < w i x) (ht : ∑ x ∈ S i, w i x = 1)
    (u : ↥(S i) → (𝓞 F ⧸ f)ˣ) (hu : ∀ x, (u x).val = Ideal.Quotient.mk f x.val)
    (hz : ∀ x ∈ S i, ∀ j, |AmbientTile.scaled b H x j| ≤ R)
    {q : Ξ → (𝓞 F ⧸ f)ˣ → ℝ} (hq : Law q)
    (hcap : ∀ v, (n:ℝ) * (∑ ξ, q ξ v) ≤ B^2)
    (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hη : 0 < η) (hL : 0 ≤ L)
    (W : ↥(S i) × Ξ → ℂ) (hW : ∀ v, ‖W v‖ ≤ 1)
    (hlip : ∀ x y : ↥(S i), ∀ ξ, ‖W (x,ξ)-W (y,ξ)‖ ≤
      L * dist (AmbientTile.scaled b H x.val) (AmbientTile.scaled b H y.val)) :
    scaled n (center (mass (joint (ModeLift.residueLaw (fun x => w i x.val) u) q) W)) ≤
      ((⌊2*R/η⌋₊:ℝ)+1)^Fintype.card J * (δ*B) + L*η*B := by
  let z := fun x : ↥(S i) => AmbientTile.scaled b H x.val
  have hz' (x : ↥(S i)) (j : J) : |z x j| ≤ R := hz x.val x.property j
  let k := LabelGrid.index z hη hz'
  obtain ⟨a,ha,herr⟩ := LabelGrid.approximate z hη hz' W hL hW hlip
  have hs := FreeCancellation.cells h k (fun c =>
    ⟨LabelGrid.interval c,LabelGrid.connected c,fun x => LabelGrid.index_eq z hη hz' x c⟩) u hu
  have hm := slice_mixing (law hw ht u) hq k W a hδ hB
    (mul_nonneg hL hη.le) ha herr hcap hs
  rw [LabelGrid.card_code,Nat.cast_pow,Nat.cast_add,Nat.cast_one] at hm
  exact hm

/-- The constant Fourier coefficient of the weighted product is bounded
by the total mass of the unweighted product. -/
theorem mass_le_one {Ω G : Type*} [Fintype Ω] [CommGroup G] [Fintype G]
    {p : Ω → G → ℝ} {q : Ξ → G → ℝ} (hp : Law p) (hq : Law q)
    (W : Ω × Ξ → ℂ) (hW : ∀ v, ‖W v‖ ≤ 1) :
    ‖∑ u, mass (joint p q) W u‖ ≤ 1 := by
  have h := joint_law hp hq
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum fun u _ => ?_) h.total)
  simpa only [one_mul] using (mass_le (w := W) h.nonneg hW u)

end FirstSlice
#print axioms FirstSlice.law
#print axioms FirstSlice.mix
#print axioms FirstSlice.mass_le_one
