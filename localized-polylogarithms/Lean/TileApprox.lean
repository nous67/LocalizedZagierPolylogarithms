import SiftedLaws
import AmbientTile

/-!
# Uniform congruence and archimedean approximation

A single sequence of finite rough alphabets, pairwise coprime across
labels, supplies algebraic integers in prescribed unit classes with
prescribed archimedean values. The targets range over a bounded ball in
the full mixed space, including all real and complex places.
-/
noncomputable section
open NumberField Finset Filter Real Module.Free
open scoped Classical
namespace TileApprox
open TileScales SiftedLaws
open NumberField.mixedEmbedding (mixedSpace)

variable (F : Type) [Field F] [NumberField F]

/-- The real extension of the integral basis map. -/
def chart : (ChooseBasisIndex ℤ (𝓞 F) → ℝ) ≃L[ℝ] mixedSpace F :=
  (mixedEmbedding.latticeBasis F).equivFun.symm.toContinuousLinearEquiv

def width : ℝ := ‖(chart F).toContinuousLinearMap‖

def bound (R : ℝ) : ℝ := ‖(chart F).symm.toContinuousLinearMap‖ * R

def window (R : ℝ) : ℝ :=
  (bound F R + 1) * TileWindow.radius (RingOfIntegers.basis F) 0

theorem window_nonneg {R : ℝ} (hR : 0 ≤ R) : 0 ≤ window F R := by
  unfold window bound
  exact mul_nonneg (by positivity) (TileWindow.radius_nonneg _ le_rfl)

theorem chart_scaled (H : ℝ) (x : 𝓞 F) :
    chart F (AmbientTile.scaled (RingOfIntegers.basis F) H x) =
      H⁻¹ • mixedEmbedding F (algebraMap (𝓞 F) F x) := by
  let b := RingOfIntegers.basis F
  change (mixedEmbedding.latticeBasis F).equivFun.symm (AmbientTile.scaled b H x) = _
  rw [Module.Basis.equivFun_symm_apply]
  conv_rhs => rw [← b.sum_repr x, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, smul_smul,
    mixedEmbedding.latticeBasis_apply, integralBasis_apply]
  simp only [AmbientTile.scaled, Module.Basis.equivFun_apply, div_eq_inv_mul]
  rfl

/-- Find one admissible tile all of whose scaled algebraic integers
are close to the given mixed archimedean target. -/
theorem cover {H R : ℝ} {M : ℕ} (hH : 0 < H) (hm : 0 < M) (hM : (M:ℝ) ≤ H)
    (y : mixedSpace F) (hy : ‖y‖ ≤ R) :
    ∃ z ∈ TileWindow.centers F (window F R) H M,
      ∀ x ∈ TileProgression.points (RingOfIntegers.basis F) (M • z) M,
        ‖H⁻¹ • mixedEmbedding F (algebraMap (𝓞 F) F x) - y‖ ≤ width F * ((M:ℝ) / H) := by
  let b := RingOfIntegers.basis F
  let p := (chart F).symm y
  have hp : ‖p‖ ≤ bound F R :=
    ((chart F).symm.toContinuousLinearMap.le_opNorm y).trans
      (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  obtain ⟨z,hz,_⟩ := AmbientTile.partition b hH hm p
  refine ⟨z, AmbientTile.mem_centers b hH hm hM ((norm_nonneg p).trans hp) hz hp, ?_⟩
  intro x hx
  have hdist := AmbientTile.distance b hH ((AmbientTile.scaled_mem b hH x z).mpr hx) hz
  rw [dist_eq_norm] at hdist
  have h : ‖chart F (AmbientTile.scaled b H x - p)‖ ≤ width F * ((M:ℝ) / H) :=
    ((chart F).toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hdist (norm_nonneg _))
  rw [map_sub, show chart F p = y from (chart F).apply_symm_apply _, chart_scaled] at h
  exact h

theorem resolution (A : ℝ) :
    ∀ᶠ t : ℕ in atTop,
      let M := side (Module.finrank ℚ F) t
      0 < M ∧ (M:ℝ) ≤ height t ∧ width F * ((M:ℝ)/height t) ≤ exp (-A*t) := by
  filter_upwards [side_bounds (Module.finrank ℚ F) (A+1),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (width F))]
      with t ht hw
  obtain ⟨_,_,hub,hpos,hr⟩ := ht
  refine ⟨by exact_mod_cast hpos,hub,?_⟩
  have hc : width F ≤ exp t :=
    hw.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  refine (mul_le_mul hc hr (by unfold height; positivity) (exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact le_of_eq (by congr 1; ring)

/-- The actual mesh size in the mixed space, retaining the constant
from the linear coordinate change. -/
def mesh (t : ℕ) := width F * ((side (Module.finrank ℚ F) t:ℝ) / height t)

theorem mesh_bound :
    ∀ᶠ t : ℕ in atTop, mesh F t ≤
      2 * width F * exp (-tau t / (2 * ((Module.finrank ℚ F:ℝ)+1))) := by
  let d := Module.finrank ℚ F
  filter_upwards [side_bounds d 0, eventually_ge_atTop (1 : ℕ)] with t ht h₁
  let a := exp (-tau t / (2 * ((d:ℝ)+1)))
  have hp : 0 < height t := exp_pos _
  have hl : 2 ≤ (side d t:ℝ) := by
    apply le_trans _ ht.1
    have hh : 1 ≤ (t:ℝ)^3 := one_le_pow₀ (by exact_mod_cast h₁)
    exact le_trans (by linarith only [hh] : (2:ℝ) ≤ 9*(t:ℝ)^3+1) (add_one_le_exp _)
  have hu : (side d t:ℝ) < height t * a + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hp.le (exp_pos _).le)
  have hb : (side d t:ℝ)/height t ≤ 2*a := by
    rw [div_le_iff₀ hp]
    linarith only [hl,hu]
  refine (mul_le_mul_of_nonneg_left hb (show 0 ≤ width F from norm_nonneg _)).trans_eq ?_
  change width F * (2*a) = 2 * width F * a
  ring

/-- Simultaneous abundance of representatives in all archimedean balls
of at least the stated radius, at every allowed unit residue class. -/
def Hits {C : Type*} (U : ℕ → C → Finset (𝓞 F)) (t : ℕ) (R B δ : ℝ) : Prop :=
  ∀ (i : C) (y : mixedSpace F), ‖y‖ ≤ R →
    ∀ q : Ideal (𝓞 F), q ≠ ⊥ → (Ideal.absNorm q : ℝ) ≤ exp (B*t) →
    ∀ v : 𝓞 F ⧸ q, IsUnit v → (height t)^(Module.finrank ℚ F) * exp (-tau t/2) ≤
      (((U t i).filter fun x => Ideal.Quotient.mk q x = v ∧
        ‖(height t)⁻¹ • mixedEmbedding F (algebraMap (𝓞 F) F x) - y‖ ≤ δ).card:ℝ)

theorem hits {C : Type*} {R : ℝ} {U : ℕ → C → Finset (𝓞 F)}
    (rich : TileAbundance.Rich (Module.finrank ℚ F) (windows F (window F R))
      (tilesAt (RingOfIntegers.basis F)) U) {B : ℝ} (hB : 0 ≤ B) :
    ∀ᶠ t : ℕ in atTop, ∀ δ : ℝ, mesh F t ≤ δ → Hits F U t R B δ := by
  filter_upwards [rich.strong B hB, resolution F 0] with t ht hm
  intro δ hδ i y hy q hq hn v hv
  obtain ⟨z,hz,hh⟩ := cover F (show 0 < height t from exp_pos _) hm.1 hm.2.1 y hy
  refine (ht i z hz q hq hn v hv).trans (Nat.cast_le.mpr (card_le_card ?_))
  intro x hx
  obtain ⟨hmem,he⟩ := mem_filter.mp hx
  obtain ⟨hxt,hxu⟩ := mem_inter.mp hmem
  exact mem_filter.mpr ⟨hxu, he, (hh x hxt).trans hδ⟩

/-- The same sets work for all choices of A and B, all archimedean
targets in a bounded ball, all moduli up to exp(B t) and all unit
classes. The stronger subexponential mesh estimate also holds. -/
theorem approximation (C : Type*) [Fintype C] [Nonempty C] {R : ℝ} (hR : 0 ≤ R) :
    ∃ U : ℕ → C → Finset (𝓞 F),
      (∀ t i x, x ∈ U t i → x ≠ 0 ∧ RoughPrime.rough F (exp ((t:ℝ)^2)) x) ∧
      (∀ t i j, i ≠ j → ∀ x ∈ U t i, ∀ y ∈ U t j, IsCoprime x y) ∧
      ∀ B : ℝ, 0 ≤ B →
        (∀ᶠ t : ℕ in atTop, Hits F U t R B
          (2 * width F * exp (-tau t / (2 * ((Module.finrank ℚ F:ℝ)+1))))) ∧
        ∀ A : ℝ, ∀ᶠ t : ℕ in atTop, Hits F U t R B (exp (-A*t)) := by
  obtain ⟨U,hU⟩ := representatives (RingOfIntegers.basis F) C (window_nonneg F hR)
  refine ⟨U,hU.valid,hU.pairwise,fun B hB => ⟨?_,fun A => ?_⟩⟩
  · filter_upwards [hits F hU hB, mesh_bound F] with t ht hm
    exact ht _ hm
  · filter_upwards [hits F hU hB, resolution F A] with t ht hm
    exact ht _ hm.2.2

end TileApprox
#print axioms TileApprox.chart_scaled
#print axioms TileApprox.cover
#print axioms TileApprox.resolution
#print axioms TileApprox.mesh_bound
#print axioms TileApprox.hits
#print axioms TileApprox.approximation
