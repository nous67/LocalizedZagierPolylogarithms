import GoncharovFullSymbol
import GoncharovPeriodRational

/-!
# Rational differentials read from the full cut

The full cut is an antisymmetric tensor. In weight two passage to the
exterior square multiplies it by two. The classical symbol is the negative
of the corresponding correlator, so its normalized projection includes
the factor -1/2. In higher weights the mixed projection selects one order
of the tensor factors. The sign of the lower symbol cancels the input sign.

Projection to the primitive part is explicit. It fixes the classical
letters. Identifying the whole kernel of this projected differential
with the full primitive kernel requires an additional argument.
-/
noncomputable section
open scoped TensorProduct Classical
open GoncharovPeriod Goncharov
namespace GoncharovCut.Presentation.Full
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 370000
set_option synthInstance.maxSize 680
set_option maxRecDepth 3500

variable {F : Type} [Field F]

private theorem swap_pair (u v : G F) :
    exteriorPower.ιMulti ℚ 2 ![u,v] = -exteriorPower.ιMulti ℚ 2 ![v,u] := by
  have h := (exteriorPower.ιMulti ℚ 2 (M:=G F)).map_swap ![v,u] (show (0 : Fin 2) ≠ 1 by decide)
  have e : ![v,u] ∘ Equiv.swap 0 1 = ![u,v] := by funext i; fin_cases i <;> simp
  rw [e] at h
  exact h

def exterior (F : Type) [Field F] : G F ⊗[ℚ] G F →ₗ[ℚ] ⋀[ℚ]^2 (G F) :=
  TensorProduct.lift (LinearMap.mk₂ ℚ (fun u v : G F => exteriorPower.ιMulti ℚ 2 ![u,v])
    (by intro u v w; dsimp only; rw [AlternatingMap.map_vecCons_add])
    (by intro c u v; dsimp only; rw [AlternatingMap.map_vecCons_smul])
    (by
      intro u v w
      dsimp only
      rw [swap_pair u (v+w),swap_pair u v,swap_pair u w,AlternatingMap.map_vecCons_add,neg_add])
    (by
      intro c u v
      dsimp only
      rw [swap_pair u (c • v),swap_pair u v,AlternatingMap.map_vecCons_smul,smul_neg]))

theorem exterior_tmul (u v : G F) :
    exterior F (u ⊗ₜ[ℚ] v) = exteriorPower.ιMulti ℚ 2 ![u,v] := rfl

variable (W : Submodule ℚ (Free F))

def logSquare : Square W →ₗ[ℚ] G F ⊗[ℚ] G F :=
  TensorProduct.map (LinearMap.snd ℚ _ _) (LinearMap.snd ℚ _ _)

def baseProject : Square W →ₗ[ℚ] ⋀[ℚ]^2 (G F) :=
  (-(1/2) : ℚ) • (exterior F).comp (logSquare W)

def mixed : Square W →ₗ[ℚ] Space W ⊗[ℚ] G F :=
  TensorProduct.map (LinearMap.fst ℚ _ _) (LinearMap.snd ℚ _ _)

theorem baseProject_neg_wedge (q p : G F) :
    baseProject W (-wedge (0,q) (0,p)) = exteriorPower.ιMulti ℚ 2 ![q,p] := by
  simp only [baseProject,logSquare,wedge,LinearMap.smul_apply,LinearMap.comp_apply,
    map_neg,map_sub,TensorProduct.map_tmul,LinearMap.snd_apply,exterior_tmul]
  rw [swap_pair p q]
  module

theorem mixed_wedge (z : Space W) (p : G F) :
    mixed W (wedge (z,0) (0,p)) = z ⊗ₜ[ℚ] p := by
  simp [mixed,wedge]

def projectK {W : Submodule ℚ (Free F)} (B : Coalgebra F (Space W)) (m : ℕ) :
    Space W →ₗ[ℚ] ↥(B.K (m+2)) :=
  (B.projK (m+2)).codRestrict _ (B.projK_mem (m+2))

theorem projectK_fix {W : Submodule ℚ (Free F)} (B : Coalgebra F (Space W)) (m : ℕ)
    (x : B.K (m+2)) : projectK B m x.val = x :=
  Subtype.ext (B.projK_fix (m+2) x.val x.property.1 x.property.2)

variable (ha : Arel F ≤ W) (hc : Presentation.Compatible W) (d₁ : Space W →ₗ[ℚ] Square W)
  (hd : ∀ L, d₁ (cor W L) = cut W L)

abbrev truncated := coalgebra W ((basic_le_Arel F).trans ha) hc

def baseMap : ↥((truncated W ha hc).K 2) →ₗ[ℚ] ⋀[ℚ]^2 (G F) :=
  (baseProject W).comp (d₁.comp ((truncated W ha hc).K 2).subtype)

def stepMap (m : ℕ) :
    ↥((truncated W ha hc).K (m+1+2)) →ₗ[ℚ] ↥((truncated W ha hc).K (m+2)) ⊗[ℚ] G F :=
  ((projectK (truncated W ha hc) m).rTensor (G F)).comp
    ((mixed W).comp (d₁.comp ((truncated W ha hc).K (m+1+2)).subtype))

include hd in
theorem baseMap_letter (x : Fˣ) :
    baseMap W ha hc d₁ ((truncated W ha hc).letter 2 (by decide) x) =
      exteriorPower.ιMulti ℚ 2 ![log (1-(x:F)), log (x:F)] := by
  change baseProject W (d₁ (-cor W [1,0,(x:F)])) = _
  rw [map_neg,hd,cut_two W ha,baseProject_neg_wedge]

include hd in
theorem stepMap_letter (m : ℕ) (x : Fˣ) :
    stepMap W ha hc d₁ m ((truncated W ha hc).letter (m+1+2) (by omega) x) =
      (truncated W ha hc).letter (m+2) (by omega) x ⊗ₜ[ℚ] log (x:F) := by
  change (projectK (truncated W ha hc) m).rTensor (G F)
    (mixed W (d₁ (-cor W (1 :: (List.replicate (m+2) 0 ++ [(x:F)]))))) = _
  rw [map_neg,hd,cut_step W ha,map_neg,mixed_wedge,← TensorProduct.neg_tmul,
    LinearMap.rTensor_tmul]
  exact congrArg (fun z => z ⊗ₜ[ℚ] log (x:F))
    (projectK_fix (truncated W ha hc) m ((truncated W ha hc).letter (m+2) (by omega) x))

variable (p : ∀ m : ℕ, ↥((truncated W ha hc).K (m+2)) →ₗ[ℚ]
    (PeriodCriterion.Place F (m+2) → ℝ))

def rationalData : RationalData (truncated W ha hc) where
  base := baseMap W ha hc d₁
  step := stepMap W ha hc d₁
  period := p

variable [NumberField F] (i : ℕ) (η : ℝ)

include hd in
theorem rationalData_formulas
    (hp : ∀ m, m ≤ i → ∀ (x : Points F η) (σ : PeriodCriterion.Place F (m+2)),
      p m ((truncated W ha hc).letter (m+2) (by omega) (asUnit x)) σ =
        normalized (m+2) (σ.val.embedding x.val)) :
    (rationalData W ha hc d₁ p).Formulas i η :=
  ⟨fun x => baseMap_letter W ha hc d₁ hd (asUnit x),
    fun m _ x => stepMap_letter W ha hc d₁ hd m (asUnit x), hp⟩

end GoncharovCut.Presentation.Full
#print axioms GoncharovCut.Presentation.Full.baseMap_letter
#print axioms GoncharovCut.Presentation.Full.stepMap_letter
#print axioms GoncharovCut.Presentation.Full.rationalData_formulas
