import BarCocycle
import CycleSpace
import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic

/-!
# From the third group homology of GL₂ to rational pre-Bloch symbols

This module works on mathlib's inhomogeneous bar complex with trivial
rational coefficients. The formula descends to homology. The size of
the image and its relation to stable K-theory are separate questions.
-/
noncomputable section
namespace ZagierBridge.Bar
open TauCeti CategoryTheory groupHomology Finsupp
open scoped Classical TensorProduct Matrix
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 400000

abbrev coeff (F : Type) [Field F] := Rep.trivial ℚ (Group2 F) ℚ
abbrev H₃ (F : Type) [Field F] := groupHomology (coeff F) 3

variable {F : Type} [Field F] (v : Point F)

def scalar (g h k : Group2 F) : ZagierSymbols.Ambient F :=
  (1:ℚ) ⊗ₜ[ℤ] value v g h k

def eval : ((Fin 3 → Group2 F) →₀ ℚ) →ₗ[ℚ] ZagierSymbols.Ambient F :=
  linearCombination ℚ (fun g => scalar v (g 0) (g 1) (g 2))

def onChains : (inhomogeneousChains (coeff F)).X 3 ⟶
    ModuleCat.of ℚ (ZagierSymbols.Ambient F) := ModuleCat.ofHom (eval v)

variable [Infinite F]

theorem scalar_closed (g h k l : Group2 F) :
    scalar v h k l - scalar v (g*h) k l + scalar v g (h*k) l -
      scalar v g h (k*l) + scalar v g h k = 0 := by
  simp only [scalar,← TensorProduct.tmul_sub,← TensorProduct.tmul_add,cocycle,TensorProduct.tmul_zero]

theorem zero_single (u : Fin 4 → Group2 F) (q : ℚ) :
    eval v (inhomogeneousChains.d (coeff F) 3 (single u q)) = 0 := by
  rw [inhomogeneousChains.d_single,Rep.trivial_ρ_apply,Fin.sum_univ_four]
  simp only [eval,map_add,map_smul,linearCombination_single]
  norm_num
  have h := congrArg (fun a => q • a) (scalar_closed v (u 0) (u 1) (u 2) (u 3))
  simp only [smul_sub,smul_add,smul_zero] at h
  change q • scalar v (u 1) (u 2) (u 3) +
    (-(q • scalar v (u 0 * u 1) (u 2) (u 3)) + q • scalar v (u 0) (u 1 * u 2) (u 3) +
    -(q • scalar v (u 0) (u 1) (u 2 * u 3)) + q • scalar v (u 0) (u 1) (u 2)) = 0
  exact Eq.trans (by abel) h

theorem zero_boundary :
    (inhomogeneousChains (coeff F)).d 4 3 ≫ onChains v = 0 := by
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  exact zero_single v

def fromHomology : H₃ F ⟶ ModuleCat.of ℚ (ZagierSymbols.Ambient F) :=
  ((inhomogeneousChains (coeff F)).sc 3).descHomology
    (((inhomogeneousChains (coeff F)).sc 3).iCycles ≫ onChains v)
    (by
      rw [← Category.assoc,CategoryTheory.ShortComplex.toCycles_i]
      change (inhomogeneousChains (coeff F)).d ((ComplexShape.down ℕ).prev 3) 3 ≫ onChains v = 0
      rw [(ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 4 3 from rfl)]
      exact zero_boundary v)

theorem on_cycles : groupHomology.π (coeff F) 3 ≫ fromHomology v =
    iCycles (coeff F) 3 ≫ onChains v :=
  ((inhomogeneousChains (coeff F)).sc 3).π_descHomology _ _

end ZagierBridge.Bar
#print axioms ZagierBridge.Bar.zero_boundary
#print axioms ZagierBridge.Bar.fromHomology
#print axioms ZagierBridge.Bar.on_cycles
