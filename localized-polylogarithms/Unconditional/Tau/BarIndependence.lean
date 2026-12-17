import BarHomology

/-!
# Independence of the base point on H₃

An explicit prism gives a coboundary between the cochains from any two
base points. In particular the induced map kills cycles supported on
elements fixing a common projective point.
-/
noncomputable section
namespace ZagierBridge.Bar
open TauCeti CategoryTheory groupHomology Finsupp
open scoped Classical TensorProduct Matrix
set_option maxHeartbeats 6000000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 390000

variable {F : Type} [Field F]

def prism (a b c x y z : Point F) : preBloch F :=
  tet a x y z - tet a b y z + tet a b c z

theorem prism_action (g : Group2 F) (a b c x y z : Point F) :
    prism (g • a) (g • b) (g • c) (g • x) (g • y) (g • z) = prism a b c x y z := by
  simp only [prism,invariant]

theorem prism_identity [Infinite F] (a b c d x y z w : Point F) :
    tet x y z w - tet a b c d =
      prism b c d y z w - prism a c d x z w + prism a b d x y w - prism a b c x y z := by
  rw [← sub_eq_zero]
  calc
    _ = (tet x y z w - tet a y z w + tet a x z w - tet a x y w + tet a x y z) -
        (tet b y z w - tet a y z w + tet a b z w - tet a b y w + tet a b y z) +
        (tet b c z w - tet a c z w + tet a b z w - tet a b c w + tet a b c z) -
        (tet b c d w - tet a c d w + tet a b d w - tet a b c w + tet a b c d) := by
          unfold prism
          abel
    _ = 0 := by rw [five,five,five,five]; simp

variable (v w : Point F)

def changePoint (g h : Group2 F) : preBloch F :=
  prism v (g • v) ((g*h) • v) w (g • w) ((g*h) • w)

def transition (g h : Group2 F) : ZagierSymbols.Ambient F :=
  (1:ℚ) ⊗ₜ[ℤ] changePoint v w g h

def compareChains : ((Fin 2 → Group2 F) →₀ ℚ) →ₗ[ℚ] ZagierSymbols.Ambient F :=
  linearCombination ℚ (fun g => transition v w (g 0) (g 1))

def comparison : (inhomogeneousChains (coeff F)).X 2 ⟶
    ModuleCat.of ℚ (ZagierSymbols.Ambient F) := ModuleCat.ofHom (compareChains v w)

variable [Infinite F]

theorem transition_eq (g h k : Group2 F) :
    scalar w g h k - scalar v g h k =
      transition v w h k - transition v w (g*h) k + transition v w g (h*k) -
      transition v w g h := by
  have e := prism_identity v (g • v) ((g*h) • v) ((g*h*k) • v)
    w (g • w) ((g*h) • w) ((g*h*k) • w)
  have e' := prism_action g v (h • v) ((h*k) • v) w (h • w) ((h*k) • w)
  simp only [← mul_smul,← mul_assoc] at e'
  rw [e'] at e
  simp only [scalar,transition,← TensorProduct.tmul_sub,← TensorProduct.tmul_add,value,
    changePoint,← mul_assoc,e]

theorem transition_single (u : Fin 3 → Group2 F) (q : ℚ) :
    eval w (single u q) - eval v (single u q) =
      compareChains v w (inhomogeneousChains.d (coeff F) 2 (single u q)) := by
  rw [inhomogeneousChains.d_single,Rep.trivial_ρ_apply,Fin.sum_univ_three]
  simp only [eval,compareChains,map_add,map_smul,linearCombination_single]
  norm_num
  have h := congrArg (fun a => q • a) (transition_eq v w (u 0) (u 1) (u 2))
  simp only [smul_sub,smul_add] at h
  rw [h]
  change _ = q • transition v w (u 1) (u 2) +
    (-(q • transition v w (u 0 * u 1) (u 2)) + q • transition v w (u 0) (u 1 * u 2) +
      -(q • transition v w (u 0) (u 1)))
  abel

theorem coboundary :
    onChains w - onChains v = (inhomogeneousChains (coeff F)).d 3 2 ≫ comparison v w := by
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  exact transition_single v w

theorem independent : fromHomology w = fromHomology v := by
  rw [← cancel_epi (groupHomology.π (coeff F) 3),on_cycles,on_cycles,← sub_eq_zero,
    ← Preadditive.comp_sub,coboundary,← Category.assoc]
  exact (show iCycles (coeff F) 3 ≫ (inhomogeneousChains (coeff F)).d 3 2 = 0 from
    (inhomogeneousChains (coeff F)).iCycles_d 3 2) ▸ Limits.zero_comp

end ZagierBridge.Bar
#print axioms ZagierBridge.Bar.coboundary
#print axioms ZagierBridge.Bar.independent
