import ZagierWedgeCheck
import ZagierDouble
import ZagierDoubleTransfer
import ZagierRegulator

/-!
# A regulator comparison for a skew boundary suffices

The boundary at weight two need only come from a skew pairing. It may be
the modified wedge with (-x) paired with x equal to zero. No integral
inversion relation is required in the ordinary alternating exterior square.
-/
noncomputable section
open Module NumberField PeriodCriterion ZagierIntegral ZagierReference
open scoped Classical TensorProduct
namespace BBDR
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 600
set_option maxRecDepth 4300
variable (F : Type) [Field F] {W : Type} [AddCommGroup W]
  (p : Additive Fˣ →ₗ[ℤ] Additive Fˣ →ₗ[ℤ] W)

def skewBoundary (a : F) := p (logZ F (1-a)) (logZ F a)

abbrev packet (i : ℕ) := altData F (skewBoundary F p) i

variable (i : ℕ) {K : Type} [AddCommGroup K] [Module ℚ K]
    (g : ↥(packet F p i).δ.ker →+ K) (reg : K →ₗ[ℚ] Reg F i)
    (hc : ∀ x, reg (g x) = ((i+1).factorial:ℝ) • (packet F p i).π x.val)

include hc in
theorem from_skew (hs : ∀ x y, p x y + p y x = 0) :
    ∃ ψ : ↥(Primitives F (globalValues F) i) →+ K,
      (∀ x, reg (ψ x) = ((i+1).factorial:ℝ) • π F (globalValues F) i x.val) ∧
      (g.range.FG → ψ.range.FG) ∧
      Submodule.span ℚ (Set.range ψ) ≤ Submodule.span ℚ (Set.range g) := by
  obtain ⟨f,_,hf,hp⟩ := double F (skewBoundary F p)
    (ZagierWedgeCheck.d F p hs) (ZagierWedgeCheck.d_bot F p hs) i
  refine ⟨transfer F i (packet F p i) f hf g,
    transfer_reg F i (packet F p i) f hf hp g reg hc,
    transfer_fg F i (packet F p i) f hf g,?_⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  apply Submodule.smul_mem _ (1/2:ℚ)
  exact Submodule.subset_span ⟨primitiveMap F i (packet F p i) f hf x,rfl⟩

include hc in
theorem from_modified (h : ∀ x : Fˣ, p (Additive.ofMul (-x)) (Additive.ofMul x) = 0) :
    ∃ ψ : ↥(Primitives F (globalValues F) i) →+ K,
      (∀ x, reg (ψ x) = ((i+1).factorial:ℝ) • π F (globalValues F) i x.val) ∧
      (g.range.FG → ψ.range.FG) ∧
      Submodule.span ℚ (Set.range ψ) ≤ Submodule.span ℚ (Set.range g) :=
  from_skew F p i g reg hc (ZagierWedgeCheck.skew_of_modified F p h)

variable [NumberField F] (k : Basis (Place F (i+2)) ℚ K)
  (hk : (basis F i).det (fun j => reg (k j)) ≠ 0)

include hc hk in
theorem skew_diagram (hs : ∀ x y, p x y + p y x = 0) :
    Nonempty (Zagier.Diagram F i) := by
  obtain ⟨ψ,hψ,_,_⟩ := from_skew F p i g reg hc hs
  exact ⟨{ K := K, k := k, reg := reg, independent := hk, ψ := ψ, commutes := hψ }⟩

include hc hk in
theorem skew_span (hs : ∀ x y, p x y + p y x = 0)
    (earlier : ∀ j, j < i → Nonempty (Zagier.Diagram F j)) :
    Submodule.span ℚ (Set.range g) = ⊤ := by
  obtain ⟨ψ,hψ,_,hle⟩ := from_skew F p i g reg hc hs
  let R : Zagier.Diagram F i :=
    { K := K, k := k, reg := reg, independent := hk, ψ := ψ, commutes := hψ }
  exact top_unique ((Zagier.primitive_span F i R earlier).ge.trans hle)

end BBDR
#print axioms BBDR.from_skew
#print axioms BBDR.from_modified
#print axioms BBDR.skew_diagram
#print axioms BBDR.skew_span
