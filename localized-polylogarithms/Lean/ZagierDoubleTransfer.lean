import ZagierPrimitiveQuotient

/-!
# Transfer of a regulator through a map doubling the period

An integral comparison of symbol groups may double the periods, as when
changing the alternating convention on the first boundary. Divide by two
only in the rational target of the regulator. Doubling on the transferred
image embeds it in the original image, which preserves finite generation.
-/

noncomputable section
open ZagierIntegral ZagierReference
namespace BBDR
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 3400

variable (F : Type) [Field F] (i : ℕ) (A : Packet F i)
    (f : B F (globalValues F) i →+ A.B)
    (hf : ∀ x, δ F (globalValues F) i x = 0 → A.δ (f x) = 0)
    (hp : ∀ x, A.π (f x) = (2:ℤ) • π F (globalValues F) i x)
    {K : Type} [AddCommGroup K] [Module ℚ K]
    (g : ↥A.δ.ker →+ K) (reg : K →ₗ[ℚ] Reg F i)
    (hc : ∀ x, reg (g x) = ((i+1).factorial:ℝ) • A.π x.val)

def primitiveMap : ↥(Primitives F (globalValues F) i) →+ ↥A.δ.ker where
  toFun x := ⟨f x.val,hf x.val x.property⟩
  map_zero' := Subtype.ext (map_zero f)
  map_add' x y := Subtype.ext (map_add f x.val y.val)

def transfer : ↥(Primitives F (globalValues F) i) →+ K :=
  (1/2 : ℚ) • (g.comp (primitiveMap F i A f hf))

theorem transfer_double (x : Primitives F (globalValues F) i) :
    (2:ℚ) • transfer F i A f hf g x = g (primitiveMap F i A f hf x) := by
  change (2:ℚ) • (1/2:ℚ) • g (primitiveMap F i A f hf x) = _
  rw [smul_smul]
  norm_num

include hp hc in
theorem transfer_reg (x : Primitives F (globalValues F) i) :
    reg (transfer F i A f hf g x) =
      ((i+1).factorial : ℝ) • π F (globalValues F) i x.val := by
  apply smul_right_injective (Reg F i) (by norm_num : (2:ℚ) ≠ 0)
  dsimp only
  rw [← map_smul reg,transfer_double,hc]
  change ((i+1).factorial : ℝ) • A.π (f x.val) = _
  rw [hp,← Int.cast_smul_eq_zsmul ℚ,smul_comm]
  norm_num

theorem transfer_fg (hfg : g.range.FG) : (transfer F i A f hf g).range.FG := by
  let R := (transfer F i A f hf g).range
  have hd (x : R) : (2:ℚ) • x.val ∈ g.range := by
    obtain ⟨y,hy⟩ := x.property
    exact ⟨primitiveMap F i A f hf y,by rw [← hy,transfer_double]⟩
  let D : ↥R →+ ↥g.range :=
    { toFun := fun x => ⟨(2:ℚ) • x.val,hd x⟩
      map_zero' := Subtype.ext (smul_zero _)
      map_add' := fun x y => Subtype.ext (smul_add _ x.val y.val) }
  haveI := (AddGroup.fg_iff_addSubgroup_fg _).mpr hfg
  haveI : Module.Finite ℤ ↥g.range := Module.Finite.iff_addGroup_fg.mpr inferInstance
  apply (AddGroup.fg_iff_addSubgroup_fg _).mp
  apply Module.Finite.iff_addGroup_fg.mp
  apply Module.Finite.of_injective D.toIntLinearMap
  intro x y he
  exact Subtype.ext (smul_right_injective K (by norm_num : (2:ℚ) ≠ 0)
    (congrArg Subtype.val he))

end BBDR
#print axioms BBDR.primitiveMap
#print axioms BBDR.transfer_double
#print axioms BBDR.transfer_reg
#print axioms BBDR.transfer_fg
