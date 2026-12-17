import CycleSpace
import BlochVolume

/-!
# The algebraic rank problem and the actual Bloch-Wigner periods

The cycle span in the OpenAI comparison is exactly the rational span of
the exterior Bloch group inside the rational pre-Bloch group. The proof
uses the integral fourfold localization theorem for the reverse inclusion.
-/
noncomputable section
namespace ZagierBridge.Bloch
open TauCeti NumberField BBDR BBDR.PeriodDescent Compare
open scoped Classical TensorProduct
set_option maxHeartbeats 3000000
set_option maxRecDepth 4100

variable (F : Type) [Field F] [NumberField F]

omit [NumberField F] in
theorem compatible : ZagierSymbols.Compatible F (regulator F) := by
  intro z
  exact (regulator_class F z.val).trans (global_column_two z.val).symm

def exteriorSpan : Submodule ℚ (ZagierSymbols.Ambient F) :=
  Submodule.span ℚ (Set.range fun b : ↥(exteriorBlochGroup F) =>
    (1:ℚ) ⊗ₜ[ℤ] (b.val : preBloch F))

theorem space_eq : ZagierSymbols.space F = exteriorSpan F := by
  apply le_antisymm
  · rw [ZagierSymbols.space,Submodule.span_le]
    rintro _ ⟨z,rfl⟩
    have hb := (class_mem z.val).mpr ((boundary_two _).mp z.property)
    exact Submodule.subset_span ⟨⟨_,hb⟩,rfl⟩
  · rw [exteriorSpan,Submodule.span_le]
    rintro _ ⟨b,rfl⟩
    obtain ⟨w,_,he⟩ := Signs.four_class F (η := 1) one_pos b.val
    have h : classOf F w ∈ exteriorBlochGroup F := by
      rw [he]
      exact (exteriorBlochGroup F).nsmul_mem b.property 4
    let z : Cycle F 0 := ⟨w,(boundary_two w).mpr ((class_mem w).mp h)⟩
    have hmem := (ZagierSymbols.generator F z).property
    change (1:ℚ) ⊗ₜ[ℤ] classOf F w ∈ ZagierSymbols.space F at hmem
    rw [he,TensorProduct.tmul_smul] at hmem
    have hs : (4:ℚ) • ((1:ℚ) ⊗ₜ[ℤ] b.val) ∈ ZagierSymbols.space F := by
      exact_mod_cast hmem
    exact (Submodule.smul_mem_iff (ZagierSymbols.space F) (by norm_num : (4:ℚ) ≠ 0)).mp hs

theorem cover_of_rank (hr : ZagierSymbols.RankBound F) : Nonempty (Cover F 0) :=
  ⟨ZagierSymbols.toCover F hr (regulator F) (compatible F)⟩

theorem below_one (h : ∀ (L : Type) [Field L] [NumberField L] [IsTotallyComplex L],
    ZagierSymbols.RankBound L) : Below 1 := by
  intro L _ _ _ j hj
  obtain rfl : j = 0 := by omega
  exact cover_of_rank L (h L)

end ZagierBridge.Bloch
#print axioms ZagierBridge.Bloch.compatible
#print axioms ZagierBridge.Bloch.space_eq
#print axioms ZagierBridge.Bloch.below_one
