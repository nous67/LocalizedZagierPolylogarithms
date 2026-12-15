import GlobalSieve
import TileApprox
import GeneratorBound

/-!
# Uniform bounds over all scaled supports

If the compact sets of a finite family avoid the vanishing locus at
each infinite place, the same multiplicative constants work at all
embeddings, all labels and every positive scale.
-/
noncomputable section
open NumberField Module.Free
namespace SupportWindow

theorem bounds (F : Type) [Field F] [NumberField F] {C : Type*} [Fintype C]
    (P : GlobalSieve.Family (ChooseBasisIndex ℤ (𝓞 F)) C)
    (h : ∀ i, ∀ y ∈ P.Z i, ∀ w, mixedEmbedding.normAtPlace w (TileApprox.chart F y) ≠ 0) :
    ∃ l A : ℝ, 0 < l ∧ 0 ≤ A ∧ ∀ H : ℝ, 0 < H → ∀ i, ∀ x : 𝓞 F,
      AmbientTile.scaled (RingOfIntegers.basis F) H x ∈ P.Z i →
      ∀ σ : F →+* ℂ, l*H ≤ ‖σ (algebraMap (𝓞 F) F x)‖ ∧
        ‖σ (algebraMap (𝓞 F) F x)‖ ≤ A*H := by
  let Z := ⋃ i : C, TileApprox.chart F '' P.Z i
  have hk : IsCompact Z :=
    isCompact_iUnion fun i => (P.compact i).image (TileApprox.chart F).continuous
  have hz : ∀ y ∈ Z, ∀ w, mixedEmbedding.normAtPlace w y ≠ 0 := by
    intro y hy
    obtain ⟨i,x,hx,rfl⟩ := Set.mem_iUnion.mp hy
    exact h i x hx
  obtain ⟨l,A,hl,hA,hs⟩ := GeneratorBound.scaled_bounds hk hz
  refine ⟨l,A,hl,zero_le_one.trans hA,?_⟩
  intro H hH i x hx
  exact hs H hH x (Set.mem_iUnion.mpr ⟨i,_,hx,TileApprox.chart_scaled F H x⟩)

end SupportWindow
#print axioms SupportWindow.bounds
