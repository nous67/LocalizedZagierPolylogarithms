import FiniteANOVASolution
import ContinuumSlices
import DirectKernel

/-!
# Continuous cylinder projection of the solution measure

A test depending on a specified union of coordinates pulls out of the
corresponding conditional density. The tower formula then identifies
both signed and unweighted projections.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount
open GlobalSieve MainData DirectLabels DirectLabels.Groups HeadGeometry JointPhysical
open scoped Classical Topology
namespace FiniteANOVA
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 320

variable {k m r : ℕ} {F : Type} [Field F] [NumberField F]
  (P : Family (Axis F) (Fin m)) (d : Coeff F) (G : Groups (Fin m) r)
  (e : Fin k ↪ Fin m) (h : (fixedSet e).card < r)
  (u : FreeBox P e → ∀ j, ↥(P.Z j))
  (hP : ∀ j, ∀ y ∈ P.Z j, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
  (hu : ∀ z i, u z (e i) = z i)
  (hf : ∀ j ∈ fixedSet e, ∀ z y, u z j = u y j)

def Tower : Prop :=
  ∀ (T : Finset (Fin m)) (ht : T.card < r) (g : (Fin m → Vec F) → ℝ),
    ContinuousOn g (Set.univ.pi P.Z) → ∀ (S : Finset (Fin m)) (hs : S ⊆ T),
    ∀ x ∈ Set.univ.pi P.Z, (∫ z, G.density T ht P d g z ∂frozenLaw S P x) =
      G.density S ((card_le_card hs).trans_lt ht) P d g x

theorem density_mul (T : Finset (Fin m)) (ht : T.card < r) (g ψ : (Fin m → Vec F) → ℝ)
    (hψ : ∀ z y, (∀ i ∈ T, z i = y i) → ψ z = ψ y) (x : Fin m → Vec F) :
    G.density T ht P d (fun z => g z * ψ z) x =
      G.density T ht P d g x * ψ x := by
  have he (p : G.Params T F) :
      G.densityAt T ht P d (fun z => g z * ψ z) x p =
        G.densityAt T ht P d g x p * (ψ x : ℂ) := by
    simp only [densityAt]
    rw [hψ _ x (fun i hi => G.paste_at T ht x _ (.inl ⟨i,hi⟩)), Complex.ofReal_mul]
    exact (mul_assoc _ _ _).symm
  simp only [density,he,integral_mul_const,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]

theorem extend_cylinder (x : FreeBox P e) (T : Finset (Fin m))
    (φ : FreeBox P e → ℝ) (hc : Continuous φ)
    (hs : ∀ i, e i ∉ T → ∀ z t, φ (Function.update z i t) = φ z) :
    ∃ ψ : (Fin m → Vec F) → ℝ, ContinuousOn ψ (Set.univ.pi P.Z) ∧
      (∀ z y, (∀ i ∈ T, z i = y i) → ψ z = ψ y) ∧
      ∀ z ∈ Set.univ.pi P.Z, ψ z = extendFree P e φ z := by
  let q : (Fin m → Vec F) → FreeBox P e := fun z i =>
    if h : z (e i) ∈ P.Z (e i) then ⟨z (e i),h⟩ else x i
  have he (z) (hz : z ∈ Set.univ.pi P.Z) : (φ ∘ q) z = extendFree P e φ z := by
    simp only [Function.comp_apply,extendFree,dif_pos (fun i => Set.mem_univ_pi.mp hz (e i))]
    apply congrArg φ
    funext i
    exact dif_pos (Set.mem_univ_pi.mp hz (e i))
  refine ⟨φ ∘ q,(extendFree_cont P e hc).congr he,?_,he⟩
  intro z y hy
  exact Continuum.Projection.determined (X:=fun i => ↥(P.Z (e i))) (fun i => e i ∈ T)
    hs (q z) (q y) (fun i hi => by simp only [q,hy _ hi])

include hu hf in
theorem Solution.project (tw : Tower P d G) (x : FreeBox P e)
    {ν : Measure (FreeBox P e)} (sol : Solution P d G e h u ν)
    (T : Finset (Fin m)) (ht : T.card < r) (hs : fixedSet e ⊆ T)
    (g : (Fin m → Vec F) → ℝ) (hg : ContinuousOn g (Set.univ.pi P.Z))
    (φ : FreeBox P e → ℝ) (hc : Continuous φ)
    (hp : ∀ i, e i ∉ T → ∀ z t, φ (Function.update z i t) = φ z) :
    (∫ z, g (fill P e u z) * φ z ∂ν) =
      ∫ z, G.density T ht P d g (fill P e u z) * φ z ∂FreeLaw P e := by
  obtain ⟨ψ,hψ,hdep,he⟩ := extend_cylinder P e x T φ hc hp
  have hψ' (z) : ψ (fill P e u z) = φ z :=
    (he _ (fill_mem P e u z)).trans (extendFree_fill P e u hu φ z)
  have hh := sol.evaluate _ (hg.mul hψ) x
  have hh' := tw T ht _ (hg.mul hψ) _ hs _ (fill_mem P e u x)
  rw [← fill_map P e u hu hf x,(fill_closed P e u hu hf x).measurableEmbedding.integral_map] at hh'
  simpa only [density_mul P d G T ht g ψ hdep,hψ'] using hh.trans hh'.symm

end FiniteANOVA
#print axioms FiniteANOVA.Solution.project
