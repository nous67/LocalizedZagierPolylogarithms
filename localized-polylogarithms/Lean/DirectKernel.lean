import DirectTransfer
import DirectDensityContinuous
import FiniteANOVADirect
import PairWeakCompact
import ContinuumPositive

/-!
# The continuous condition for a direct restriction estimate

All entries are the explicit solved-head integrals at the union of
two supports. Their symmetry, continuity and equality with the sampled
arithmetic main terms are deductions.
-/
noncomputable section
open Finset NumberField WeightFive.FourierCount MeasureTheory Filter
open GlobalSieve MainData TileScales FiniteANOVA PairWeak
open scoped Classical
namespace DirectLabels.Groups
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 300000

variable {m N : ℕ} {J : Type} [Fintype J]
   {F : Type} [Field F] [NumberField F] (P : Family (Axis F) (Fin m))
   (S : Fin m → Finset (𝓞 F)) (d : Coeff F)
   (G : Groups (Fin m) (4*N+2)) (t : ℕ)
   (φ : (Fin m → Axis F → ℝ) → J → ℝ)

abbrev Box := ∀ i, ↥(P.Z i)

def kernel (x : Box P) (i j : FiniteANOVA.Index J m N) :=
  G.density (i.2.val ∪ j.2.val) (by have := budget i j; omega)
    P d (pairTest φ i.1 j.1) (fun k => (x k).val)

omit [Fintype J] in
theorem reference_target (i j : FiniteANOVA.Index J m N) (y : Row S) :
    reference P S d G t φ i j (mask S i j y) = target P S d G t φ i j y := by
  unfold reference Function.extend
  split
  · next h =>
    have he := (freezes S i j _ y).mp (Classical.choose_spec h)
    unfold target
    rw [main_eq_density, main_eq_density]
    apply density_congr
    intro k hk
    simp only [scaled,he k hk]
  · next h => exact (h ⟨y,rfl⟩).elim

omit [Fintype J] in
theorem target_kernel (emb : ∀ i, ↥(S i) → ↥(P.Z i))
    (he : ∀ i a, (emb i a).val = AmbientTile.scaled (RingOfIntegers.basis F) (height t) a.val)
    (i j : FiniteANOVA.Index J m N) (y : Row S) :
    target P S d G t φ i j y = kernel P d G φ (fun k => emb k (y k)) i j := by
  simp only [target,main_eq_density,kernel,he]
  rfl

omit [Fintype J] in
theorem kernel_swap (x : Box P) (i j : FiniteANOVA.Index J m N) :
    kernel P d G φ x j i = kernel P d G φ x i j := by
  have h : pairTest φ j.1 i.1 = pairTest φ i.1 j.1 := funext fun z => mul_comm _ _
  unfold kernel
  simp only [h,union_comm j.2.val i.2.val]

omit [Fintype J] in
theorem kernel_continuous
    (hP : ∀ i, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
    (hf : ∀ i j, ContinuousOn (pairTest φ i j) (Set.univ.pi P.Z))
    (i j : FiniteANOVA.Index J m N) : Continuous (fun z => kernel P d G φ z i j) := by
  have he : Continuous (fun x : Box P => fun k => (x k).val) :=
    continuous_pi fun k => continuous_subtype_val.comp (continuous_apply k)
  exact (G.density_continuous _ (by have := budget i j; exact
    (show (i.2.val ∪ j.2.val).card < 4*N+2 by omega)) P d _ hP (hf i.1 j.1)).comp_continuous
      he (fun z => Set.mem_univ_pi.mpr fun k => (z k).property)

/-- A qualitative condition on the explicit kernel, for the root and
the residual centered spaces after fixing successive coordinates. -/
def Positive : Prop :=
  Continuum.Frozen (source P) (fun _ => True)
    (fun i (b : FiniteANOVA.Index J m N) => i ∈ b.2.val)
    (fun _ : Unit => kernel P d G φ)

theorem positive_lower
    (hc : ∀ i j, Continuous (fun z => kernel P d G φ z i j))
    (hp : Positive P d G φ) :
    ∃ c : ℝ, 0 < c ∧ Lower (source P) (kernel P d G φ) c := by
  letI : ∀ i, CompactSpace ↥(P.Z i) := fun i => isCompact_iff_compactSpace.mp (P.compact i)
  have tree := Continuum.Frozen.tree
    (fun i j => (hc i j).comp (continuous_snd (X := Unit))) (fun _ => kernel_swap P d G φ) hp
  obtain ⟨c,hc',hl⟩ := FiniteANOVA.lower _ tree.descends tree.full
  exact ⟨c,hc',hl ()⟩

end DirectLabels.Groups
#print axioms DirectLabels.Groups.reference_target
#print axioms DirectLabels.Groups.target_kernel
#print axioms DirectLabels.Groups.kernel_swap
#print axioms DirectLabels.Groups.kernel_continuous
#print axioms DirectLabels.Groups.positive_lower
