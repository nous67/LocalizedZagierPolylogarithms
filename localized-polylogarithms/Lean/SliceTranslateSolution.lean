import SliceTranslate
import SliceTranslateLinear

/-!
# Quasi-invariance under shifts of zero logarithmic totals

The shift fixes the prescribed labels. The new point only needs to be
interior in the surviving labels. Both the initial point and the shifted
one are interpreted in the same frozen slice.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount
open GlobalSieve MainData DirectLabels DirectLabels.Groups DirectBox SliceTranslate
open scoped Classical Topology ENNReal
namespace FiniteANOVA
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 320

variable {F : Type} [Field F] [NumberField F] {k m N : ℕ}
    {P : Family (Axis F) (Fin m)} {G : Groups (Fin m) (4*N+2)} {d : Coeff F}
    {e : Fin k ↪ Fin m} {h : (fixedSet e).card < 4*N+2}
    {u : FreeBox P e → ∀ i, ↥(P.Z i)} {ν : Measure (FreeBox P e)}
    (sol : Solution P d G e h u ν)
    (hu : ∀ z i, u z (e i) = z i) (hf : ∀ j ∈ fixedSet e, ∀ z y, u z j = u y j)
    (hP : ∀ j, ∀ y ∈ P.Z j, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
    (hZ : P.Z = fun _ => box F) (hp : ∀ i, ∀ x ∈ interior (P.Z i), 0 < P.ρ i x)

def freeVal (z : FreeBox P e) (i : Fin k) := (z i).val
def freeLog (z : FreeBox P e) := logAll F (freeVal z)
def freeDensity (P : Family (Axis F) (Fin m)) (e : Fin k ↪ Fin m) (x : Fin k → Vec F) :=
  ∏ i, P.ρ (e i) (x i)

theorem free_density : (FreeLaw P e).map freeVal =
    volume.withDensity (fun x => ENNReal.ofReal (freeDensity P e x)) :=
  (PairWeak.source_pi (DirectBox.select F P e)).trans
    (PairWeak.product_density (DirectBox.select F P e))

include hu hf in
theorem inject_fill (x z : FreeBox P e) :
    inject e (fill P e u x) (freeVal z) = fill P e u z := by
  funext j
  rcases split_index e j with hj | ⟨i,rfl⟩
  · rw [inject_fixed _ _ _ _ hj,fill,fill,hf j hj x z]
  · rw [inject_at,fill,hu]; rfl

include sol hu hf hP in
theorem Solution.thin_limit (x : FreeBox P e) (g : FreeBox P e → ℝ) (hg : Continuous g) :
    Tendsto (thin (FreeLaw P e) (distance e (fill P e u x) G d ∘ freeVal)
      (ballFactor d) g) (𝓝[>] 0) (𝓝 (∫ z, g z ∂ν)) := by
  have h₁ := free_limit P d G e h u hP hu hf _ (extendFree_cont P e hg) x
  have h₂ := sol.evaluate _ (extendFree_cont P e hg) x
  have he : extendFree P e g ∘ fill P e u = g := funext (extendFree_fill P e u hu g)
  have he' : distance e (fill P e u x) G d ∘ freeVal = residual P d G e u := by
    funext z
    rw [Function.comp_apply,distance,inject_fill hu hf]
    rfl
  rw [he] at h₁
  simp only [extendFree_fill P e u hu] at h₂
  rwa [he',h₂]

include sol hu hf hP in
theorem Solution.shift_ambient (t : SliceShift.shifts G (fixedSet e) (Coord F))
    {q : (Fin k → Vec F) → Prop} (hq : ∀ᵐ z ∂ν, q (freeVal z)) :
    ∀ᵐ z ∂ν, 0 < freeDensity P e (linear e t.val (freeVal z)) →
      q (linear e t.val (freeVal z)) := by
  letI : ∀ j, CompactSpace ↥(P.Z j) := fun j => isCompact_iff_compactSpace.mp (P.compact j)
  letI := sol.finite
  letI := haar_vec F (C:=Fin k)
  have hi : Continuous (freeVal (P:=P) (e:=e)) :=
    continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  have he : MeasurableEmbedding (freeVal (P:=P) (e:=e)) :=
    PairWeak.measurable_embed (DirectBox.select F P e)
  have hc : Continuous (freeDensity P e) := continuous_finset_prod _ fun i _ =>
    (P.lip (e i)).continuous.comp (continuous_apply i)
  have hn : ∀ x, 0 ≤ freeDensity P e x := fun _ =>
    prod_nonneg (fun i _ => WeightedDensity.nonneg P (e i) _)
  obtain ⟨x,_⟩ := (show ∀ᵐ _ ∂FreeLaw P e, True from Eventually.of_forall (fun _ => trivial)).exists
  exact transfer (FreeLaw P e) ν volume freeVal (freeDensity P e)
    (distance e (fill P e u x) G d) (ballFactor d) (linear e t.val) hi he hc hn
    (free_density (P:=P) (e:=e)) (distance_cont _ _ _ _) (distance_shift _ _ G d t)
    (sol.thin_limit hu hf hP x) hq

include hZ in
theorem freeVal_shift (b : Fin m → Coord F) (z : FreeBox P e) :
    linear e b (freeVal z) = expAll F (freeLog z - b ∘ e) := by
  funext i
  exact subtract_log _ _ (show (z i).val ∈ box F from (congrFun hZ (e i)) ▸ (z i).property)

include sol hu hf hZ hp in
theorem Solution.shift_log (t : SliceShift.shifts G (fixedSet e) (Coord F))
    {q : (Fin k → Coord F) → Prop} (hq : ∀ᵐ z ∂ν, q (freeLog z)) :
    ∀ᵐ z ∂ν, freeLog z - t.val ∘ e ∈ coordOpen F (Fin k) → q (freeLog z - t.val ∘ e) := by
  have hP' : ∀ j, ∀ y ∈ P.Z j, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0 := by
    rw [hZ]
    exact fun _ => DirectBox.unit F
  have hq' := sol.shift_ambient hu hf hP' t (q:=q ∘ logAll F) hq
  filter_upwards [hq'] with z hz
  intro hmem
  rw [freeVal_shift hZ] at hz
  have hm := expAll_mem F hmem
  have hn : 0 < freeDensity P e (expAll F (freeLog z - t.val ∘ e)) := by
    apply prod_pos
    intro i _
    apply hp
    rw [hZ]
    exact Set.mem_univ_pi.mp hm i
  simpa only [Function.comp_apply,log_expAll F hmem] using hz hn

end FiniteANOVA
#print axioms FiniteANOVA.Solution.thin_limit
#print axioms FiniteANOVA.Solution.shift_ambient
#print axioms FiniteANOVA.Solution.shift_log
