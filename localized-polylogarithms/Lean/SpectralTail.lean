import MeanBounds
import TripleTail

/-!
# Removing the displacement cutoff with Lipschitz tests

One mean gives an inverse power of the frequency. The other two have
uniformly bounded square integrals. Thus no smoothness in high order
and no conjectural uniform decay input are needed.
-/
noncomputable section
open NumberField Finset Real Filter MeasureTheory WeightFive.FourierCount
open scoped Classical
namespace SpectralTail
open MainData GlobalSieve CenterFamily TileScales ShiftedMain
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 200000

variable (F : Type) [Field F] [NumberField F] {C : Type*} [Fintype C]
    (P : Family (Axis F) C)
    {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
    (hg : FrozenLaws.Good F P S w) (d : Coeff F)



theorem growth {A p b : ℝ} (hA : 0 ≤ A) (hp : 0 ≤ p) (hb : p+A < b)
    (K D M B E N : ℝ) (hD : 0 ≤ D) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hE : 0 ≤ E) (hN : 0 ≤ N) :
    ∀ᶠ t : ℕ in atTop, K ≤ exp (b*t) ∧ ∀ L : ℝ, L ≤ exp (A*t) →
      D * (M+B*L) / exp (b*t) * (E+E) * N ≤ exp (-p*t) := by
  have ht : Tendsto (fun t : ℕ => exp (b*t)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith : 0 < b))
  filter_upwards [ht.eventually (eventually_ge_atTop K),
    TargetIntegral.cost (K := D*(M+B)*(E+E)*N) (d:=0) (κ:=1) (A:=A) (p:=p) (b:=b)
      (by simpa using hb)] with t h₁ h₂
  refine ⟨h₁,fun L hL => ?_⟩
  have hm : M+B*L ≤ (M+B)*exp (A*t) := by
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right hM (one_le_exp (by positivity))) (by gcongr)
  refine le_trans ?_ h₂
  calc
    _ ≤ D * ((M+B)*exp (A*t)) / exp (b*t) * (E+E) * N := by gcongr
    _ = _ := by rw [zero_sub,mul_neg,mul_one,neg_mul,exp_neg]; ring

include h hg in
theorem uniform (k l m : ℕ) {A p b : ℝ} (hA : 0 ≤ A) (hp : 0 ≤ p) (hb : p+A < b) :
    ∀ᶠ t : ℕ in atTop, ∀ {X L : ℝ} (e : Choice d (S t) X)
      (x : Test F P k (e.B ∪ e.D) L)
      (y : Test F P l (e.A ∪ e.D) L)
      (z : Test F P m (e.A ∪ e.B) L), 0 ≤ L → L ≤ exp (A*t) →
      Integrable (target (height t) e x y z) ∧
        ‖(∫ β in CenterIntegral.box (Axis F) b t, target (height t) e x y z β) -
          ∫ β, target (height t) e x y z β‖ ≤ exp (-p*t) := by
  obtain ⟨hab,hc⟩ := mul_ne_zero_iff.mp d.ne
  obtain ⟨ha,hb'⟩ := mul_ne_zero_iff.mp hab
  obtain ⟨K,_,D,hK,_,hD,hu⟩ := MeanBounds.uniform F P h hg ha k
  obtain ⟨_,E₁,_,_,he₁,_,hv⟩ := MeanBounds.uniform F P h hg hb' l
  obtain ⟨_,E₂,_,_,_,_,hw⟩ := MeanBounds.uniform F P h hg hc m
  let E := max E₁ E₂
  have hcost := growth hA hp hb K D P.L P.B E ‖series d‖ hD (by positivity) P.hB
    (he₁.trans (le_max_left _ _)) (norm_nonneg _)
  filter_upwards [hu,hv,hw,hcost] with t h₁ h₂ h₃ h₄ X L e x y z hL hlt
  have u := h₁ e.A e.u (fun j hj => e.retained j (mem_union_left _ (mem_union_left _ hj))) x hL
  have v := h₂ e.B e.u (fun j hj => e.retained j (mem_union_left _ (mem_union_right _ hj))) y hL
  have w := h₃ e.D e.u (fun j hj => e.retained j (mem_union_right _ hj)) z hL
  have hB := P.hB
  have htail := TripleTail.functional_from
    (TargetIntegral.mean_cont _ _ _ x) (TargetIntegral.mean_cont _ _ _ y) (TargetIntegral.mean_cont _ _ _ z)
    (by positivity : 0 ≤ D*((P.L:ℝ)+P.B*L)) (zero_lt_one.trans_le hK) u.2.2.1 v.1 w.1
    (v.2.1.trans (le_max_left _ E₂)) (w.2.1.trans (le_max_right E₁ _))
    h₄.1 measurableSet_closedBall (Set.Subset.refl _)
  refine ⟨htail.1.mul_const (series d),?_⟩
  unfold target
  rw [TargetIntegral.box_eq,integral_mul_const,integral_mul_const,← sub_mul,norm_mul]
  exact (mul_le_mul_of_nonneg_right htail.2 (norm_nonneg _)).trans (h₄.2 L hlt)

end SpectralTail
#print axioms SpectralTail.growth
#print axioms SpectralTail.uniform
