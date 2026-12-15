import BelowThreshold
import ShiftedMain
import AllCandidates

/-!
# The small-value estimate on the same polynomial as the major arcs

The head sample is extended by zero to the common support. Reindexing
by a tuple of length k+1 then identifies each original torus polynomial
with the polynomial used by the global mean-square estimate.
-/
noncomputable section
open NumberField Finset Real Filter Module.Free MeasureTheory WeightFive.FourierCount
open scoped Classical
namespace BelowMajor
open MainData GlobalSieve CenterFamily TileScales ShiftedMain
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

variable {F : Type} [Field F] [NumberField F] {C : Type*} [Fintype C]

section Reindex
open GluingScreen
variable {S : C → Finset (𝓞 F)} {k : ℕ} (v : ArcTest.Block S k)

def labels : Fin (k+1) → C := Fin.cons v.i v.j

def mask (p : Fin (k+1) → ↥(sites S)) :=
  if h : (p 0).val ∈ S v.i then v.Z (⟨(p 0).val,h⟩, Fin.tail p) else 0

omit [NumberField F] in
theorem mask_bound (hv : ∀ t, ‖v.Z t‖ ≤ 1) (p : Fin (k+1) → ↥(sites S)) :
    ‖mask v p‖ ≤ 1 := by
  unfold mask
  split
  · exact hv _
  · simp

private def embed (p : ↥(S v.i) × (Fin k → ↥(sites S))) : Fin (k+1) → ↥(sites S) :=
  Fin.cons ⟨p.1.val,mem_biUnion.mpr ⟨v.i,mem_univ _,p.1.property⟩⟩ p.2

omit [NumberField F] in
private theorem inj : Function.Injective (embed v) := by
  intro p q he
  obtain ⟨h₁,h₂⟩ := Fin.cons_inj.mp he
  exact Prod.ext (Subtype.ext (congrArg (fun x : ↥(sites S) => x.val) h₁)) h₂

theorem reindex (w : C → 𝓞 F → ℝ) (a : 𝓞 F) :
    TorusSum.polynomial v w a =
      BelowThreshold.polynomial S w (labels v) a (mask v) := by
  funext θ
  unfold TorusSum.polynomial BelowThreshold.polynomial poly
  refine Fintype.sum_of_injective (embed v) (inj v) _ _ ?_ ?_
  · intro p hp
    have h : (p 0).val ∉ S v.i := by
      intro hm
      apply hp
      refine ⟨(⟨_,hm⟩, Fin.tail p), ?_⟩
      have he : (⟨(p 0).val,mem_biUnion.mpr ⟨v.i,mem_univ _,hm⟩⟩ : ↥(sites S)) = p 0 :=
        Subtype.ext rfl
      simp only [embed, he, Fin.cons_self_tail]
    simp only [mask,dif_neg h,mul_zero,zero_mul]
  · intro p
    simp only [TorusSum.coefficient, TorusSum.frequency, Fin.prod_univ_succ, labels,
      embed, mask, Fin.cons_zero, Fin.cons_succ, Fin.tail_cons, dif_pos p.1.property,
      Complex.ofReal_mul, GluingScreen.extend, if_pos p.1.property]

theorem represent (w : C → 𝓞 F → ℝ) (a : 𝓞 F) {n : ℕ} (hn : n = k+1)
    (hv : ∀ t, ‖v.Z t‖ ≤ 1) :
    ∃ (i : Fin n → C) (x : (Fin n → ↥(sites S)) → ℂ),
      (∀ t, ‖x t‖ ≤ 1) ∧ TorusSum.polynomial v w a = BelowThreshold.polynomial S w i a x := by
  subst n
  exact ⟨labels v,mask v,mask_bound v hv,reindex v w a⟩

end Reindex

variable (F) (P : Family (Axis F) C)
    {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}

/-- Sublevel control for exactly the integrand used on the major arcs.
The set E may depend on the full tuple of prescribed elements and tests. -/
theorem uniform
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
    (hg : FrozenLaws.Good F P S w) (d : Coeff F) (k l m r : ℕ) (p B : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ (e : Choice d (S t) (exp (B*t)))
      (x : Test F P k (e.B ∪ e.D) (exp (B*t)))
      (y : Test F P l (e.A ∪ e.D) (exp (B*t)))
      (z : Test F P m (e.A ∪ e.B) (exp (B*t))),
      Balanced (k:=k) (l:=l) (m:=m) e r →
      ∀ E : Set (UnitAddTorus (Axis F)), MeasurableSet E →
      (∀ θ ∈ E, ‖TorusSum.polynomial (draw (S t) (height t) x) (w t) (freeze d.a e.A e.u) θ‖ ≤
         BelowThreshold.threshold (Fintype.card (Axis F)) (r-(l+1)) (r-(m+1)) t) →
      (height t ^ r)^Fintype.card (Axis F) *
        (∫ θ in E, ‖triple (w t) (height t) e x y z θ‖ ∂prob (Axis F)) ≤ exp (-p*t) ∧
      ‖((height t ^ r)^Fintype.card (Axis F)) •
        (∫ θ in E, triple (w t) (height t) e x y z θ ∂prob (Axis F))‖ ≤ exp (-p*t) := by
  filter_upwards [BelowThreshold.uniform F P h hg r (r-(k+1)) (r-(l+1)) (r-(m+1))
    (Nat.sub_le _ _) (Nat.sub_le _ _) p, hg 0 0 le_rfl le_rfl]
    with t ht G e x y z hr E hE hcut
  have hcard : Fintype.card (Axis F) = Module.finrank ℚ F := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank]
  obtain ⟨_,hb,hc⟩ := AllCandidates.frozen_ne d
    (fun j u hu => (G.1.valid j u hu).1) e.retained
  obtain ⟨hk,hl,hm⟩ := hr
  have hu : 0 ≤ exp (B*t) := (exp_pos _).le
  obtain ⟨i,u,_,hx⟩ := represent (draw (S t) (height t) x) (w t) (freeze d.a e.A e.u)
    (n := r-(r-(k+1))) (by omega) (usable G.1 x hu).1.2.2.2.1
  obtain ⟨j,v,hv,hy⟩ := represent (draw (S t) (height t) y) (w t) (freeze d.b e.B e.u)
    (n := r-(r-(l+1))) (by omega) (usable G.1 y hu).1.2.2.2.1
  obtain ⟨o,s,hs,hz⟩ := represent (draw (S t) (height t) z) (w t) (freeze d.c e.D e.u)
    (n := r-(r-(m+1))) (by omega) (usable G.1 z hu).1.2.2.2.1
  rw [hcard,hx] at hcut
  have hscale : 0 ≤ (height t ^ r)^Module.finrank ℚ F := by unfold height; positivity
  rw [hcard,norm_smul,Real.norm_of_nonneg hscale]
  unfold triple
  simp only [hx,hy,hz]
  exact ht i j o _ _ _ hb hc u v s hv hs E hE hcut

end BelowMajor
#print axioms BelowMajor.reindex
#print axioms BelowMajor.represent
#print axioms BelowMajor.uniform
