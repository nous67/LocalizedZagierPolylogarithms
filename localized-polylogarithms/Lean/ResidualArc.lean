import ExceptionalArc
import BelowMajor
import SmallDivisor
import EquationReduction

/-!
# High values beyond the permitted centers

The same laws and the same polynomial occur in every piece. The only
residual set consists of points above the first threshold outside both
the major arcs and all chosen large-prime arcs. No disjointness of
large-prime arcs and no prior localization hypothesis are needed.
-/
noncomputable section
open NumberField Finset Real Filter MeasureTheory WeightFive.FourierCount
open scoped Classical
namespace ResidualArc
open MainData GlobalSieve CenterFamily TileScales ShiftedMain ArcLaws EquationReduction
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000

theorem cut {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℂ}
    (hf : Integrable f μ) {U V : Set Ω} (hV : MeasurableSet V) :
    (∫ θ in U, f θ ∂μ) = (∫ θ in U \ V, f θ ∂μ) + ∫ θ in U ∩ V, f θ ∂μ := by
  have hv := integral_add_compl (μ := μ.restrict U) (f := f) hV hf.integrableOn
  rw [Measure.restrict_restrict hV,Measure.restrict_restrict hV.compl,Set.inter_comm V,
    Set.inter_comm Vᶜ,add_comm] at hv
  exact hv.symm

theorem remove {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℂ}
    (hf : Integrable f μ) {U V : Set Ω} (hV : MeasurableSet V)
    {a ε δ : ℝ} {c z : ℂ}
    (h₁ : ‖a • (c - ∫ θ in U, f θ ∂μ) - z‖ ≤ ε)
    (h₂ : ‖a • (∫ θ in U ∩ V, f θ ∂μ)‖ ≤ δ) :
    ‖a • (c - ∫ θ in U \ V, f θ ∂μ) - z‖ ≤ ε + δ := by
  rw [cut hf (U:=U) hV] at h₁
  refine le_trans (le_of_eq ?_) ((norm_add_le _ _).trans (add_le_add h₁ h₂))
  congr 1
  simp only [smul_sub, smul_add]
  abel

variable {F : Type} [Field F] [NumberField F] {C : Type*} [Fintype C]
  {S : C → Finset (𝓞 F)} {d : Coeff F} {X L : ℝ} {P : Family (Axis F) C}
  {k : ℕ}
def low (w : C → 𝓞 F → ℝ) (e : Choice d S X) (x : Test F P k (e.B ∪ e.D) L) (t : ℕ) :=
  {θ | ‖TorusSum.polynomial (draw S (height t) x) w (freeze d.a e.A e.u) θ‖ ≤
    BelowThreshold.threshold (Fintype.card (Axis F)) e.B.card e.D.card t}

theorem low_measurable (w : C → 𝓞 F → ℝ) (e : Choice d S X)
    (x : Test F P k (e.B ∪ e.D) L) (t : ℕ) : MeasurableSet (low w e x t) :=
  measurableSet_le (continuous_poly _ _ _).norm.measurable measurable_const

def remainder (w : C → 𝓞 F → ℝ) (e : Choice d S X) (x : Test F P k (e.B ∪ e.D) L)
    (r : ℕ) (B b : ℝ) (t : ℕ) :=
  ((MajorArc.region F r B b t)ᶜ \ ExceptionalArc.region e r b t) \ low w e x t

theorem measurable (w : C → 𝓞 F → ℝ) (e : Choice d S X) (x : Test F P k (e.B ∪ e.D) L)
    (r : ℕ) (B b : ℝ) (t : ℕ) : MeasurableSet (remainder w e x r B b t) :=
  ((MajorArc.measurable F r B b t).compl.diff
    (ExceptionalArc.measurable e r b t)).diff (low_measurable w e x t)

variable (F : Type) [Field F] [NumberField F] (P : Family (Axis F) C)
    {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}

def Uniform (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ) : Prop :=
  ∀ (d : Coeff F) (k l m r : ℕ) (p b B : ℝ), 0 ≤ p → 0 ≤ b → b < B →
    2*(p+(Fintype.card (Axis F) : ℝ)*b+2) ≤ B →
    ∀ᶠ t : ℕ in atTop, ∀ (e : Choice d (S t) (exp (B*t)))
      (x : Test F P k (e.B ∪ e.D) (exp (B*t)))
      (y : Test F P l (e.A ∪ e.D) (exp (B*t)))
      (z : Test F P m (e.A ∪ e.B) (exp (B*t))),
      Balanced (k:=k) (l:=l) (m:=m) e r →
      ‖((height t ^ r) ^ Fintype.card (Axis F)) •
        (solutions (w t) (height t) e x y z -
          ∫ θ in remainder (w t) e x r B b t, triple (w t) (height t) e x y z θ ∂prob (Axis F)) -
        (∫ β in CenterIntegral.box (Axis F) b t, target (height t) e x y z β)‖ ≤ 3*exp (-p*t)

theorem uniform
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
    (hg : System F P S w) (he : EquationReduction.Uniform F P S w) :
    Uniform F P S w := by
  intro d k l m r p b B hp hb hlt hB
  filter_upwards [he d k l m p b B hp hb hlt hB,
    BelowMajor.uniform F P h hg.sieve d k l m r p B,
    ExceptionalArc.uniform F P h hg d k l m hp hb hlt] with t ht hl ha e x y z hr
  have hf := (ShiftedMain.continuous (w t) (height t) e x y z).integrable_of_hasCompactSupport
    (μ := prob (Axis F)) (HasCompactSupport.of_compactSpace _)
  have hm := (MajorArc.measurable F r B b t).compl
  have hv := ExceptionalArc.measurable e r b t
  have hj := ha e x y z r hr _ (hm.inter hv) Set.inter_subset_right
  have hs : 0 ≤ (height t ^ r)^Fintype.card (Axis F) := by unfold height; positivity
  have hd := remove hf hv (ht e x y z r hr) (δ := exp (-p*t)) (by
    rw [norm_smul, Real.norm_of_nonneg hs]
    exact (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hs).trans hj)
  have hcut := hl e x y z hr _ ((hm.diff hv).inter (low_measurable (w t) e x t)) (by
    intro θ hθ
    rw [show r-(l+1) = e.B.card by have := hr.2.1; omega,
        show r-(m+1) = e.D.card by have := hr.2.2; omega]
    exact hθ.2)
  exact (remove hf (low_measurable (w t) e x t) hd hcut.2).trans_eq (by ring)

theorem outside (hg : FrozenLaws.Good F P S w) (d : Coeff F) (B : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ {X L : ℝ} {k : ℕ} (e : Choice d (S t) X)
      (x : Test F P k (e.B ∪ e.D) L) (V : Finset (Ideal (𝓞 F))) (_ : V ⊆ e.V)
      (hc : Candidates (exp ((B-1)*t)) V (freeze d.a e.A e.u) (freeze d.b e.B e.u)
        (freeze d.c e.D e.u)) (r : ℕ) (b : ℝ),
      Disjoint (remainder (w t) e x r B b t)
        (TorusUnion.region (V:=V) (fun q hq => (hc q hq).1) (height t ^ r) b t) := by
  filter_upwards [SmallDivisor.large_of_outside hg d B] with t ht X L k e x V hs hc r b
  refine Set.disjoint_left.mpr ?_
  intro θ hθ hθ'
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hθ'
  have hl := ht e V hc r b i θ hi hθ.1.1
  have hh : i.1.val ∈ ExceptionalArc.levels e t := mem_filter.mpr ⟨hs i.1.property,hl⟩
  let j : TorusUnion.Index (ExceptionalArc.nonzero e t) := ⟨⟨i.1.val,hh⟩,i.2⟩
  exact hθ.1.2 (Set.mem_iUnion.mpr ⟨j,hi⟩)

theorem laws [Nonempty C]
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0) :
    ∃ (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ),
      System F P S w ∧ MajorArc.Uniform F P S w ∧ Uniform F P S w := by
  obtain ⟨S,w,hg,_,hm,he⟩ := EquationReduction.laws F P h
  exact ⟨S,w,hg,hm,uniform F P h hg he⟩

end ResidualArc
#print axioms ResidualArc.cut
#print axioms ResidualArc.remove
#print axioms ResidualArc.low_measurable
#print axioms ResidualArc.measurable
#print axioms ResidualArc.uniform
#print axioms ResidualArc.outside
#print axioms ResidualArc.laws
