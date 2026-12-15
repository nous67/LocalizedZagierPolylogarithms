import ShiftedMain
import CoeffBound
import TorusUnion

/-!
# Major arcs of a sum of three products

The region is independent of all prescribed values. The left hand
side uses ordinary Haar probability on the whole coordinate torus
restricted to a union of neighborhoods of all exact centers up to
the cutoff. The right hand side is an integral of a product of
continuous averages with the actual displacement phases.
-/
noncomputable section
open NumberField Finset Real Filter Module.Free MeasureTheory WeightFive.FourierCount
open scoped Classical
namespace MajorArc
open MainData GlobalSieve ArcLaws CenterFamily TileScales ShiftedMain CoeffBound
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
variable (F : Type) [Field F] [NumberField F] {C : Type*} [Fintype C]
  (P : Family (Axis F) C)
  {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}

def region (r : ℕ) (B b : ℝ) (t : ℕ) : Set (UnitAddTorus (Axis F)) :=
  TorusUnion.region (V := initial F (exp (B*t)))
    (fun q hq => ((mem_initial F _ q).mp hq).1) (height t ^ r) b t

theorem measurable (r : ℕ) (B b : ℝ) (t : ℕ) : MeasurableSet (region F r B b t) :=
  TorusUnion.measurable _ _ _ _

def Uniform (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ) : Prop :=
  ∀ (d : Coeff F) (k l m : ℕ) (p b B : ℝ), 0 ≤ p → 0 ≤ b → b < B →
    2*(p+(Fintype.card (Axis F) : ℝ)*b+2) ≤ B →
    ∀ᶠ t : ℕ in atTop, ∀ (e : Choice d (S t) (exp (B*t)))
      (x : Test F P k (e.B ∪ e.D) (exp (B*t)))
      (y : Test F P l (e.A ∪ e.D) (exp (B*t)))
      (z : Test F P m (e.A ∪ e.B) (exp (B*t))) (r : ℕ),
      Balanced (k:=k) (l:=l) (m:=m) e r →
      ‖((height t ^ r) ^ Fintype.card (Axis F)) •
        (∫ θ in region F r B b t, triple (w t) (height t) e x y z θ ∂prob (Axis F)) -
        (∫ β in CenterIntegral.box (Axis F) b t, target (height t) e x y z β)‖ ≤ exp (-p*t)

theorem uniform (hg : System F P S w) (hu : CenterMain.Uniform F P S w) :
    Uniform F P S w := by
  intro d k l m p b B hp hb hlt hB
  obtain ⟨R,hR⟩ := CoeffBound.eventual F P hg.sieve d
  filter_upwards [TorusUnion.eventual F (hb.trans hlt.le) b,hR,
    ShiftedMain.integrated F P hu d k l m R hp hb hlt hB]
    with t ht hc hi e x y z r hr
  have hH : 1 ≤ height t := one_le_exp_iff.mpr (by positivity)
  have hY : height t ≤ height t ^ r := by
    rw [← hr.1,pow_succ]
    exact le_mul_of_one_le_left (zero_le_one.trans hH) (one_le_pow₀ hH)
  let V := initial F (exp (B*t))
  have hV : ∀ q ∈ V, q ≠ ⊥ := fun q hq => ((mem_initial F _ q).mp hq).1
  have hN : ∀ q ∈ V, (Ideal.absNorm q : ℝ) ≤ exp (B*t) :=
    fun q hq => ((mem_initial F _ q).mp hq).2
  have h := ht _ hY V hV hN _ (ShiftedMain.continuous (w t) (height t) e x y z)
  obtain ⟨ha,hb',hc'⟩ := hc e
  unfold region
  rw [h]
  exact hi (truncate e) x y z r hr ha hb' hc'

theorem laws [Nonempty C]
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0) :
    ∃ (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ),
      System F P S w ∧ CenterMain.Uniform F P S w ∧ Uniform F P S w := by
  obtain ⟨S,w,hg,hu⟩ := CenterMain.laws F P h
  exact ⟨S,w,hg,hu,uniform F P hg hu⟩

end MajorArc
#print axioms MajorArc.measurable
#print axioms MajorArc.uniform
#print axioms MajorArc.laws
