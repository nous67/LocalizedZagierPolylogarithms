import MajorArc

/-!
# What remains in the equation count

The complex test may couple all free variables within a group. The
indicator below uses equality in the ring of integers. The unique
unestimated term of the finite Fourier decomposition is displayed as
an explicit integral over the complement of the small centers.
-/
noncomputable section
open NumberField Finset Real Filter MeasureTheory WeightFive.FourierCount
open scoped Classical
namespace EquationReduction
open MainData GlobalSieve ArcLaws CenterFamily TileScales ShiftedMain TorusSum
set_option maxHeartbeats 2400000
variable {F : Type} [Field F] [NumberField F] {C : Type*} [Fintype C]
  {P : Family (Axis F) C} {k l m : ℕ} {L X : ℝ} {d : Coeff F}
  {S : C → Finset (𝓞 F)}

section Count
variable (w : C → 𝓞 F → ℝ) (H : ℝ) (e : Choice d S X)
    (x : Test F P k (e.B ∪ e.D) L) (y : Test F P l (e.A ∪ e.D) L)
    (z : Test F P m (e.A ∪ e.B) L)

def solutions : ℂ :=
  let u := draw S H x
  let v := draw S H y
  let s := draw S H z
  ∑ i, ∑ j, ∑ h,
    if frequency u (freeze d.a e.A e.u) i + frequency v (freeze d.b e.B e.u) j +
       frequency s (freeze d.c e.D e.u) h = 0
    then coefficient u w i * coefficient v w j * coefficient s w h else 0

theorem integral_eq :
    (∫ θ, triple w H e x y z θ ∂prob (Axis F)) = solutions w H e x y z := by
  unfold triple polynomial solutions
  exact WeightFive.FourierCount.count (coords F) (coords_injective F) _ _ _ _ _ _

theorem subtract (U : Set (UnitAddTorus (Axis F))) (hU : MeasurableSet U) :
    solutions w H e x y z - (∫ θ in Uᶜ, triple w H e x y z θ ∂prob (Axis F)) =
      ∫ θ in U, triple w H e x y z θ ∂prob (Axis F) := by
  rw [← integral_eq, sub_eq_iff_eq_add]
  exact (integral_add_compl hU
    ((ShiftedMain.continuous w H e x y z).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))).symm

end Count
variable (F : Type) [Field F] [NumberField F] (P : Family (Axis F) C)
    {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}

def Uniform (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ) : Prop :=
  ∀ (d : Coeff F) (k l m : ℕ) (p b B : ℝ), 0 ≤ p → 0 ≤ b → b < B →
    2*(p+(Fintype.card (Axis F) : ℝ)*b+2) ≤ B →
    ∀ᶠ t : ℕ in atTop, ∀ (e : Choice d (S t) (exp (B*t)))
      (x : Test F P k (e.B ∪ e.D) (exp (B*t)))
      (y : Test F P l (e.A ∪ e.D) (exp (B*t)))
      (z : Test F P m (e.A ∪ e.B) (exp (B*t))) (r : ℕ),
      Balanced (k:=k) (l:=l) (m:=m) e r →
      ‖((height t ^ r) ^ Fintype.card (Axis F)) •
        (solutions (w t) (height t) e x y z - ∫ θ in (MajorArc.region F r B b t)ᶜ, triple (w t) (height t) e x y z θ ∂prob (Axis F)) -
        (∫ β in CenterIntegral.box (Axis F) b t, target (height t) e x y z β)‖ ≤ exp (-p*t)

theorem uniform (h : MajorArc.Uniform F P S w) : Uniform F P S w := by
  intro d k l m p b B hp hb hlt hB
  filter_upwards [h d k l m p b B hp hb hlt hB] with t ht e x y z r hr
  rw [subtract _ _ _ _ _ _ _ (MajorArc.measurable F r B b t)]
  exact ht e x y z r hr

theorem laws [Nonempty C]
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0) :
    ∃ (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ),
      System F P S w ∧ CenterMain.Uniform F P S w ∧ MajorArc.Uniform F P S w ∧
        Uniform F P S w := by
  obtain ⟨S,w,hg,hc,hm⟩ := MajorArc.laws F P h
  exact ⟨S,w,hg,hc,hm,uniform F P hm⟩

end EquationReduction
#print axioms EquationReduction.integral_eq
#print axioms EquationReduction.subtract
#print axioms EquationReduction.uniform
#print axioms EquationReduction.laws
