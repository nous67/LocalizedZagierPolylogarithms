import TorusSum
import ContinuousCenter

/-!
# The main term as a sum of Fourier polynomials on the coordinate torus

The finite sum is over the supplied conductor set and the actual torus
points of each exact conductor. Each point is counted once. Both the
pointwise estimate and the integrated estimate use the same laws.
-/

noncomputable section
open NumberField Finset Filter Real Module.Free MeasureTheory
open scoped Classical
namespace TorusMain
open MainData GlobalSieve ArcLaws CenterFamily TileScales TorusSum ContinuousCenter

section Finite
variable {F : Type} [Field F] [NumberField F] {C : Type*} [Fintype C]
  {P : Family (ChooseBasisIndex ℤ (𝓞 F)) C}
  {S : C → Finset (𝓞 F)} {k l m : ℕ} {X L : ℝ} {d : Coeff F}

/-- Unshifted torus evaluations at the exact centers of each level. -/
def centerSum (w : C → 𝓞 F → ℝ) (H : ℝ) (e : Choice d S X)
    (x : Test F P k (e.B ∪ e.D) L) (y : Test F P l (e.A ∪ e.D) L)
    (z : Test F P m (e.A ∪ e.B) L) : ℂ :=
  ∑ q : ↥(e.V), ∑ θ ∈ finiteCenters (e.allowed q.val q.property).1,
    polynomial (draw S H x) w (freeze d.a e.A e.u) θ *
    polynomial (draw S H y) w (freeze d.b e.B e.u) θ *
    polynomial (draw S H z) w (freeze d.c e.D e.u) θ

theorem centerSum_eq (w : C → 𝓞 F → ℝ) (H : ℝ) (e : Choice d S X)
    (x : Test F P k (e.B ∪ e.D) L) (y : Test F P l (e.A ∪ e.D) L)
    (z : Test F P m (e.A ∪ e.B) L) :
    centerSum w H e x y z = MainData.sumAt w H e x y z := by
  rw [MainData.sumAt, sum_subtype e.V (fun _ => Iff.rfl), centerSum]
  exact sum_congr rfl fun q _ =>
    (TorusSum.block_eq w _ _ _ (e.allowed q.val q.property).1 _ _ _).symm

end Finite

variable (F : Type) [Field F] [NumberField F] {C : Type*} [Fintype C]
  (P : Family (ChooseBasisIndex ℤ (𝓞 F)) C)
  {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}

def Uniform (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ) : Prop :=
  ∀ (d : Coeff F) (k l m : ℕ) (p b : ℝ), 0 ≤ p → 2*(p+1) ≤ b →
  ∀ᶠ t : ℕ in atTop, ∀ (e : Choice d (S t) (exp (b*t)))
    (x : Test F P k (e.B ∪ e.D) (exp ((b+1)*t)))
    (y : Test F P l (e.A ∪ e.D) (exp ((b+1)*t)))
    (z : Test F P m (e.A ∪ e.B) (exp ((b+1)*t))),
    ‖centerSum (w t) (height t) e x y z - average x * average y * average z * series d‖
      ≤ exp (-p*t)

theorem uniform_iff : Uniform F P S w ↔ CenterMain.Uniform F P S w := by
  simp only [Uniform,CenterMain.Uniform,centerSum_eq]

theorem uniform
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
    (hg : System F P S w) : Uniform F P S w :=
  (uniform_iff F P).mpr (CenterMain.uniform F P h hg)

theorem laws [Nonempty C]
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0) :
    ∃ (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ),
      System F P S w ∧ Uniform F P S w := by
  obtain ⟨S,w,hg,hu⟩ := CenterMain.laws F P h
  exact ⟨S,w,hg,(uniform_iff F P).mpr hu⟩

/-- Continuous dependence in the displacement variable supplies the
integrability needed to integrate the torus center estimate. -/
theorem integrated (h : Uniform F P S w) (J : Type*) [Fintype J]
    (d : Coeff F) (k l m : ℕ) {p b B : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hB : 2*(p+(Fintype.card J : ℝ)*b+2) ≤ B) :
    ∀ᶠ t : ℕ in atTop, ∀ (e : Choice d (S t) (exp (B*t)))
      (x : Curve F P J k (e.B ∪ e.D) (exp ((B+1)*t)))
      (y : Curve F P J l (e.A ∪ e.D) (exp ((B+1)*t)))
      (z : Curve F P J m (e.A ∪ e.B) (exp ((B+1)*t))),
      let f := fun β => centerSum (w t) (height t) e (x.test β) (y.test β) (z.test β)
      let g := fun β => average (x.test β) * average (y.test β) * average (z.test β) * series d
      let U := CenterIntegral.box J b t
      (∫ β in U, ‖f β - g β‖) ≤ exp (-p*t) ∧
        ‖(∫ β in U, f β) - (∫ β in U, g β)‖ ≤ exp (-p*t) := by
  simpa only [centerSum_eq] using
    ContinuousCenter.integrated F P ((uniform_iff F P).mp h) J d k l m hp hb hB

end TorusMain
#print axioms TorusMain.centerSum_eq
#print axioms TorusMain.uniform_iff
#print axioms TorusMain.uniform
#print axioms TorusMain.laws
#print axioms TorusMain.integrated
