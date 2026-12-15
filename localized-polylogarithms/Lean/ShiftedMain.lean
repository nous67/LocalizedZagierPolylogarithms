import RealShift
import TorusBox

/-!
# The integrated comparison with actual displacement β / H^r
-/
noncomputable section
open NumberField Finset Real Filter Module.Free MeasureTheory WeightFive.FourierCount
open scoped Classical
namespace ShiftedMain
open MainData GlobalSieve ArcLaws CenterFamily TileScales ContinuousCenter RealShift CenterIntegral
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] {C : Type*} [Fintype C]
  {P : Family (Axis F) C} {k l m : ℕ} {L X : ℝ} {d : Coeff F}
  {S : C → Finset (𝓞 F)} {T : Finset C}

def mean (H : ℝ) (s : ℕ) (a : 𝓞 F) (x : Test F P k T L) (β : Axis F → ℝ) :=
  ∫ y, x.Z y * DisplacedPhase.phase (dual F β)
    (coeff H s a * ∏ j, TileApprox.chart F (y j))
    ∂Measure.pi (fun j => P.μ (BlockIntegral.label x.i x.j j))

theorem make (F : Type) [Field F] [NumberField F] (P : Family (Axis F) C)
    (k : ℕ) (R : ℝ) {b B : ℝ} (hb : b < B) :
    ∀ᶠ t : ℕ in atTop, ∀ {T : Finset C} (x : Test F P k T (exp (B*t)))
      (s : ℕ) (a : 𝓞 F), ‖coeff (height t) s a‖ ≤ R →
      ∃ v : Curve F P (Axis F) k T (exp ((B+1)*t)),
        ∀ β ∈ box (Axis F) b t,
          (∀ S : C → Finset (𝓞 F), draw S (height t) (v.test β) =
            TorusSum.shift (draw S (height t) x) a (shift (height t ^ (s+k+1)) β)) ∧
          MainData.average (v.test β) = mean (height t) s a x β := by
  filter_upwards [PhaseCurve.linear_box F P (Axis F) k R (dual F) hb] with t ht T x s a ha
  obtain ⟨v,hi,hj,hv⟩ := ht x _ ha
  refine ⟨v,fun β hβ => ⟨fun S => draw_shift S _ _ _ _ _ _ hi hj (hv β hβ), ?_⟩⟩
  simp only [MainData.average,Curve.test,hi,hj,mean,hv β hβ]

section Data
variable (w : C → 𝓞 F → ℝ) (H : ℝ) (e : Choice d S X)
    (x : Test F P k (e.B ∪ e.D) L) (y : Test F P l (e.A ∪ e.D) L)
    (z : Test F P m (e.A ∪ e.B) L)

def triple (θ : UnitAddTorus (Axis F)) :=
  TorusSum.polynomial (draw S H x) w (freeze d.a e.A e.u) θ *
  TorusSum.polynomial (draw S H y) w (freeze d.b e.B e.u) θ *
  TorusSum.polynomial (draw S H z) w (freeze d.c e.D e.u) θ

theorem continuous : Continuous (triple w H e x y z) :=
  ((continuous_poly _ _ _).mul (continuous_poly _ _ _)).mul (continuous_poly _ _ _)

def target (β : Axis F → ℝ) :=
  mean H e.A.card (freeze d.a e.A e.u) x β *
  mean H e.B.card (freeze d.b e.B e.u) y β *
  mean H e.D.card (freeze d.c e.D e.u) z β * series d

def translated (Y : ℝ) (β : Axis F → ℝ) :=
  ∑ q : ↥e.V, ∑ θ ∈ TorusSum.finiteCenters (e.allowed q.val q.property).1,
    triple w H e x y z (TorusBox.scaled θ Y β)

def Balanced (r : ℕ) : Prop :=
  e.A.card + k + 1 = r ∧ e.B.card + l + 1 = r ∧ e.D.card + m + 1 = r
end Data

theorem integrated (F : Type) [Field F] [NumberField F] (P : Family (Axis F) C)
    {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}
    (hu : CenterMain.Uniform F P S w) (d : Coeff F) (k l m : ℕ) (R : ℝ)
    {p b B : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b) (hlt : b < B)
    (hB : 2*(p+(Fintype.card (Axis F) : ℝ)*b+2) ≤ B) :
    ∀ᶠ t : ℕ in atTop, ∀ (e : Choice d (S t) (exp (B*t)))
      (x : Test F P k (e.B ∪ e.D) (exp (B*t)))
      (y : Test F P l (e.A ∪ e.D) (exp (B*t)))
      (z : Test F P m (e.A ∪ e.B) (exp (B*t))) (r : ℕ),
      Balanced (k:=k) (l:=l) (m:=m) e r →
      ‖coeff (height t) e.A.card (freeze d.a e.A e.u)‖ ≤ R →
      ‖coeff (height t) e.B.card (freeze d.b e.B e.u)‖ ≤ R →
      ‖coeff (height t) e.D.card (freeze d.c e.D e.u)‖ ≤ R →
      ‖(∫ β in box (Axis F) b t, translated (w t) (height t) e x y z (height t ^ r) β) -
        (∫ β in box (Axis F) b t, target (height t) e x y z β)‖ ≤ exp (-p*t) := by
  filter_upwards [ContinuousCenter.integrated F P hu (Axis F) d k l m hp hb hB,
    make F P k R hlt,make F P l R hlt,make F P m R hlt]
    with t hi hk hl hm e x y z r hr ha hb' hc
  obtain ⟨v,hv⟩ := hk x _ _ ha
  obtain ⟨u,hu'⟩ := hl y _ _ hb'
  obtain ⟨q,hq⟩ := hm z _ _ hc
  have ht := (hi e v u q).2
  have h₁ : (∫ β in box (Axis F) b t, translated (w t) (height t) e x y z (height t ^ r) β) =
      ∫ β in box (Axis F) b t, sumAt (w t) (height t) e (v.test β) (u.test β) (q.test β) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro β hβ
    dsimp only
    rw [translated,sumAt,sum_subtype e.V (fun _ => Iff.rfl)]
    refine sum_congr rfl fun Q _ => ?_
    rw [(hv β hβ).1,(hu' β hβ).1,(hq β hβ).1, hr.1, hr.2.1, hr.2.2,
      TorusSum.block_shift _ _ _ _ (e.allowed Q.val Q.property).1]
    rfl
  have h₂ : (∫ β in box (Axis F) b t, target (height t) e x y z β) =
      ∫ β in box (Axis F) b t, MainData.average (v.test β) * MainData.average (u.test β) *
        MainData.average (q.test β) * series d := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro β hβ
    dsimp only
    rw [target,(hv β hβ).2,(hu' β hβ).2,(hq β hβ).2]
  rw [h₁,h₂]
  exact ht

end ShiftedMain
#print axioms ShiftedMain.make
#print axioms ShiftedMain.continuous
#print axioms ShiftedMain.integrated
