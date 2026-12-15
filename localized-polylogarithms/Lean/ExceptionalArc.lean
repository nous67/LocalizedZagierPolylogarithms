import CenterNorm
import MajorArc
import ExceptionalIntegral
import UnionBound

/-!
# Exceptional conductors as measurable regions of the counting torus
-/
noncomputable section
open NumberField Real Filter Finset MeasureTheory WeightFive.FourierCount
open scoped Classical
namespace ExceptionalArc
open MainData CenterFamily TileScales ShiftedMain GlobalSieve ArcLaws ContinuousCenter
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] {C : Type*}
  {S : C → Finset (𝓞 F)} {d : Coeff F} {X : ℝ}

def levels (e : Choice d S X) (t : ℕ) :=
  e.V.filter (ArcTest.Large (exp ((t:ℝ)^2)))

theorem nonzero (e : Choice d S X) (t : ℕ) : ∀ q ∈ levels e t, q ≠ ⊥ :=
  fun q hq => (e.allowed q (mem_filter.mp hq).1).1

def region (e : Choice d S X) (r : ℕ) (b : ℝ) (t : ℕ) :=
  TorusUnion.region (nonzero e t) (height t ^ r) b t

theorem measurable (e : Choice d S X) (r : ℕ) (b : ℝ) (t : ℕ) :
    MeasurableSet (region e r b t) := TorusUnion.measurable _ _ _ _

variable [Fintype C] (F : Type) [Field F] [NumberField F] (P : Family (Axis F) C)
    {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}

theorem uniform
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
    (hg : System F P S w) (d : Coeff F) (k l m : ℕ)
    {p b B : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b) (hlt : b < B) :
    ∀ᶠ t : ℕ in atTop, ∀ (e : Choice d (S t) (exp (B*t)))
      (x : Test F P k (e.B ∪ e.D) (exp (B*t)))
      (y : Test F P l (e.A ∪ e.D) (exp (B*t)))
      (z : Test F P m (e.A ∪ e.B) (exp (B*t))) (r : ℕ),
      Balanced (k:=k) (l:=l) (m:=m) e r →
      ∀ U : Set (UnitAddTorus (Axis F)), MeasurableSet U → U ⊆ region e r b t →
      ((height t ^ r) ^ Fintype.card (Axis F)) *
        (∫ θ in U, ‖triple (w t) (height t) e x y z θ‖ ∂prob (Axis F)) ≤ exp (-p*t) := by
  obtain ⟨R,hR⟩ := CoeffBound.eventual F P hg.sieve d
  obtain ⟨hab,hc⟩ := mul_ne_zero_iff.mp d.ne
  obtain ⟨ha,hb'⟩ := mul_ne_zero_iff.mp hab
  filter_upwards [UnionBound.eventual F b,hR,hg.sieve 0 0 le_rfl le_rfl,
    ExceptionalIntegral.uniform F P h hg ha hb' hc d.ab d.ac d.bc k l m (Axis F)
      hp (hb.trans hlt.le) hb, make F P k R hlt,make F P l R hlt,make F P m R hlt]
    with t ht hcoef g hi hk hl hm e x y z r hr U hU hu
  have hH : 1 ≤ height t := one_le_exp_iff.mpr (by positivity)
  have hY : height t ≤ height t ^ r := by
    rw [← hr.1,pow_succ]
    exact le_mul_of_one_le_left (zero_le_one.trans hH) (one_le_pow₀ hH)
  obtain ⟨h₁,h₂,h₃⟩ := hcoef e
  obtain ⟨v,hv⟩ := hk x _ _ h₁
  obtain ⟨u,hu'⟩ := hl y _ _ h₂
  obtain ⟨q,hq⟩ := hm z _ _ h₃
  have hE := hi e.A e.B e.D e.u e.V e.ab e.ac e.bc e.retained e.allowed
    (fun β => draw (S t) (height t) (v.test β))
    (fun β => draw (S t) (height t) (u.test β))
    (fun β => draw (S t) (height t) (q.test β))
    (fun _ _ _ => 1)
    (fun β _ => (usable g.1 (v.test β) (exp_pos _).le).1)
    (fun β _ => (usable g.1 (u.test β) (exp_pos _).le).1)
    (fun β _ => (usable g.1 (q.test β) (exp_pos _).le).1)
    (by intros; simp)
    (fun Q _ _ χ _ => ⟨measurable_const,
      (((wave_cont (S := S t) v (w t) (height t) Q _ χ).mul
        (wave_cont u _ _ _ _ _)).mul (wave_cont q _ _ _ _ _)).measurable⟩)
  refine (ht _ hY _ (nonzero e t) U hU hu _ (ShiftedMain.continuous (w t)
    (height t) e x y z).norm (fun _ => norm_nonneg _)).trans ?_
  refine le_trans (le_of_eq ?_) hE.2.2.1
  apply setIntegral_congr_fun measurableSet_Icc
  intro β hβ
  dsimp only
  simp only [one_mul,(hv β hβ).1,(hu' β hβ).1,(hq β hβ).1,hr.1,hr.2.1,hr.2.2]
  exact (CenterNorm.sum (w t) (draw (S t) (height t) x) (draw (S t) (height t) y)
    (draw (S t) (height t) z) (nonzero e t) (freeze d.a e.A e.u)
    (freeze d.b e.B e.u) (freeze d.c e.D e.u) (RealShift.shift (height t ^ r) β)).symm

end ExceptionalArc
#print axioms ExceptionalArc.nonzero
#print axioms ExceptionalArc.measurable
#print axioms ExceptionalArc.uniform
