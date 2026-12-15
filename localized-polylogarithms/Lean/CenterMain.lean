import MainData
import CenterBudget
import CenterIntegral

/-!
# The main term over all exact centers at bounded residual conductor

The cap X on the auxiliary conductor need not equal the radius of the
displacement box. We may take the former larger to absorb its Euler tail
even after absolute integration. No local Fourier estimates are assumed.
-/
noncomputable section
open NumberField Finset Filter Real Module.Free MeasureTheory
open scoped Classical
namespace CenterMain
open MainData GlobalSieve ArcLaws CenterFamily TileScales
set_option maxHeartbeats 1800000
variable (F : Type) [Field F] [NumberField F] {C : Type*} [Fintype C]
  (P : Family (ChooseBasisIndex ℤ (𝓞 F)) C)
  {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}

def Uniform (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ) : Prop :=
  ∀ (d : Coeff F) (k l m : ℕ) (p b : ℝ), 0 ≤ p → 2*(p+1) ≤ b →
  ∀ᶠ t : ℕ in atTop, ∀ (e : Choice d (S t) (exp (b*t)))
    (x : Test F P k (e.B ∪ e.D) (exp ((b+1)*t)))
    (y : Test F P l (e.A ∪ e.D) (exp ((b+1)*t)))
    (z : Test F P m (e.A ∪ e.B) (exp ((b+1)*t))),
    ‖sumAt (w t) (height t) e x y z - average x * average y * average z * series d‖ ≤ exp (-p*t)

theorem uniform
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
    (hg : System F P S w) : Uniform F P S w := by
  intro d k l m p b hp hb
  have hb₀ : 0 ≤ b := by linarith
  have hq : 0 ≤ p+1 := by positivity
  have hr : 0 ≤ b+1 := by positivity
  obtain ⟨hd,hc⟩ := mul_ne_zero_iff.mp d.ne
  obtain ⟨ha,hb'⟩ := mul_ne_zero_iff.mp hd
  filter_upwards [CenterFamily.uniform F P h hg ha hb' hc d.ab d.ac d.bc k l m hq hb₀,
    hg.sieve 0 0 le_rfl le_rfl, BlockIntegral.uniform k hg.sieve hq hr,
    BlockIntegral.uniform l hg.sieve hq hr, BlockIntegral.uniform m hg.sieve hq hr,
    CenterBudget.decay p b (moment d) ‖series d‖ hp hb (moment_nonneg d) (norm_nonneg _),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop b)]
    with t hmain g hx hy hz hdec ht e x y z
  have hxw : exp (b*t) ≤ exp ((t:ℝ)^2) :=
    exp_le_exp.mpr (by rw [sq]; exact mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))
  obtain ⟨ax,nx⟩ := usable g.1 x (exp_pos _).le
  obtain ⟨ay,ny⟩ := usable g.1 y (exp_pos _).le
  obtain ⟨az,nz⟩ := usable g.1 z (exp_pos _).le
  have hem := hmain e.A e.B e.D e.u e.V e.ab e.ac e.bc e.retained e.allowed
    _ _ _ ax ay az
  have hcmp := (aggregate (w t) (draw (S t) (height t) x) (draw (S t) (height t) y)
    (draw (S t) (height t) z) (exp ((t:ℝ)^2)) e.V
    (freeze d.a e.A e.u) (freeze d.b e.B e.u) (freeze d.c e.D e.u) d.a d.b d.c).trans hem
  have htail := ArcReplace.tail F d.a d.b d.c d.ne d.ab d.ac d.bc d.two e.V (exp_pos _) hxw
    e.cover (fun q hq' => (e.allowed q hq').1)
  exact (CenterBudget.bound hcmp htail nx ny nz (avg_norm x) (avg_norm y) (avg_norm z)
    (hx x.i x.j x.Z x.norm x.lip) (hy y.i y.j y.Z y.norm y.lip)
    (hz z.i z.j z.Z z.norm z.lip)).trans hdec

/-- All quantifiers on coefficients, numbers of factors and precision
come after the one choice of probability laws. -/
theorem laws [Nonempty C]
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0) :
    ∃ (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ),
      System F P S w ∧ Uniform F P S w := by
  obtain ⟨S,w,hg⟩ := ArcLaws.laws F P h
  exact ⟨S,w,hg,uniform F P h hg⟩

/-- The center sum and the product of the three continuous integrals
may depend on the displacement. The only extra analytic input to this
corollary is integrability of these two functions on the indicated box. -/
theorem integrated (h : Uniform F P S w) (J : Type*) [Fintype J]
    (d : Coeff F) (k l m : ℕ) {p b B : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hB : 2*(p+(Fintype.card J : ℝ)*b+2) ≤ B) :
    ∀ᶠ t : ℕ in atTop, ∀ (e : Choice d (S t) (exp (B*t)))
      (x : (J → ℝ) → Test F P k (e.B ∪ e.D) (exp ((B+1)*t)))
      (y : (J → ℝ) → Test F P l (e.A ∪ e.D) (exp ((B+1)*t)))
      (z : (J → ℝ) → Test F P m (e.A ∪ e.B) (exp ((B+1)*t))),
      let f := fun β => sumAt (w t) (height t) e (x β) (y β) (z β)
      let g := fun β => average (x β) * average (y β) * average (z β) * series d
      let U := CenterIntegral.box J b t
      IntegrableOn f U → IntegrableOn g U →
      (∫ β in U, ‖f β - g β‖) ≤ exp (-p*t) ∧
        ‖(∫ β in U, f β) - (∫ β in U, g β)‖ ≤ exp (-p*t) := by
  have hbudget : 2*(p+(Fintype.card J : ℝ)*b+1+1) ≤ B := by linarith
  filter_upwards [h d k l m _ _ (by positivity) hbudget, CenterIntegral.bound J p b,
    CenterIntegral.norm_bound J p b] with t hm hi hn e x y z f g U hf hg
  have hfg (β) (_ : β ∈ U) := hm e (x β) (y β) (z β)
  simp only [neg_mul] at hfg
  exact ⟨hn f g hf hg hfg, hi f g hf hg hfg⟩

end CenterMain
#print axioms CenterMain.uniform
#print axioms CenterMain.laws
#print axioms CenterMain.integrated
