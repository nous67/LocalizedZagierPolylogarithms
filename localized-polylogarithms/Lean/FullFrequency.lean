import TruncatedCount
import SpectralTail
import TargetValue

/-!
# Uniform comparison with the full absolutely convergent singular integral

The theorem constructs a single system of laws. The number of terms in
each product, the accuracy and the growth of the test Lipschitz bound are
chosen afterwards. The full integral has no frequency parameter.
-/
noncomputable section
open NumberField Finset Real Filter MeasureTheory WeightFive.FourierCount
open scoped Classical
namespace FullFrequency
open MainData GlobalSieve CenterFamily TileScales ShiftedMain ArcLaws EquationReduction
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 200000

variable (F : Type) [Field F] [NumberField F] {C : Type*} [Fintype C]
    (P : Family (Axis F) C)
    {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)


theorem absorb (p : ℝ) : ∀ᶠ t : ℕ in atTop, 5*exp (-(p+1)*t) ≤ exp (-p*t) := by
  filter_upwards [eventually_ge_atTop 5] with t ht
  have ht' : (5:ℝ) ≤ t := by exact_mod_cast ht
  have hh : (5:ℝ) ≤ exp t := by linarith [add_one_le_exp (t:ℝ)]
  exact (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans_eq
    (by rw [← Real.exp_add]; congr 1; ring)

def Uniform (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ) : Prop :=
  ∀ (d : Coeff F) (k l m r : ℕ) (p A : ℝ), 0 ≤ p → 0 ≤ A → k+1 ≤ r →
    2*((r-(k+1))+(r-(l+1))+(r-(m+1)))-(r-(k+1))+2 ≤ r →
    ∀ᶠ t : ℕ in atTop, ∀ {X L : ℝ} (e : Choice d (S t) X)
      (x : Test F P k (e.B ∪ e.D) L)
      (y : Test F P l (e.A ∪ e.D) L)
      (z : Test F P m (e.A ∪ e.B) L),
      0 ≤ L → L ≤ exp (A*t) → Balanced (k:=k) (l:=l) (m:=m) e r → BlockSplit.Product x →
      Integrable (target (height t) e x y z) ∧
      ‖((height t ^ r) ^ Fintype.card (Axis F)) • solutions (w t) (height t) e x y z -
        ∫ β, target (height t) e x y z β‖ ≤ exp (-p*t)

include h in
theorem uniform (hg : System F P S w) (ht : TruncatedCount.Uniform F P S w) : Uniform F P S w := by
  intro d k l m r p A hp hA hk hbgt
  obtain ⟨b₀,_,hv⟩ := ht d k l m r (p+1) (by positivity) hk hbgt
  let b := max b₀ (p+1+A+1)
  have hb : p+1+A < b := (lt_add_one _).trans_le (le_max_right _ _)
  filter_upwards [hv b (le_max_left _ _) A,
    SpectralTail.uniform F P h hg.sieve d k l m hA (by positivity : 0 ≤ p+1) hb,absorb p]
    with t hc hf he X L e x y z hL ha hbal hx
  have hu := hc e x y z ha hbal hx
  obtain ⟨hi,hd⟩ := hf e x y z hL ha
  refine ⟨hi,?_⟩
  rw [← dist_eq_norm] at hu hd ⊢
  refine (dist_triangle _ _ _).trans ((add_le_add hu hd).trans ?_)
  linarith only [he]

include h in
theorem laws [Nonempty C] :
    ∃ (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ),
      System F P S w ∧ Uniform F P S w := by
  obtain ⟨S,w,hg,ht⟩ := TruncatedCount.laws F P h
  exact ⟨S,w,hg,uniform F P h hg ht⟩

end FullFrequency
#print axioms FullFrequency.absorb
#print axioms FullFrequency.uniform
#print axioms FullFrequency.laws
