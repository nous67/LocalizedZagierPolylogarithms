import ArcHeight
import SlopeHeight
import ProductBilinear
import BlockSplit
import FrozenSize

/-!
# Localization of a large free product

The coefficients, lattice-coordinate projections, modulus, slope,
displacement and good difference sets are all obtained from the
number-field data. No Diophantine approximation input is assumed.
-/
noncomputable section
open NumberField Finset Real Filter WeightFive.FourierCount
open scoped Classical
namespace SlopeLocal
open ArcHeight TraceCenter TileScales GlobalSieve MainData
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 250000

theorem loss (d : ℕ) (R Δ : ℝ) (hR : 0 < R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ t : ℕ in atTop, ∀ {K q H Z : ℝ} {m M : ℕ},
      0 ≤ K → 0 < Z →
      2*K*3^M*(H^d)^m ≤ exp (Δ*t) →
      q ≤ 2*K * (2*3^M*8^d*(R*H^m)^d / Z) →
      q * Z ≤ exp (L*t) := by
  refine ⟨|Δ|+1,by positivity,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (2*8^d*R^d))] with t ht K q H Z m M _ hZ ha hq
  rw [← mul_div_assoc] at hq
  calc
    _ ≤ _ := (le_div_iff₀ hZ).mp hq
    _ = (2*K*3^M*(H^d)^m) * (2*8^d*R^d) := by
      rw [mul_pow,←pow_mul,←pow_mul H,Nat.mul_comm m d]
      ring
    _ ≤ exp (|Δ| *t) * exp t := by
      refine mul_le_mul (ha.trans (exp_le_exp.mpr ?_)) (ht.trans ?_) (by positivity)
        (exp_pos _).le
      · exact mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)
      · exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
    _ = _ := by rw [← Real.exp_add,add_mul,one_mul]

variable (F : Type) [Field F] [NumberField F] {C : Type*} [Fintype C]
  (P : Family (Axis F) C)
  {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}

/-- Estimate before multiplying back by the conductor gcd. -/
theorem uniform
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
    (hg : FrozenLaws.Good F P S w) {c : ℝ} (hc : 0 < c)
    (g u m : ℕ) (hu : m+1 ≤ u) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ t : ℕ in atTop,
    ∀ {k : ℕ} {T : Finset C} {B : ℝ} (x : Test F P k T B),
      BlockSplit.Product x → u+(m+1) = k+1 → ∀ a : 𝓞 F, a ≠ 0 →
      (∀ v : InfinitePlace F, c * height t ^g ≤ ‖v.embedding (algebraMap (𝓞 F) F a)‖) →
      ∀ α : UnitAddTorus (Axis F),
      let q := ‖TorusSum.polynomial (draw (S t) (height t) x) (w t) a α‖^2
      let d := Module.finrank ℚ F
      0 < q → 1 ≤ q*(height t ^d)^m * SlopeCount.scale t ^d →
      ∃ (θ : F) (β : Axis F → ℝ),
        α = TorusBox.scaled (center F θ) (height t ^ (g+u+(m+1))) β ∧
        q * ((Ideal.absNorm (reduced F θ a):ℝ)*volume F β) ≤ exp (L*t) := by
  let d := Module.finrank ℚ F
  let M := 10 * d * (m+1)
  have hd : 0 < d := Module.finrank_pos
  have hM : d < M := by
    unfold M
    rw [mul_add,mul_one]
    omega
  obtain ⟨A,Δ,hA,_,hb⟩ := ProductBilinear.uniform F P h hg u (m+1) M
  let W := TraceLift.width F
  have hw : 0 ≤ W := TraceLift.width_nonneg F
  let R := A + W / c + 1
  have hr : 0 < R := by unfold R; positivity
  have hAR : A ≤ R := by unfold R; have := div_nonneg hw hc.le; linarith
  have hWR : W ≤ c * R := by
    rw [mul_comm,← div_le_iff₀ hc]
    unfold R
    linarith
  obtain ⟨L,hL,hcost⟩ := loss d R Δ hr
  refine ⟨L,hL,?_⟩
  filter_upwards [hg 0 0 le_rfl le_rfl,hb,hcost,
    SlopeCount.uniform F A W Δ hA] with t G hp hnum hs k T B x hx hxk a ha ha' α q _ hq hlarge
  obtain ⟨i,j,X,Y,hX,hY,hpoly⟩ := BlockSplit.split G.1 x hx hxk a
  obtain ⟨z,f,l,hz,_,hl,he⟩ := ChordLift.approximate a α
  obtain ⟨D,K,U,hK,hU,huU,hD,heK,hb'⟩ := hp i j a X Y hX hY α f
  let H := height t
  let δ := fun w => ChordLift.defect a α w (f w)
  let τ := SlopeCount.scale t
  have hτ : 0 < τ := exp_pos _
  have hH : 1 ≤ H := one_le_exp_iff.mpr (by positivity)
  have hH' := zero_lt_one.trans_le hH
  have hU' : 0 < (U:ℝ) := by exact_mod_cast hU
  have hL' : H^(m+1) ≤ (U:ℝ) := (pow_le_pow_right₀ hH hu).trans huU
  have hδ (w) : 0 ≤ δ w := norm_nonneg _
  have hmass : q ≤ K * ∑ w ∈ D, (3/(1+(U:ℝ)*δ w))^M := by
    unfold q
    rw [hpoly]
    exact hb'
  have hε : H^(m+1) * (W * (τ / U)) ≤ W * τ := by
    calc
      _ ≤ (U:ℝ) * (W * (τ / U)) := mul_le_mul_of_nonneg_right hL' (by positivity)
      _ = _ := by field_simp
  obtain ⟨hq',θ,hθ,_⟩ := hs m M D (fun w => (U:ℝ)*δ w) K (A * H^(m+1))
    (W*(τ/U)) q l (TraceLift.lift F z) a le_rfl hK (by positivity) (by positivity) hq ha
    (fun w => mul_nonneg hU'.le (hδ w)) le_rfl hε heK hlarge hmass (fun w _ => hl w) hD
    (fun w hw' v => (he w v).trans (mul_le_mul_of_nonneg_left
      ((le_div_iff₀ hU').mpr ((mul_comm _ _).le.trans (mem_filter.mp hw').2.2)) hw))
  let β := H^(g+u+(m+1)) • (z - coord F θ)
  refine ⟨θ,β,(translate F θ α z hz (pow_ne_zero _ hH'.ne')).symm,?_⟩
  have hN : 0 < (Ideal.absNorm (reduced F θ a):ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (reduced_ne F θ a)))
  have hv := zero_lt_one.trans_le (volume_one F β)
  apply hnum hK (mul_pos hN hv) heK
  refine hq'.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact pack F z θ a _ l δ hM hc hH' hr hWR huU ha'
    (fun w h' => (mem_filter.mp h').2.1) hδ
    (fun w h' v => (hD w (mem_filter.mp h').1 v).trans
      (mul_le_mul_of_nonneg_right hAR (pow_nonneg hH'.le _)))
    (fun w h' => (hθ w h').1) (fun w h' => (hθ w h').2.1) he

end SlopeLocal
#print axioms SlopeLocal.loss
#print axioms SlopeLocal.uniform
