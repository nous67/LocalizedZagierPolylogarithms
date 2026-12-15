import TileApprox

/-!
# Absorption of a displaced archimedean phase

An additive phase at scale `H^r` on a product is exactly a phase on
the product of the `r` scaled mixed embeddings. For fixed tail factors
its Lipschitz constant in the first factor grows at most linearly in
the norm of the frequency, uniformly over bounded tails.
-/
noncomputable section
open NumberField Finset Filter Real
open NumberField.mixedEmbedding (mixedSpace normAtPlace)
open scoped Classical
namespace DisplacedPhase

variable {F : Type} [Field F] [NumberField F]

def point (H : ℝ) (x : 𝓞 F) : mixedSpace F :=
  TileApprox.chart F (AmbientTile.scaled (RingOfIntegers.basis F) H x)

def phase (β : mixedSpace F →L[ℝ] ℝ) (z : mixedSpace F) : ℂ :=
  Complex.exp ((↑(2 * π * β z) : ℂ) * Complex.I)

omit [NumberField F] in
theorem norm_phase (β : mixedSpace F →L[ℝ] ℝ) (z : mixedSpace F) :
    ‖phase β z‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private theorem chord (x y : ℝ) :
    ‖Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I)‖ ≤ ‖x-y‖ := by
  let f := fun t : ℝ => Complex.exp (t * Complex.I)
  have hd : ∀ t : ℝ, HasDerivAt f (f t * Complex.I) t := by
    intro t
    have ht : HasDerivAt (fun r : ℝ => (r:ℂ)) 1 t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t))
    simpa only [one_mul] using (ht.mul_const Complex.I).cexp
  have hn : ∀ t ∈ (Set.univ : Set ℝ), ‖f t * Complex.I‖ ≤ 1 := by
    intro t _
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_exp_ofReal_mul_I]
  simpa only [one_mul] using (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hd t).hasDerivWithinAt) hn (Set.mem_univ y) (Set.mem_univ x)

theorem phase_lip (β : mixedSpace F →L[ℝ] ℝ) (z w : mixedSpace F) :
    ‖phase β z - phase β w‖ ≤ 2 * π * ‖β‖ * ‖z-w‖ := by
  refine (chord (2*π*β z) (2*π*β w)).trans ?_
  rw [← mul_sub, ← map_sub, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 2*π),
    mul_assoc (2*π)]
  exact mul_le_mul_of_nonneg_left (β.le_opNorm _) (by positivity)

private theorem place (z : mixedSpace F) (v : InfinitePlace F) : normAtPlace v z ≤ ‖z‖ := by
  rw [mixedEmbedding.norm_eq_sup'_normAtPlace]
  exact le_sup' (fun w => normAtPlace w z) (mem_univ v)

theorem mixed_mul (z w : mixedSpace F) : ‖z * w‖ ≤ ‖z‖ * ‖w‖ := by
  rw [mixedEmbedding.norm_eq_sup'_normAtPlace (z*w)]
  apply sup'_le
  intro v _
  rw [map_mul]
  exact mul_le_mul (place z v) (place w v) (mixedEmbedding.normAtPlace_nonneg _ _) (norm_nonneg _)

theorem mixed_prod {ι : Type*} (s : Finset ι) {z : ι → mixedSpace F} {R : ℝ}
    (h : ∀ i ∈ s, ‖z i‖ ≤ R) : ‖∏ i ∈ s, z i‖ ≤ R ^ s.card := by
  rw [mixedEmbedding.norm_eq_sup'_normAtPlace]
  apply sup'_le
  intro v _
  rw [map_prod]
  rw [← prod_const]
  exact prod_le_prod (fun _ _ => mixedEmbedding.normAtPlace_nonneg _ _)
    (fun i hi => (place _ v).trans (h i hi))

set_option synthInstance.maxHeartbeats 100000 in
theorem point_prod {ι : Type*} (H : ℝ) (s : Finset ι) (x : ι → 𝓞 F) :
    ∏ i ∈ s, point H (x i) =
      (H ^ s.card)⁻¹ • mixedEmbedding F (algebraMap (𝓞 F) F (∏ i ∈ s, x i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha,ih,point,TileApprox.chart_scaled,
      smul_mul_smul_comm,map_mul,map_mul,card_insert_of_notMem ha,pow_succ,mul_inv_rev]

set_option synthInstance.maxHeartbeats 100000 in
theorem factor {ι : Type*} (H : ℝ) (β : mixedSpace F →L[ℝ] ℝ) (s : Finset ι)
    (x : 𝓞 F) (y : ι → 𝓞 F) :
    phase β (point H x * ∏ i ∈ s, point H (y i)) =
      Complex.exp ((↑(2 * π * (β (mixedEmbedding F
        (algebraMap (𝓞 F) F (x * ∏ i ∈ s, y i))) / H ^ (s.card + 1))) : ℂ) * Complex.I) := by
  rw [point_prod, point, TileApprox.chart_scaled, smul_mul_smul_comm, phase, map_mul,
    map_mul, map_smul, smul_eq_mul, pow_succ, div_eq_inv_mul, mul_inv_rev]

omit [NumberField F] in
theorem phase_add (θ β : mixedSpace F →L[ℝ] ℝ) (z : mixedSpace F) :
    phase (θ + β) z = phase θ z * phase β z := by
  simp only [phase, ContinuousLinearMap.add_apply, mul_add, Complex.ofReal_add, add_mul,
    Complex.exp_add]

omit [NumberField F] in
theorem phase_smul (c : ℝ) (β : mixedSpace F →L[ℝ] ℝ) (z : mixedSpace F) :
    phase (c • β) z = phase β (c • z) := by
  rw [phase, phase, ContinuousLinearMap.smul_apply, map_smul]

set_option synthInstance.maxHeartbeats 100000 in
/-- The frozen coefficient and the free tail may be combined before
applying the first-coordinate estimate. This equality uses no
coprimality conditions, no estimate on the sizes, and allows an empty tail. -/
theorem translated_factor {ι : Type*} (H : ℝ) (θ β : mixedSpace F →L[ℝ] ℝ)
    (r : ℕ) (s : Finset ι) (A x : 𝓞 F) (y : ι → 𝓞 F) :
    let z := mixedEmbedding F (algebraMap (𝓞 F) F (A * (x * ∏ i ∈ s, y i)))
    phase (θ + (H ^ (r + s.card + 1))⁻¹ • β) z =
      phase θ z * phase β (point H x *
        ((H^r)⁻¹ • mixedEmbedding F (algebraMap (𝓞 F) F A) *
          ∏ i ∈ s, point H (y i))) := by
  dsimp only
  rw [phase_add, phase_smul, point_prod, point, TileApprox.chart_scaled,
    smul_mul_smul_comm, smul_mul_smul_comm]
  congr 2
  rw [mul_left_comm A, map_mul, map_mul, map_mul, map_mul,
    show r + s.card + 1 = 1 + (r + s.card) by omega, pow_add, pow_one, pow_add,
    mul_inv, mul_inv]

variable {S : Finset (𝓞 F)} {Ξ : Type*}

def weight (H : ℝ) (β : mixedSpace F →L[ℝ] ℝ)
    (ψ : ↥S → ℂ) (φ : Ξ → ℂ) (tail : Ξ → mixedSpace F) (a : ↥S × Ξ) : ℂ :=
  phase β (point H a.1.val * tail a.2) * (ψ a.1 * φ a.2)

theorem norm_weight (H : ℝ) (β : mixedSpace F →L[ℝ] ℝ)
    {ψ : ↥S → ℂ} {φ : Ξ → ℂ} (tail : Ξ → mixedSpace F)
    (hψ : ∀ x, ‖ψ x‖ ≤ 1) (hφ : ∀ a, ‖φ a‖ ≤ 1) (a : ↥S × Ξ) :
    ‖weight H β ψ φ tail a‖ ≤ 1 := by
  rw [weight, norm_mul, norm_phase, one_mul, norm_mul]
  exact mul_le_one₀ (hψ _) (norm_nonneg _) (hφ _)

private theorem split (z w p q c : ℂ) (hz : ‖z‖ = 1) (hq : ‖q‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    ‖z * (p*c) - w * (q*c)‖ ≤ ‖p-q‖ + ‖z-w‖ := by
  rw [show z * (p*c) - w * (q*c) = z*((p-q)*c)+(z-w)*(q*c) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, hz, one_mul, norm_mul, norm_mul, norm_mul q c]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hc)
    (mul_le_of_le_one_right (norm_nonneg _) (mul_le_one₀ hq (norm_nonneg _) hc))

theorem point_dist (H : ℝ) (x y : 𝓞 F) :
    ‖point H x - point H y‖ ≤ TileApprox.width F *
      dist (AmbientTile.scaled (RingOfIntegers.basis F) H x)
        (AmbientTile.scaled (RingOfIntegers.basis F) H y) := by
  rw [point,point,← map_sub,dist_eq_norm]
  exact (TileApprox.chart F).toContinuousLinearMap.le_opNorm _

theorem weight_lip {H R L : ℝ} {β : mixedSpace F →L[ℝ] ℝ} {ψ : ↥S → ℂ}
    {φ : Ξ → ℂ} {tail : Ξ → mixedSpace F}
    (hL : 0 ≤ L) (hβ : ‖β‖ ≤ L) (hψ : ∀ x, ‖ψ x‖ ≤ 1) (hφ : ∀ a, ‖φ a‖ ≤ 1)
    (ht : ∀ a, ‖tail a‖ ≤ R)
    (hl : ∀ x y : ↥S, ‖ψ x - ψ y‖ ≤ L * ‖point H x.val - point H y.val‖)
    (x y : ↥S) (a : Ξ) :
    ‖weight H β ψ φ tail (x,a) - weight H β ψ φ tail (y,a)‖ ≤
      ((1 + 2*π*R) * TileApprox.width F) * L *
        dist (AmbientTile.scaled (RingOfIntegers.basis F) H x.val)
          (AmbientTile.scaled (RingOfIntegers.basis F) H y.val) := by
  let z := point H x.val
  let w := point H y.val
  have hr := (norm_nonneg _).trans (ht a)
  have hp : ‖phase β (z*tail a) - phase β (w*tail a)‖ ≤
      2*π*L * (‖z-w‖*R) := by
    refine (phase_lip β _ _).trans ?_
    rw [← sub_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hβ (by positivity))
      ((mixed_mul _ _).trans (mul_le_mul_of_nonneg_left (ht a) (norm_nonneg _)))
      (norm_nonneg _) (by positivity)
  refine (split _ _ (ψ x) (ψ y) (φ a) (norm_phase β (z*tail a)) (hψ y) (hφ a)).trans ?_
  refine (add_le_add (hl x y) hp).trans ?_
  calc
    _ = ((1+2*π*R)*L) * ‖z-w‖ := by change L * ‖z-w‖ + _ = _; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (point_dist H x.val y.val)
      (by positivity : 0 ≤ (1+2*π*R)*L)).trans_eq (by ring)

/-- No lower bound on the height is required. The threshold is independent
of the alphabet, the frequency, and the functions. -/
theorem eventual (F : Type) [Field F] [NumberField F] (R b : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ {S : Finset (𝓞 F)} {Ξ : Type*} {H : ℝ}
      {β : mixedSpace F →L[ℝ] ℝ} {ψ : ↥S → ℂ} {φ : Ξ → ℂ} {tail : Ξ → mixedSpace F},
      ‖β‖ ≤ exp (b*t) → (∀ x, ‖ψ x‖ ≤ 1) → (∀ a, ‖φ a‖ ≤ 1) → (∀ a, ‖tail a‖ ≤ R) →
      (∀ x y : ↥S, ‖ψ x - ψ y‖ ≤ exp (b*t) * ‖point H x.val - point H y.val‖) →
      (∀ a, ‖weight H β ψ φ tail a‖ ≤ 1) ∧
      (∀ x y : ↥S, ∀ a, ‖weight H β ψ φ tail (x,a) - weight H β ψ φ tail (y,a)‖ ≤
        exp ((b+1)*t) * dist (AmbientTile.scaled (RingOfIntegers.basis F) H x.val)
          (AmbientTile.scaled (RingOfIntegers.basis F) H y.val)) := by
  let C := (1 + 2*π*R) * TileApprox.width F
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop C)]
    with t ht S Ξ H β ψ φ tail hβ hψ hφ htail hl
  refine ⟨norm_weight H β tail hψ hφ, fun x y a =>
    (weight_lip (exp_pos _).le hβ hψ hφ htail hl x y a).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  rw [add_mul b, one_mul, Real.exp_add, mul_comm (exp (b*t))]
  exact mul_le_mul_of_nonneg_right
    (ht.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))) (exp_pos _).le

end DisplacedPhase
#print axioms DisplacedPhase.norm_phase
#print axioms DisplacedPhase.phase_lip
#print axioms DisplacedPhase.mixed_mul
#print axioms DisplacedPhase.mixed_prod
#print axioms DisplacedPhase.point_prod
#print axioms DisplacedPhase.factor
#print axioms DisplacedPhase.norm_weight
#print axioms DisplacedPhase.point_dist
#print axioms DisplacedPhase.weight_lip
#print axioms DisplacedPhase.eventual
#print axioms DisplacedPhase.phase_add
#print axioms DisplacedPhase.phase_smul
#print axioms DisplacedPhase.translated_factor
