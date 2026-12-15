import ProductCube
import FrozenLaws

/-!
# Lattice windows for the two free products

The norm of the integral basis chart controls all conjugates on the
supports. The inverse chart then puts the first product into a coordinate
box. Its volume cancels exactly the first energy denominator, leaving
the full volume saving of the second product up to exponential losses.
No lower bound on any archimedean coordinate is used here.
-/

noncomputable section
open NumberField Finset Filter Real Module.Free
open scoped Classical
namespace ProductWindow
open TileScales GlobalSieve FrozenLaws GluingScreen

variable {F : Type} [Field F] [NumberField F] {C : Type*} [Fintype C]
  {P : Family (ChooseBasisIndex ℤ (𝓞 F)) C}
  {S : C → Finset (𝓞 F)} {w : C → 𝓞 F → ℝ}

/-- Every conjugate of a single letter in the common alphabet. -/
theorem conjugate {H W cap X ε : ℝ} (hH : 0 < H)
    (G : Discrete (RingOfIntegers.basis F) P H W cap X ε S w)
    (x : ↥(sites S)) (σ : F →+* ℂ) :
    ‖σ (algebraMap (𝓞 F) F x.val)‖ ≤ (TileApprox.width F * P.R) * H := by
  obtain ⟨j,_,hx⟩ := mem_biUnion.mp x.property
  let y := AmbientTile.scaled (RingOfIntegers.basis F) H x.val
  have hy : ‖y‖ ≤ P.R := P.bound j _ (G.valid j x.val hx).2.2
  have hc : ‖TileApprox.chart F y‖ ≤ TileApprox.width F * P.R :=
    ((TileApprox.chart F).toContinuousLinearMap.le_opNorm y).trans
      (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  have hp : mixedEmbedding.normAtPlace (InfinitePlace.mk σ) (TileApprox.chart F y) ≤
      TileApprox.width F * P.R := by
    rw [mixedEmbedding.norm_eq_sup'_normAtPlace] at hc
    exact (le_sup' (fun v => mixedEmbedding.normAtPlace v (TileApprox.chart F y))
      (mem_univ (InfinitePlace.mk σ))).trans hc
  unfold y at hp
  rwa [TileApprox.chart_scaled, mixedEmbedding.normAtPlace_smul, abs_of_pos (inv_pos.mpr hH),
    mixedEmbedding.normAtPlace_apply, InfinitePlace.apply, ← div_eq_inv_mul, div_le_iff₀ hH] at hp

omit [NumberField F] in
theorem product {A H : ℝ} (h : ∀ x : ↥(sites S), ∀ σ : F →+* ℂ,
    ‖σ (algebraMap (𝓞 F) F x.val)‖ ≤ A * H)
    {k : ℕ} (x : Fin k → ↥(sites S)) (σ : F →+* ℂ) :
    ‖σ (algebraMap (𝓞 F) F (∏ j, (x j).val))‖ ≤ A^k * H^k := by
  rw [map_prod,map_prod,norm_prod,← mul_pow]
  calc
    _ ≤ ∏ _j : Fin k, A*H := prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => h (x j) σ)
    _ = _ := by rw [prod_const,card_univ,Fintype.card_fin]

theorem coordinates {A H : ℝ} (h : ∀ x : ↥(sites S), ∀ σ : F →+* ℂ,
    ‖σ (algebraMap (𝓞 F) F x.val)‖ ≤ A * H)
    {k : ℕ} (x : Fin k → ↥(sites S)) (i : ChooseBasisIndex ℤ (𝓞 F)) :
    |(RingOfIntegers.basis F).equivFun (∏ j, (x j).val) i| ≤
      (⌈TileApprox.bound F (A^k) * H^k⌉₊ : ℤ) := by
  have hx := (ProductCube.coordinate F _ (product h x) i).trans (Nat.le_ceil _)
  exact_mod_cast hx

omit [NumberField F] in
theorem difference {A H : ℝ} (h : ∀ x : ↥(sites S), ∀ σ : F →+* ℂ,
    ‖σ (algebraMap (𝓞 F) F x.val)‖ ≤ A * H)
    {k : ℕ} (x y : Fin k → ↥(sites S)) (σ : InfinitePlace F) :
    ‖σ.embedding (algebraMap (𝓞 F) F ((∏ j, (x j).val) - ∏ j, (y j).val))‖ ≤
      (2*A^k) * H^k := by
  rw [map_sub,map_sub,mul_assoc,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (product h x _) (product h y _))

theorem ceil_le {H a : ℝ} (hH : 1 ≤ H) (ha : 0 ≤ a) :
    (⌈a*H⌉₊:ℝ) ≤ (a+1)*H := by
  rw [add_mul,one_mul]
  exact (Nat.ceil_lt_add_one (by positivity)).le.trans (add_le_add le_rfl hH)

/-- The bound applies to any integer windows of the prescribed sizes. -/
theorem cost (d u v M : ℕ) (R A B : ℝ) :
    ∃ Δ : ℝ, 0 ≤ Δ ∧ ∀ᶠ t : ℕ in atTop, ∀ L U : ℕ,
      (L:ℝ) ≤ R * height t ^ u → (U:ℝ) ≤ 2 * height t ^ u →
      2 * ((exp (A*t)/height t^(d*u)) *
        ((exp (B*t)/height t^(d*v)) * (((2*(L+M*U)+1:ℕ):ℝ)^d))) *
        3^M * (height t ^ d)^v ≤ exp (Δ*t) := by
  let D := 2*(R + 2*(M:ℝ))+1
  let K := 2*D^d*3^M
  refine ⟨1 + (|A|+|B|), by positivity, ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop K)]
    with t ht L U hL hU
  have hh : 0 < height t := exp_pos _
  have h1 : 1 ≤ height t ^ u := one_le_pow₀ (one_le_exp (by positivity))
  have hbox : ((2*(L+M*U)+1:ℕ):ℝ)^d ≤ D^d * height t^(d*u) := by
    rw [Nat.mul_comm d u,pow_mul,← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    unfold D
    linarith only [h1,hL,mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg M)]
  have hK : K ≤ exp t :=
    ht.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  rw [← pow_mul]
  calc
    _ ≤ 2 * ((exp (A*t)/height t^(d*u)) *
        ((exp (B*t)/height t^(d*v)) * (D^d * height t^(d*u)))) * 3^M * height t^(d*v) := by
      gcongr
    _ = K * (exp (A*t) * exp (B*t)) := by
      unfold K
      field_simp
    _ ≤ exp t * (exp (A*t) * exp (B*t)) :=
      mul_le_mul_of_nonneg_right hK (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add, exp_le_exp, add_mul 1, one_mul, add_mul |A|]
      exact add_le_add le_rfl (add_le_add
        (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity))
        (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)))

/-- One coordinate window for the first product and one conjugate bound
for all differences of the second product, uniform in the labels. -/
theorem uniform (F : Type) [Field F] [NumberField F]
    (P : GlobalSieve.Family (ChooseBasisIndex ℤ (𝓞 F)) C)
    {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}
    (hg : FrozenLaws.Good F P S w) (u v M : ℕ) (A B : ℝ) :
    ∃ A₀ Δ : ℝ, 0 ≤ A₀ ∧ 0 ≤ Δ ∧ ∀ᶠ t : ℕ in atTop, ∃ L U : ℕ,
      0 < U ∧ height t ^ u ≤ (U:ℝ) ∧
      (∀ x : Fin u → ↥(sites (S t)), ∀ i : ChooseBasisIndex ℤ (𝓞 F),
        |(RingOfIntegers.basis F).equivFun (∏ j, (x j).val) i| ≤ (L : ℤ)) ∧
      (∀ x y : Fin v → ↥(sites (S t)), ∀ σ : InfinitePlace F,
        ‖σ.embedding (algebraMap (𝓞 F) F ((∏ j, (x j).val) - ∏ j, (y j).val))‖ ≤
          A₀ * height t ^ v) ∧
      2 * ((exp (A*t)/(height t)^(Module.finrank ℚ F*u)) *
        ((exp (B*t)/(height t)^(Module.finrank ℚ F*v)) *
          (((2*(L+M*U)+1:ℕ):ℝ)^Fintype.card (ChooseBasisIndex ℤ (𝓞 F))))) *
            3^M * (height t ^ Module.finrank ℚ F)^v ≤ exp (Δ*t) := by
  let R := TileApprox.width F * P.R
  let D := TileApprox.bound F (R^u)
  have hR : 0 ≤ R := mul_nonneg (norm_nonneg _) P.hR
  have hD : 0 ≤ D := mul_nonneg (norm_nonneg _) (pow_nonneg hR u)
  obtain ⟨Δ,hΔ,hcost⟩ := cost (Module.finrank ℚ F) u v M (D+1) A B
  refine ⟨2*R^v,Δ,by positivity,hΔ,?_⟩
  filter_upwards [hg 0 0 le_rfl le_rfl,hcost] with t h ht
  have hh : 0 < height t := exp_pos _
  have h1 : 1 ≤ height t ^ u := one_le_pow₀ (one_le_exp (by positivity))
  let L := ⌈D * height t ^ u⌉₊
  let U := ⌈height t ^ u⌉₊
  have hu : (U:ℝ) ≤ 2 * height t ^ u := by
    simpa only [one_mul,one_add_one_eq_two] using ceil_le h1 (show (0:ℝ) ≤ 1 by norm_num)
  have hb := conjugate hh h.1
  refine ⟨L,U,Nat.ceil_pos.mpr (by positivity),Nat.le_ceil _,
    fun x i => coordinates hb x i,fun x y σ => difference hb x y σ,?_⟩
  rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank]
  exact ht L U (ceil_le h1 hD) hu

end ProductWindow
#print axioms ProductWindow.conjugate
#print axioms ProductWindow.product
#print axioms ProductWindow.coordinates
#print axioms ProductWindow.difference
#print axioms ProductWindow.ceil_le
#print axioms ProductWindow.cost
#print axioms ProductWindow.uniform
