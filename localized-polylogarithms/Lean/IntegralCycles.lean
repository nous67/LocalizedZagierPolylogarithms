import Mathlib

/-!
# Integral representatives from the supported rational rank equality

This extends the basis and localization arguments of WeightFive.Zagier and
WeightFive.Integral to a spanning additive map from an arbitrary abelian
group. No finite generation or torsion-freeness of that group is needed.
-/
noncomputable section
open Module
open scoped TensorProduct
namespace IntegralCycles

variable {E U V W G Y I : Type*}
  [AddCommGroup E] [Module ℚ E] [AddCommGroup U] [Module ℚ U]
  [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup G] [AddCommGroup Y]

def Separates (d : U →ₗ[ℚ] V) (p : (ℝ ⊗[ℚ] U) →ₗ[ℝ] W) : Prop :=
  ∀ u, d.baseChange ℝ u = 0 → p u = 0 → u = 0

theorem real_ker (S : E →ₗ[ℚ] U) :
    LinearMap.ker (S.baseChange ℝ) =
      LinearMap.range ((LinearMap.ker S).subtype.baseChange ℝ) := by
  apply SetLike.ext
  intro x
  exact Module.Flat.lTensor_exact ℝ (LinearMap.exact_subtype_ker_map S) x

theorem primitive_bound [FiniteDimensional ℝ W]
    (d : U →ₗ[ℚ] V) (p : (ℝ ⊗[ℚ] U) →ₗ[ℝ] W) (hp : Separates d p) :
    FiniteDimensional ℚ (LinearMap.ker d) ∧
      finrank ℚ (LinearMap.ker d) ≤ finrank ℝ W := by
  let j := (LinearMap.ker d).subtype.baseChange ℝ
  have hj : Function.Injective j :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := ℝ)
      (LinearMap.ker d).subtype (fun _ _ h => Subtype.ext h)
  have hz : ∀ x, d.baseChange ℝ (j x) = 0 := by
    intro x
    change j x ∈ LinearMap.ker (d.baseChange ℝ)
    rw [real_ker]
    exact ⟨x, rfl⟩
  have hi : Function.Injective (p.comp j) := by
    intro x y hxy
    apply hj
    apply sub_eq_zero.mp
    apply hp
    · rw [map_sub, hz, hz, sub_self]
    · rw [map_sub]
      exact sub_eq_zero.mpr hxy
  haveI := FiniteDimensional.of_injective (p.comp j) hi
  let B := Module.Free.chooseBasis ℚ (LinearMap.ker d)
  haveI := Module.Finite.finite_basis (B.baseChange ℝ)
  refine ⟨Module.Finite.of_basis B, ?_⟩
  have h := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_baseChange] at h
  exact h

/-- Every rational vector has a nonzero integral multiple in the image. -/
theorem clear_coordinates (L : G →+ E) (hs : Submodule.span ℚ (Set.range L) = ⊤) (c:E) :
    ∃ (m : ℤ) (z : G), m ≠ 0 ∧ L z = m • c := by
  have hm : c ∈ Submodule.span ℚ (Set.range L) := by rw [hs]; trivial
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z,rfl⟩ := hx
    exact ⟨1,z,one_ne_zero,(one_smul ℤ _).symm⟩
  | zero => exact ⟨1,0,one_ne_zero,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨m,z,hm,hz⟩ := hx
    obtain ⟨n,w,hn,hw⟩ := hy
    refine ⟨m*n,n • z + m • w,mul_ne_zero hm hn, ?_⟩
    rw [map_add,map_zsmul,map_zsmul,hz,hw,← mul_smul,← mul_smul,smul_add,mul_comm n m]
  | smul r x _ hx =>
    obtain ⟨m,z,hm,hz⟩ := hx
    refine ⟨m * (r.den : ℤ), r.num • z, mul_ne_zero hm (by exact_mod_cast r.den_ne_zero), ?_⟩
    have he : (r.den:ℚ) * r = (r.num:ℚ) := by
        rw [mul_comm]
        exact (eq_div_iff (by exact_mod_cast r.den_ne_zero : (r.den:ℚ) ≠ 0)).mp (Rat.num_div_den r).symm
    rw [map_zsmul,hz,← mul_smul,mul_comm r.num m,mul_smul m r.num x,mul_smul m (r.den : ℤ)]
    congr 1
    rw [← Int.cast_smul_eq_zsmul ℚ r.num x, ← Int.cast_smul_eq_zsmul ℚ (r.den:ℤ),← mul_smul,Int.cast_natCast,he]

/-- Compatibility with rationalization is required only in the direction
used here. No uniform exponent on the torsion subgroup is assumed. -/
theorem clear_cycle (L : G →+ E) (hs : Submodule.span ℚ (Set.range L) = ⊤) (S : E →ₗ[ℚ] U) (d : U →ₗ[ℚ] V)
    (δ : G →+ Y)
    (hδ : ∀ z, d (S (L z)) = 0 → (1 : ℚ) ⊗ₜ[ℤ] δ z = 0)
    (c : E) (hc : d (S c) = 0) :
    ∃ (n : ℤ) (z : G), 0 < n ∧ δ z = 0 ∧ L z = n • c := by
  obtain ⟨m, z, hm, hz⟩ := clear_coordinates L hs c
  have hq := hδ z (by rw [hz, map_zsmul, map_zsmul, hc, smul_zero])
  obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ Y 1) (m := δ z)).mp hq
  change (t : ℤ) • δ z = 0 at ht
  let r := (t : ℤ) * m
  have hr : r ≠ 0 := mul_ne_zero (nonZeroDivisors.coe_ne_zero t) hm
  refine ⟨r ^ 2, r • ((t : ℤ) • z), sq_pos_of_ne_zero hr, ?_, ?_⟩
  · rw [map_zsmul, map_zsmul, ht, smul_zero]
  · rw [map_zsmul, map_zsmul, hz, pow_two, mul_smul r r]
    exact congrArg (fun x : E => r • x) (mul_smul (t : ℤ) m c).symm

variable [Fintype I] [DecidableEq I]

/-- Evaluate a basis determinant after scaling the columns separately. -/
theorem det_scaled (b : Basis I ℝ W) (w : I → W) (s : I → ℝ) :
    b.det (fun i => s i • w i) = (∏ i, s i) * b.det w :=
  b.det.toMultilinearMap.map_smul_univ s w

/-- The period is injective on the real extension of the primitive space.
The common basis index makes its image all of the target, including when
the index is empty. -/
theorem period_det_ne_zero (d : U →ₗ[ℚ] V) (p : (ℝ ⊗[ℚ] U) →ₗ[ℝ] W)
    (hp : Separates d p) (B : Basis I ℚ (LinearMap.ker d)) (b : Basis I ℝ W) :
    b.det (fun i => p ((1 : ℝ) ⊗ₜ[ℚ] (B i : U))) ≠ 0 := by
  let j := (LinearMap.ker d).subtype.baseChange ℝ
  have hj : Function.Injective j :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := ℝ)
      (LinearMap.ker d).subtype (fun _ _ h => Subtype.ext h)
  have hk : LinearMap.ker (p.comp j) = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    change x = 0
    apply hj
    rw [map_zero]
    apply hp
    · change j x ∈ LinearMap.ker (d.baseChange ℝ)
      rw [real_ker]
      exact ⟨x, rfl⟩
    · exact hx
  have hi := (B.baseChange ℝ).linearIndependent.map' (p.comp j) hk
  haveI := Module.Finite.of_basis b
  have hs := hi.span_eq_top_of_card_eq_finrank' (finrank_eq_card_basis b).symm
  have h := ((b.is_basis_iff_det).mp ⟨hi, hs⟩).ne_zero
  simpa only [Function.comp_def, Basis.baseChange_apply, LinearMap.comp_apply, j,
    LinearMap.baseChange_tmul, Submodule.subtype_apply] using h

/-- Integral representatives of the rational basis obtained in
`rational_basis`. The matrix has one column for each cycle
and its entries are the period coordinates in `b`. -/
theorem integral_cycles (L : G →+ E) (hs : Submodule.span ℚ (Set.range L) = ⊤) (S : E →ₗ[ℚ] U) (d : U →ₗ[ℚ] V)
    (p : (ℝ ⊗[ℚ] U) →ₗ[ℝ] W) (hp : Separates d p)
    (B : Basis I ℚ (LinearMap.ker d)) (b : Basis I ℝ W)
    (c : I → E) (hc : ∀ i, S (c i) = (B i : U))
    (δ : G →+ Y)
    (hδ : ∀ z, d (S (L z)) = 0 → (1 : ℚ) ⊗ₜ[ℤ] δ z = 0) :
    ∃ (z : I → G) (n : I → ℤ),
      (∀ i, 0 < n i ∧ δ (z i) = 0 ∧ L (z i) = n i • c i ∧
        d (S (L (z i))) = 0 ∧
        S (L (z i)) = n i • (B i : U)) ∧
      b.det (fun i => p ((1 : ℝ) ⊗ₜ[ℚ] S (L (z i)))) ≠ 0 := by
  have hcycle : ∀ i, d (S (c i)) = 0 := by
    intro i
    rw [hc]
    exact (B i).property
  choose n z hz using fun i => clear_cycle L hs S d δ hδ (c i) (hcycle i)
  have him : ∀ i, S (L (z i)) = n i • (B i : U) := by
    intro i
    rw [(hz i).2.2, map_zsmul, hc]
  refine ⟨z, n, fun i => ⟨(hz i).1, (hz i).2.1, (hz i).2.2, ?_, him i⟩, ?_⟩
  · rw [(hz i).2.2, map_zsmul, map_zsmul, hcycle, smul_zero]
  · let w := fun i => p ((1 : ℝ) ⊗ₜ[ℚ] (B i : U))
    have hscale : (fun i => p ((1 : ℝ) ⊗ₜ[ℚ] S (L (z i)))) =
        fun i => (n i : ℝ) • w i := by
      funext i
      rw [him, Int.cast_smul_eq_zsmul, ← map_zsmul]
      exact congrArg p (map_zsmul (TensorProduct.mk ℚ ℝ U 1) (n i) (B i : U))
    rw [hscale, det_scaled]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr ?_) (period_det_ne_zero d p hp B b)
    intro i _
    exact_mod_cast (hz i).1.ne'


/-- Equality of the supported rank and target dimension gives a rational
basis lifted to the specified source, with nonzero period determinant. -/
theorem rational_basis (S : E →ₗ[ℚ] U) (d : U →ₗ[ℚ] V)
    (p : (ℝ ⊗[ℚ] U) →ₗ[ℝ] W) (hp : Separates d p)
    (b : Basis I ℝ W)
    (hrank : finrank ℚ ↥(LinearMap.ker d ⊓ LinearMap.range S) = finrank ℝ W) :
    ∃ (B : Basis I ℚ (LinearMap.ker d)) (c : I → E),
      (∀ i, S (c i) = (B i : U)) ∧ b.det (fun i => p ((1 : ℝ) ⊗ₜ[ℚ] S (c i))) ≠ 0 := by
  haveI := Module.Finite.of_basis b
  obtain ⟨hfin,hbound⟩ := primitive_bound d p hp
  letI := hfin
  have hA : LinearMap.ker d ⊓ LinearMap.range S = LinearMap.ker d := by
    apply Submodule.eq_of_le_of_finrank_le inf_le_left
    exact hbound.trans hrank.ge
  rw [hA] at hrank
  let B := Module.finBasisOfFinrankEq ℚ (LinearMap.ker d) hrank
  let σ : I ≃ Fin (finrank ℝ W) := Fintype.equivFinOfCardEq (finrank_eq_card_basis b).symm
  have hrep : ∀ i, ∃ a : E, S a = ((B.reindex σ.symm) i : U) := by
    intro i
    have hm : ((B.reindex σ.symm) i : U) ∈ LinearMap.ker d ⊓ LinearMap.range S := by
      rw [hA]; exact ((B.reindex σ.symm) i).property
    exact hm.2
  choose c hc using hrep
  refine ⟨B.reindex σ.symm,c,hc, ?_⟩
  simp_rw [hc]
  exact period_det_ne_zero d p hp (B.reindex σ.symm) b

/-- Integral representatives with a nonzero determinant, including the empty case. -/
theorem of_rank (L : G →+ E) (hs : Submodule.span ℚ (Set.range L) = ⊤)
    (S : E →ₗ[ℚ] U) (d : U →ₗ[ℚ] V)
    (p : (ℝ ⊗[ℚ] U) →ₗ[ℝ] W) (hp : Separates d p)
    (b : Basis I ℝ W)
    (hrank : finrank ℚ ↥(LinearMap.ker d ⊓ LinearMap.range S) = finrank ℝ W)
    (δ : G →+ Y)
    (hδ : ∀ z, d (S (L z)) = 0 → (1 : ℚ) ⊗ₜ[ℤ] δ z = 0) :
    ∃ (B : Basis I ℚ (LinearMap.ker d)) (z : I → G) (n : I → ℤ),
      (∀ i, 0 < n i ∧ δ (z i) = 0 ∧ d (S (L (z i))) = 0 ∧ S (L (z i)) = n i • (B i : U)) ∧
      b.det (fun i => p ((1 : ℝ) ⊗ₜ[ℚ] S (L (z i)))) ≠ 0 := by
  obtain ⟨B,c,hc,_⟩ := rational_basis S d p hp b hrank
  obtain ⟨z,n,hz,hdet⟩ := integral_cycles L hs S d p hp B b c hc δ hδ
  exact ⟨B,z,n,fun i => ⟨(hz i).1,(hz i).2.1,(hz i).2.2.2⟩,hdet⟩

/-- The integral representatives give an actual basis of the real target. -/
theorem of_rank_basis (L : G →+ E) (hs : Submodule.span ℚ (Set.range L) = ⊤)
    (S : E →ₗ[ℚ] U) (d : U →ₗ[ℚ] V)
    (p : (ℝ ⊗[ℚ] U) →ₗ[ℝ] W) (hp : Separates d p)
    (b : Basis I ℝ W)
    (hrank : finrank ℚ ↥(LinearMap.ker d ⊓ LinearMap.range S) = finrank ℝ W)
    (δ : G →+ Y)
    (hδ : ∀ z, d (S (L z)) = 0 → (1 : ℚ) ⊗ₜ[ℤ] δ z = 0) :
    ∃ (B : Basis I ℚ (LinearMap.ker d)) (z : I → G) (n : I → ℤ),
      (∀ i, 0 < n i ∧ δ (z i) = 0 ∧ d (S (L (z i))) = 0 ∧ S (L (z i)) = n i • (B i : U)) ∧
      ∃ C : Basis I ℝ W, ∀ i, C i = p ((1 : ℝ) ⊗ₜ[ℚ] S (L (z i))) := by
  obtain ⟨B,z,n,hz,hdet⟩ := of_rank L hs S d p hp b hrank δ hδ
  have hb := (b.is_basis_iff_det).mpr (isUnit_iff_ne_zero.mpr hdet)
  exact ⟨B,z,n,hz,Basis.mk hb.1 hb.2.ge,fun i => by simp⟩

section Comparison

variable {K : Type*} [AddCommGroup K] [Module ℚ K]

/-- Extension of scalars commutes with the determinant of the coordinate matrix. -/
theorem det_base_change (k : Basis I ℚ K) (x : I → K) :
    (k.baseChange ℝ).det (fun i => (1 : ℝ) ⊗ₜ[ℚ] x i) = (k.det x : ℝ) := by
  rw [Basis.det_apply, Basis.det_apply]
  change _ = (Rat.castHom ℝ) (k.toMatrix x).det
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  ext i j
  simp only [Basis.toMatrix_apply, Basis.baseChange_repr_tmul, Rat.smul_one_eq_cast]
  rfl

/-- Rational change of columns in a real regulator, with no independence
assumption on the new columns. -/
theorem regulator_change (k : Basis I ℚ K) (b : Basis I ℝ W)
    (r : (ℝ ⊗[ℚ] K) →ₗ[ℝ] W) (x : I → K) :
    b.det (fun i => r ((1 : ℝ) ⊗ₜ[ℚ] x i)) =
      (k.det x : ℝ) * b.det (fun i => r ((1 : ℝ) ⊗ₜ[ℚ] k i)) := by
  let F := b.det.compLinearMap r
  have h := congrArg (fun G : (ℝ ⊗[ℚ] K) [⋀^I]→ₗ[ℝ] ℝ =>
    G (fun i => (1 : ℝ) ⊗ₜ[ℚ] x i)) (F.eq_smul_basis_det (k.baseChange ℝ))
  change b.det (fun i => r ((1 : ℝ) ⊗ₜ[ℚ] x i)) =
    b.det (fun i => r (k.baseChange ℝ i)) *
      (k.baseChange ℝ).det (fun i => (1 : ℝ) ⊗ₜ[ℚ] x i) at h
  simp_rw [Basis.baseChange_apply, det_base_change] at h
  exact h.trans (mul_comm _ _)

/-- The comparison with the given regulator proves that the new
K-classes are a basis. The rational factor absorbs the determinant of
this basis change as well as one factor of c for every column. -/
theorem compare_borel (k : Basis I ℚ K) (b : Basis I ℝ W)
    (r : (ℝ ⊗[ℚ] K) →ₗ[ℝ] W) (x : I → K) (w : I → W)
    (c : ℚ) (hc : c ≠ 0)
    (hreg : ∀ i, r ((1 : ℝ) ⊗ₜ[ℚ] x i) = (c : ℝ) • w i)
    (hd : b.det w ≠ 0) (value scale : ℝ)
    (hborel : ∃ a : ℚ, a ≠ 0 ∧ value =
      (a : ℝ) * scale * b.det (fun i => r ((1 : ℝ) ⊗ₜ[ℚ] k i))) :
    (∃ B : Basis I ℚ K, ∀ i, B i = x i) ∧
      ∃ q : ℚ, q ≠ 0 ∧ value = (q : ℝ) * scale * b.det w := by
  let D := k.det x
  let R := b.det (fun i => r ((1 : ℝ) ⊗ₜ[ℚ] k i))
  have h : (c : ℝ) ^ Fintype.card I * b.det w = (D : ℝ) * R := by
    have hr := regulator_change k b r x
    simp_rw [hreg] at hr
    rw [det_scaled b w (fun _ => (c : ℝ)), Finset.prod_const, Finset.card_univ] at hr
    exact hr
  have hDR : (D : ℝ) ≠ 0 := by
    intro he
    rw [he, zero_mul] at h
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hc : (c : ℝ) ≠ 0)) hd h
  have hD : D ≠ 0 := by exact_mod_cast hDR
  have hx := (k.is_basis_iff_det (v := x)).mpr (isUnit_iff_ne_zero.mpr hD)
  refine ⟨⟨Basis.mk hx.1 hx.2.ge, fun i => by simp⟩, ?_⟩
  obtain ⟨a, ha, hv⟩ := hborel
  refine ⟨a * c ^ Fintype.card I / D,
    div_ne_zero (mul_ne_zero ha (pow_ne_zero _ hc)) hD, ?_⟩
  calc
    value = (a : ℝ) * scale * R := hv
    _ = (a : ℝ) * scale * ((c : ℝ) ^ Fintype.card I * b.det w / (D : ℝ)) := by
      rw [h, mul_div_cancel_left₀ _ hDR]
    _ = _ := by push_cast; ring

end Comparison

#print axioms compare_borel
#print axioms of_rank_basis
#print axioms rational_basis
#print axioms clear_cycle
#print axioms of_rank

end IntegralCycles

