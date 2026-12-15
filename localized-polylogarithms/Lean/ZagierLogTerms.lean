import ZagierPrimitiveQuotient

/-!
# Vanishing of lower-weight logarithmic terms on integral cycles

A lower period multiplied by the corresponding positive power of a real
logarithm factors through the integral boundary. The successive tensor
contractions use just the one chosen embedding. For equal-parity weights
the place at the top weight also indexes the lower period.
-/

noncomputable section
open NumberField PeriodCriterion ZagierIntegral ZagierReference
open scoped TensorProduct
namespace BBDR
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 3600

variable (F : Type) [Field F]

/-- The ordinary absolute-value logarithm, without complex multiplicity. -/
def archLog (σ : InfinitePlace F) : Additive Fˣ →+ ℝ where
  toFun x := Real.log ‖σ.embedding x.toMul.val‖
  map_zero' := by change Real.log ‖σ.embedding 1‖ = 0; simp
  map_add' x y := by
    change Real.log ‖σ.embedding (x.toMul.val * y.toMul.val)‖ = _
    rw [map_mul,norm_mul,Real.log_mul]
    · exact norm_ne_zero_iff.mpr ((map_ne_zero _).mpr x.toMul.ne_zero)
    · exact norm_ne_zero_iff.mpr ((map_ne_zero _).mpr y.toMul.ne_zero)

theorem archLog_apply (σ : InfinitePlace F) (x : F) (hx : x ≠ 0) :
    archLog F σ (logZ F x) = Real.log ‖σ.embedding x‖ := by
  rw [logZ,DirectSymbol.logValue,dif_pos hx]
  rfl

private def appendLog {A : Type} [AddCommGroup A] (σ : InfinitePlace F) (f : A →+ ℝ) :
    A ⊗[ℤ] Additive Fˣ →+ ℝ :=
  ((TensorProduct.lift (LinearMap.mul ℤ ℝ)).comp
    (TensorProduct.map f.toIntLinearMap (archLog F σ).toIntLinearMap)).toAddMonoidHom

private theorem appendLog_tmul {A : Type} [AddCommGroup A] (σ : InfinitePlace F)
    (f : A →+ ℝ) (b : A) (x : Additive Fˣ) :
    appendLog F σ f (b ⊗ₜ[ℤ] x) = f b * archLog F σ x := rfl

private theorem logTerms_symbol (j : ℕ) (σ : Place F (j+2)) (i : ℕ) (hi : j ≤ i) :
    ∃ f : B F (globalValues F) i →+ ℝ, ∀ a : Args F,
      f (s F (globalValues F) i a.val) =
        globalPeriod (j+2) (σ.val.embedding a.val) * Real.log ‖σ.val.embedding a.val‖ ^ (i-j) := by
  induction i, hi using Nat.le_induction with
  | base =>
    refine ⟨AddMonoidHom.mk' (fun b => π F (globalValues F) j b σ)
      (fun b c => congrFun (map_add (π F (globalValues F) j) b c) σ),?_⟩
    intro a
    change π F (globalValues F) j (s F (globalValues F) j a.val) σ = _
    rw [π_symbol _ _ _ _ a.property,Nat.sub_self,pow_zero,mul_one]
    rfl
  | succ i hi ih =>
    obtain ⟨f,hf⟩ := ih
    refine ⟨(appendLog F σ.val f).comp (δ F (globalValues F) (i+1)),?_⟩
    intro a
    refine (congrArg (appendLog F σ.val f) (δ_succ F (globalValues F) i a.val a.property)).trans ?_
    rw [appendLog_tmul,hf,
      archLog_apply _ _ _ a.property.1,Nat.succ_sub hi,pow_succ,mul_assoc]

/-- An explicit factorization through the underlying integral boundary. -/
theorem logTerms_factor (i j : ℕ) (hj : j < i) (he : Even (i-j)) (p : Place F (i+2)) :
    ∃ g : D F (globalValues F) i →+ ℝ, ∀ a : Args F,
      g (raw F (globalValues F) i a.val) =
        globalPeriod (j+2) (p.val.embedding a.val) * Real.log ‖p.val.embedding a.val‖ ^ (i-j) := by
  cases i with
  | zero => omega
  | succ i =>
    have hji : j ≤ i := by omega
    let q : Place F (j+2) := ⟨p.val,fun h => p.property (by
      have hh := h.add he
      rwa [show j+2+(i+1-j) = i+1+2 by omega] at hh)⟩
    obtain ⟨f,hf⟩ := logTerms_symbol F j q i hji
    refine ⟨appendLog F p.val f,?_⟩
    intro a
    change appendLog F p.val f (s F (globalValues F) i a.val ⊗ₜ[ℤ] logZ F a.val) = _
    rw [appendLog_tmul,hf,archLog_apply _ _ _ a.property.1,Nat.succ_sub hji,pow_succ,mul_assoc]

theorem logTerms_zero (i j : ℕ) (hj : j < i) (he : Even (i-j)) (p : Place F (i+2))
    (z : Cycle F i) :
    (∑ a ∈ z.val.support, z.val a • (globalPeriod (j+2) (p.val.embedding a.val) *
      Real.log ‖p.val.embedding a.val‖ ^ (i-j))) = 0 := by
  obtain ⟨g,hg⟩ := logTerms_factor F i j hj he p
  have hz : sumBoundary F (globalValues F) i z.val = 0 := z.property
  have h := congrArg g hz
  simpa only [sumBoundary,LinearMap.toAddMonoidHom_coe,Finsupp.linearCombination_apply,
    Finsupp.sum,map_sum,map_zsmul,hg,map_zero] using h


/-- The positive logarithmic powers of the appropriate parity. -/
def lowerLogSum (i : ℕ) (c : ℕ → ℝ) (x : ℂ) : ℝ :=
  ∑ k ∈ (Finset.Icc 1 i).filter Even,
    c k * globalPeriod (i+2-k) x * Real.log ‖x‖ ^ k

theorem lowerLogSum_zero (i : ℕ) (c : ℕ → ℝ) (p : Place F (i+2)) (z : Cycle F i) :
    (∑ a ∈ z.val.support, z.val a • lowerLogSum i c (p.val.embedding a.val)) = 0 := by
  simp only [lowerLogSum,zsmul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k hk => ?_
  obtain ⟨hk,he⟩ := Finset.mem_filter.mp hk
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hk
  have h := logTerms_zero F i (i-k) (by omega) (by rwa [show i-(i-k) = k by omega]) p z
  rw [show i-(i-k) = k by omega, show i-k+2 = i+2-k by omega] at h
  refine Eq.trans ?_ ((congrArg (fun x => c k * x) h).trans (mul_zero _))
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [zsmul_eq_mul]; ring

private theorem apply_formal (i : ℕ) (A : FormalZ F →+ Reg F i) (z : FormalZ F)
    (p : Place F (i+2)) :
    A z p = ∑ a ∈ z.support, z a • A (Finsupp.single a 1) p := by
  have he : (∑ a ∈ z.support, z a • Finsupp.single a (1:ℤ)) = z := by
    simpa only [Finsupp.smul_single_one] using
      (show (∑ a ∈ z.support, Finsupp.single a (z a)) = z from Finsupp.sum_single z)
  exact (congrFun (congrArg A he.symm) p).trans (by
    simp only [map_sum,map_zsmul,Finset.sum_apply,Pi.smul_apply])

/-- Adding any such correction to the generator values leaves the cycle
period unchanged. The coefficients need not be rational. -/
theorem logTerms_cycles (i : ℕ) (c : ℕ → ℝ) (A : FormalZ F →+ Reg F i)
    (hA : ∀ a : Args F, ∀ p : Place F (i+2),
      A (Finsupp.single a 1) p = globalPeriod (i+2) (p.val.embedding a.val) +
        lowerLogSum i c (p.val.embedding a.val))
    (z : FormalZ F) (hz : z ∈ Cycles F (globalValues F) i) :
    A z = sumPeriods F (globalValues F) i z := by
  funext p
  have h := lowerLogSum_zero F i c p ⟨z,hz⟩
  rw [apply_formal F i A z p]
  simp only [hA,smul_add,Finset.sum_add_distrib,h,add_zero]
  simp only [sumPeriods,LinearMap.toAddMonoidHom_coe,Finsupp.linearCombination_apply,
    Finsupp.sum,Finset.sum_apply,Pi.smul_apply,globalValues]

/-- Levin's modified single-valued polylogarithm in KRS §7.1.2,
after dividing by its leading coefficient. The input m is the weight. -/
def krsCoeff (m k : ℕ) : ℝ :=
  2 ^ k / ((k+1).factorial : ℝ) *
    ((Nat.choose (2*m-k-3) (m-1) : ℝ) / (Nat.choose (2*m-3) (m-1) : ℝ))

theorem krsCoeff_zero {m : ℕ} (hm : 2 ≤ m) : krsCoeff m 0 = 1 := by
  have hn : (Nat.choose (2*m-3) (m-1) : ℝ) ≠ 0 :=
    by exact_mod_cast (Nat.choose_pos (show m-1 ≤ 2*m-3 by omega)).ne'
  simp [krsCoeff,hn]

theorem krs_cycles (i : ℕ) (A : FormalZ F →+ Reg F i)
    (hA : ∀ a : Args F, ∀ p : Place F (i+2),
      A (Finsupp.single a 1) p = globalPeriod (i+2) (p.val.embedding a.val) +
        lowerLogSum i (krsCoeff (i+2)) (p.val.embedding a.val))
    (z : FormalZ F) (hz : z ∈ Cycles F (globalValues F) i) :
    A z = sumPeriods F (globalValues F) i z :=
  logTerms_cycles F i (krsCoeff (i+2)) A hA z hz

end BBDR
#print axioms BBDR.archLog_apply
#print axioms BBDR.logTerms_factor
#print axioms BBDR.logTerms_zero
#print axioms BBDR.lowerLogSum_zero
#print axioms BBDR.logTerms_cycles
#print axioms BBDR.krsCoeff_zero
#print axioms BBDR.krs_cycles
