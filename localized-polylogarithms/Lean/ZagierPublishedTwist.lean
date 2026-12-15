import ZagierParityExtend

/-!
# The complex regulator target in the conventions of BBDR

At weight n the target of (2.3) lies in the real or imaginary
axis according to the parity of n−1. The choice of coordinate uses
the ordinary real or imaginary part. There is no additional power
of 2π in this chart. A complex vector on all embeddings is specified
uniquely by the retained real coordinates.
-/
noncomputable section
open scoped Classical TensorProduct ComplexConjugate
open Module NumberField PeriodCriterion ZagierIntegral
namespace BBDR.Published
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 410000
set_option synthInstance.maxSize 950
set_option maxRecDepth 3900

variable (n : ℕ)

/-- The ordinary coordinate of an element of ℝ(n−1) inside ℂ. -/
def readAxis : ℂ →ₗ[ℝ] ℝ :=
  if Even n then Complex.imLm else Complex.reLm

theorem readAxis_apply (z : ℂ) : readAxis n z = component n z := by
  by_cases h : Even n <;> simp [readAxis,component,h]

theorem continuous_readAxis : Continuous (readAxis n) := by
  unfold readAxis
  split
  · exact Complex.continuous_im
  · exact Complex.continuous_re

def writeAxis : ℝ →ₗ[ℝ] ℂ :=
  if Even n then Complex.I • Complex.ofRealAm.toLinearMap else Complex.ofRealAm.toLinearMap

theorem writeAxis_apply (x : ℝ) :
    writeAxis n x = if Even n then Complex.I * (x : ℂ) else (x : ℂ) := by
  by_cases h : Even n <;> simp [writeAxis,h]

theorem read_write (x : ℝ) : readAxis n (writeAxis n x) = x := by
  by_cases h : Even n <;> simp [readAxis_apply,component,writeAxis_apply,h]

theorem conj_write (x : ℝ) :
    conj (writeAxis n x) = writeAxis n ((-1:ℝ)^(n+1) * x) := by
  by_cases h : Even n <;> simp [writeAxis_apply,pow_succ,neg_one_pow_eq_ite,h]

theorem read_conj (z : ℂ) :
    readAxis n (conj z) = (-1:ℝ)^(n+1) * readAxis n z := by
  by_cases h : Even n <;> simp [readAxis_apply,component,pow_succ,neg_one_pow_eq_ite,h]

/-- Membership in the real line ℝ(n−1), as a condition on conjugation. -/
def OnLine (z : ℂ) : Prop := conj z = (-1:ℂ)^(n-1) * z

theorem write_onLine (hn : 1 ≤ n) (x : ℝ) : OnLine n (writeAxis n x) := by
  have h : (-1:ℂ)^(n-1) = (-1:ℂ)^(n+1) := by
    rw [show n+1 = n-1+2 by omega,pow_add]
    ring
  unfold OnLine
  rw [conj_write,h,← smul_eq_mul, map_smul]
  simp only [Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]

theorem write_read (hn : 1 ≤ n) (z : ℂ) (hz : OnLine n z) :
    writeAxis n (readAxis n z) = z := by
  have h : (-1:ℂ)^(n-1) = (-1:ℂ)^(n+1) := by
    rw [show n+1 = n-1+2 by omega,pow_add]
    ring
  unfold OnLine at hz
  rw [h,pow_succ,neg_one_pow_eq_ite] at hz
  rw [writeAxis_apply,readAxis_apply,component]
  by_cases he : Even n
  · have hl := congrArg Complex.re hz
    simp [he] at hl
    apply Complex.ext <;> simp [he]; linarith
  · have hl := congrArg Complex.im hz
    simp [he] at hl
    apply Complex.ext <;> simp [he]; linarith

/-- The usual Tate twist inside the complex numbers. -/
theorem onLine_iff_twist (z : ℂ) :
    OnLine n z ↔ ∃ x : ℝ, z = ((2:ℂ) * Real.pi * Complex.I)^(n-1) * x := by
  let c : ℂ := ((2:ℂ) * Real.pi * Complex.I)^(n-1)
  have hc : c ≠ 0 := pow_ne_zero _ (mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  have h : conj c = (-1:ℂ)^(n-1) * c := by
    unfold c
    rw [map_pow,← mul_pow]
    congr 1
    simp [map_ofNat]
  change conj z = (-1:ℂ)^(n-1) * z ↔ ∃ x : ℝ, z = c * x
  constructor
  · intro hz
    have e : conj (z/c) = z/c := by
      rw [map_div₀,hz,h,mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num : (-1:ℂ) ≠ 0))]
    exact ⟨(z/c).re,by rw [Complex.conj_eq_iff_re.mp e,mul_div_cancel₀ _ hc]⟩
  · rintro ⟨x,rfl⟩
    rw [map_mul,h,Complex.conj_ofReal,mul_assoc]

/-- Projection onto ℝ(n−1) along ℝ(n). -/
def projection : ℂ →ₗ[ℝ] ℂ := (writeAxis n).comp (readAxis n)

theorem projection_decomposition (hn : 1 ≤ n) (z : ℂ) :
    OnLine n (projection n z) ∧ OnLine (n+1) (z - projection n z) := by
  refine ⟨write_onLine n hn _,?_⟩
  rw [OnLine, Nat.add_sub_cancel, neg_one_pow_eq_ite]
  by_cases h : Even n <;> apply Complex.ext <;>
    simp [projection,writeAxis_apply,readAxis_apply,component,h]

theorem projection_unique (hn : 1 ≤ n) (z u : ℂ)
    (hu : OnLine n u) (hz : OnLine (n+1) (z-u)) :
    projection n z = u := by
  have hs : readAxis n (z-u) = 0 := by
    rw [← write_read (n+1) (by omega) _ hz]
    by_cases h : Even n <;> simp [writeAxis_apply,readAxis_apply,component,Nat.even_add_one,h]
  rw [map_sub,sub_eq_zero] at hs
  rw [projection,LinearMap.comp_apply,hs,write_read n hn _ hu]

variable (F : Type) [Field F] (i : ℕ)

abbrev AllComplex := (F →+* ℂ) → ℂ

/-- The fixed subspace of the sum of the Tate lines over all embeddings. -/
def target : Submodule ℝ (AllComplex F) where
  carrier := {v | (∀ σ, OnLine (i+2) (v σ)) ∧
    ∀ σ, v (ComplexEmbedding.conjugate σ) = conj (v σ)}
  zero_mem' := by simp [OnLine]
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    constructor
    · intro σ
      rw [OnLine,Pi.add_apply,map_add,hx σ,hy σ,mul_add]
    · intro σ
      rw [Pi.add_apply,hx' σ,hy' σ,Pi.add_apply,map_add]
  smul_mem' := by
    rintro t x ⟨hx,hx'⟩
    constructor
    · intro σ
      rw [OnLine,Pi.smul_apply,Complex.real_smul,map_mul,Complex.conj_ofReal,hx σ,mul_left_comm]
    · intro σ
      rw [Pi.smul_apply,hx' σ,Pi.smul_apply,Complex.real_smul,Complex.real_smul,map_mul,
        Complex.conj_ofReal]

def decode : AllComplex F →ₗ[ℝ] All F :=
  LinearMap.pi fun σ => (readAxis (i+2)).comp (LinearMap.proj σ)

def encode : All F →ₗ[ℝ] AllComplex F :=
  LinearMap.pi fun σ => (writeAxis (i+2)).comp (LinearMap.proj σ)

theorem decode_encode (x : All F) : decode F i (encode F i x) = x := by
  funext σ
  exact read_write (i+2) (x σ)

theorem encode_mem (x : All F) (hx : Parity F i x) :
    encode F i x ∈ target F i := by
  constructor
  · intro σ
    exact write_onLine _ (by omega) (x σ)
  · intro σ
    change writeAxis (i+2) (x (ComplexEmbedding.conjugate σ)) = conj (writeAxis (i+2) (x σ))
    rw [hx,conj_write]

theorem encode_decode (x : target F i) :
    encode F i (decode F i x.val) = x.val := by
  funext σ
  exact write_read (i+2) (by omega) _ (x.property.1 σ)

theorem decode_parity (x : target F i) : Parity F i (decode F i x.val) := by
  intro σ
  change readAxis (i+2) (x.val (ComplexEmbedding.conjugate σ)) =
    (-1:ℝ)^((i+2)+1) * readAxis (i+2) (x.val σ)
  rw [x.property.2,read_conj]

/-- One ordinary coordinate per retained infinite place. -/
def coordinates : ↥(target F i) ≃ₗ[ℝ] Reg F i :=
  LinearEquiv.ofLinear
    ((project F i).comp ((decode F i).comp (target F i).subtype))
    (((encode F i).comp (extendPlaces F i)).codRestrict _
      fun x => encode_mem F i _ (extend_parity F i x))
    (by
      apply LinearMap.ext
      intro x
      change project F i (decode F i (encode F i (extendPlaces F i x))) = x
      rw [decode_encode,project_extend])
    (by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change encode F i (extendPlaces F i (project F i (decode F i x.val))) = x.val
      rw [extend_project F i _ (decode_parity F i x),encode_decode])

theorem coordinates_apply (x : target F i) (σ : Place F (i+2)) :
    coordinates F i x σ = component (i+2) (x.val σ.val.embedding) :=
  readAxis_apply (i+2) (x.val σ.val.embedding)

theorem coordinates_symm (x : Reg F i) :
    ((coordinates F i).symm x).val = encode F i (extendPlaces F i x) := rfl

end BBDR.Published
#print axioms BBDR.Published.onLine_iff_twist
#print axioms BBDR.Published.projection_decomposition
#print axioms BBDR.Published.projection_unique
#print axioms BBDR.Published.read_write
#print axioms BBDR.Published.write_read
#print axioms BBDR.Published.write_onLine
#print axioms BBDR.Published.decode_encode
#print axioms BBDR.Published.encode_mem
#print axioms BBDR.Published.encode_decode
#print axioms BBDR.Published.decode_parity
#print axioms BBDR.Published.coordinates_apply
#print axioms BBDR.Published.coordinates_symm
