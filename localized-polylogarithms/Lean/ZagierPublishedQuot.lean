import ZagierPublishedSeries

/-!
# The common-kernel construction in Section 4

Here all period maps take values on all embeddings and use the continuous
function specified by the projected Bernoulli formula and inversion.
Construct each new symbol group as a quotient of the integral formal sums.
The comparison with the recursive joint image is proved by induction,
including the tensor product with the multiplicative group at every step.
-/
noncomputable section
open scoped Classical TensorProduct ComplexConjugate
open Module NumberField PeriodCriterion ZagierIntegral
namespace BBDR.Published
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 410000
set_option synthInstance.maxSize 950
set_option maxRecDepth 3900


open ZagierLocalization

abbrev Family := ∀ j : ℕ, Continuation (j+2)

variable (F : Type) [Field F] (i : ℕ) (p : Continuation (i+2))

def vector : FormalZ F →+ AllComplex F :=
  (Finsupp.linearCombination ℤ (fun a : Args F => fun σ : F →+* ℂ =>
    p.P (σ a.val))).toAddMonoidHom

theorem vector_eq (z : FormalZ F) : vector F i p z = encode F i (allPeriods F i z) := by
  simp only [vector,allPeriods,LinearMap.toAddMonoidHom_coe,Finsupp.linearCombination_apply,
    Finsupp.sum,map_sum,map_zsmul]
  refine Finset.sum_congr rfl ?_
  intro a _
  apply congrArg (fun v : AllComplex F => z a • v)
  funext σ
  exact continuation_eq p (by omega) ((map_ne_zero σ).mpr a.property.1)
    (fun h => a.property.2 (σ.injective (h.trans (map_one σ).symm)))

theorem vector_chart (z : FormalZ F) :
    vector F i p z = ((coordinates F i).symm (sumPeriods F (globalValues F) i z)).val := by
  rw [coordinates_symm,extend_periods,vector_eq]

theorem vector_zero (z : FormalZ F) :
    vector F i p z = 0 ↔ sumPeriods F (globalValues F) i z = 0 := by
  rw [vector_chart]
  constructor
  · intro h
    apply (coordinates F i).symm.injective
    rw [map_zero]
    exact Subtype.ext h
  · intro h
    rw [h,map_zero]
    rfl

structure Boundary where
  D : Type
  [addD : AddCommGroup D]
  d : FormalZ F →+ D

attribute [instance] Boundary.addD

variable (P : Family)

/-- Defining each boundary using only earlier literal quotients. -/
def table : ℕ → Boundary F
  | 0 => { D := ⋀[ℤ]^2 (Additive Fˣ)
           d := (Finsupp.linearCombination ℤ (fun a : Args F => bot F a.val)).toAddMonoidHom }
  | j+1 =>
    let Y := common (table j).d (vector F j (P j))
    { D := (FormalZ F ⧸ Y) ⊗[ℤ] Additive Fˣ
      d := (Finsupp.linearCombination ℤ (fun a : Args F =>
        Y.mkQ (Finsupp.single a 1) ⊗ₜ[ℤ] logZ F a.val)).toAddMonoidHom }

def rels (j : ℕ) := common (table F P j).d (vector F j (P j))

def Agrees (j : ℕ) : Prop :=
  ∀ z, (table F P j).d z = 0 ↔ sumBoundary F (globalValues F) j z = 0

theorem rels_eq_of (j : ℕ) (h : Agrees F P j) :
    rels F P j = common (sumBoundary F (globalValues F) j)
      (sumPeriods F (globalValues F) j) := by
  apply SetLike.ext
  intro z
  rw [rels,mem_common,mem_common,vector_zero,h z]

def symbolEquivOf (j : ℕ) (h : Agrees F P j) :
    (FormalZ F ⧸ rels F P j) ≃ₗ[ℤ] B F (globalValues F) j :=
  (Submodule.quotEquivOfEq _ _ (rels_eq_of F P j h)).trans (presentation F _ j)

theorem symbolEquivOf_mk (j : ℕ) (h : Agrees F P j) (z : FormalZ F) :
    symbolEquivOf F P j h (Submodule.Quotient.mk z) = realize F (globalValues F) j z := by
  rw [symbolEquivOf,LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,presentation_mk]

theorem boundary_iff (j : ℕ) : Agrees F P j := by
  induction j with
  | zero => intro z; rfl
  | succ j ih =>
    let e := TensorProduct.congr (symbolEquivOf F P j ih) (LinearEquiv.refl ℤ (Additive Fˣ))
    intro u
    have he : e ((table F P (j+1)).d u) = sumBoundary F (globalValues F) (j+1) u := by
      change e (Finsupp.linearCombination ℤ (fun a : Args F =>
          (rels F P j).mkQ (Finsupp.single a 1) ⊗ₜ[ℤ] logZ F a.val) u) =
        Finsupp.linearCombination ℤ (fun a : Args F =>
          s F (globalValues F) j a.val ⊗ₜ[ℤ] logZ F a.val) u
      simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_zsmul,e,
        TensorProduct.congr_tmul,LinearEquiv.refl_apply,Submodule.mkQ_apply,symbolEquivOf_mk,
        realize_single]
    rw [← he,map_eq_zero_iff e e.injective]

def symbolEquiv (j : ℕ) := symbolEquivOf F P j (boundary_iff F P j)

theorem symbolEquiv_mk (j : ℕ) (z : FormalZ F) :
    symbolEquiv F P j (Submodule.Quotient.mk z) = realize F (globalValues F) j z :=
  symbolEquivOf_mk F P j _ z

abbrev NativeCycle (j : ℕ) := ↥(table F P j).d.ker

def nativePeriod (j : ℕ) : NativeCycle F P j →+ AllComplex F :=
  (vector F j (P j)).comp (table F P j).d.ker.subtype

abbrev NativeQuot (j : ℕ) := NativeCycle F P j ⧸ (nativePeriod F P j).ker

def nativeMk (j : ℕ) : NativeCycle F P j →+ NativeQuot F P j :=
  QuotientAddGroup.mk' (nativePeriod F P j).ker

def cycleEquiv (j : ℕ) : Cycle F j ≃+ NativeCycle F P j where
  toFun z := ⟨z.val,(boundary_iff F P j z.val).mpr z.property⟩
  invFun z := ⟨z.val,(boundary_iff F P j z.val).mp z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def forward (j : ℕ) : Cycle F j →+ NativeQuot F P j :=
  (nativeMk F P j).comp (cycleEquiv F P j).toAddMonoidHom

theorem forward_surj (j : ℕ) : Function.Surjective (forward F P j) :=
  (QuotientAddGroup.mk'_surjective _).comp (cycleEquiv F P j).surjective

theorem ker_forward (j : ℕ) : zeroPeriods F j = (forward F P j).ker := by
  apply SetLike.ext
  intro z
  rw [mem_zeroPeriods,AddMonoidHom.mem_ker]
  have h : nativeMk F P j (cycleEquiv F P j z) = 0 ↔
      cycleEquiv F P j z ∈ (nativePeriod F P j).ker := QuotientAddGroup.eq_zero_iff _
  exact (vector_zero F j (P j) z.val).symm.trans h.symm

/-- The comparison is integral and takes the class of every cycle
to the class of the very same finitely supported sum. -/
def quotientEquiv (j : ℕ) : Quot F j ≃+ NativeQuot F P j :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_forward F P j)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (forward F P j) (forward_surj F P j))

theorem quotientEquiv_mk (j : ℕ) (z : Cycle F j) :
    quotientEquiv F P j (mk F j z) = nativeMk F P j (cycleEquiv F P j z) := rfl

end BBDR.Published
#print axioms BBDR.Published.vector_chart
#print axioms BBDR.Published.vector_zero
#print axioms BBDR.Published.boundary_iff
#print axioms BBDR.Published.symbolEquiv_mk
#print axioms BBDR.Published.cycleEquiv
#print axioms BBDR.Published.quotientEquiv
#print axioms BBDR.Published.quotientEquiv_mk
