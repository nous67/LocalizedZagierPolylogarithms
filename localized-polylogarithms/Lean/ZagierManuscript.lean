import GoncharovZagierInputs

/-!
# Checking all clauses of Theorem 1.1 on the same witnesses

The target of Ψ is the target supplied by the input diagram. The theorem
does not identify this abstract rational space with Quillen K-theory.
It proves that every localized family of integral cycles with nonzero
classical determinant maps to a basis there. In particular the same
cycles witness the rank, basis and special-value assertions.
-/
noncomputable section
open scoped Classical TensorProduct
open Module NumberField PeriodCriterion ZagierIntegral ZagierReference
namespace BBDR
set_option maxHeartbeats 6300000
set_option synthInstance.maxHeartbeats 470000
set_option synthInstance.maxSize 910
set_option maxRecDepth 4100

variable (F : Type) [Field F] [NumberField F] (i : ℕ) (R : Input F i) (η : ℝ)

/-- The target and the map are fixed before any basis cycles are chosen. -/
def Manuscript : Prop :=
    finrank ℚ (ℚ ⊗[ℤ] ↥R.ψ.range) = Fintype.card (Place F (i+2)) ∧
    ∃ w : Place F (i+2) → Cycle F i,
      (∀ j x, x ∈ (w j).val.support → region F η x.val) ∧
      (∃ b : Basis (Place F (i+2)) ℚ R.K, ∀ j, b j = R.ψ (mk F i (w j))) ∧
      (basis F i).det (fun j => classicalColumn F i (w j).val) ≠ 0 ∧
      ∃ q : ℚ, q ≠ 0 ∧ dedekindZeta F (↑(i+2:ℕ)) =
        (((q:ℝ) * scale F (i+2) * (basis F i).det
          (fun j => classicalColumn F i (w j).val) : ℝ) : ℂ)

theorem basis_and_rank (w : Place F (i+2) → Cycle F i)
    (hl : ∀ j x, x ∈ (w j).val.support → region F η x.val)
    (hd : (basis F i).det (fun j => classicalColumn F i (w j).val) ≠ 0) :
    (∃ b : Basis (Place F (i+2)) ℚ R.K, ∀ j, b j = R.ψ (mk F i (w j))) ∧
    finrank ℚ (ℚ ⊗[ℤ] ↥R.ψ.range) = Fintype.card (Place F (i+2)) := by
  let T := (R.diagram F i).comparison F i
  have hs : (basis F i).det (fun j => sumPeriods F (globalValues F) i (w j).val) ≠ 0 := by
    rwa [funext (fun j => classical_eq F (globalValues F) i (global_agrees F i η) _ (hl j))]
  obtain ⟨b,hb⟩ := basis_of_periods F (globalValues F) i (T.ref F (globalValues F) i)
    (fun j => (w j).val) (fun j => (w j).property) hs
  have he (j : Place F (i+2)) : b j = R.ψ (mk F i (w j)) := by
    refine (hb j).trans ((T.ref_lift F (globalValues F) i _ _).trans ?_)
    exact congrArg R.ψ ((equiv F i).symm_apply_apply (mk F i (w j)))
  refine ⟨⟨b,he⟩,?_⟩
  have span : Submodule.span ℚ (Set.range R.ψ.range.subtype) = ⊤ := by
    apply top_unique
    have htop : Submodule.span ℚ (Set.range (fun j => (b j : R.K))) = ⊤ := b.span_eq
    rw [← htop]
    apply Submodule.span_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨⟨b j,mk F i (w j),(he j).symm⟩,rfl⟩
  let e := Zagier.rationalEquiv R.ψ.range.subtype (fun _ _ h => Subtype.ext h) span
  exact e.finrank_eq.trans (finrank_eq_card_basis R.k)

theorem manuscript_of_columns (w : Place F (i+2) → FormalZ F)
    (hw : ∀ j, sumBoundary F (globalValues F) i (w j) = 0)
    (hl : ∀ j x, x ∈ (w j).support → region F η x.val)
    (hd : (basis F i).det (fun j => classicalColumn F i (w j)) ≠ 0)
    (hz : ∃ q : ℚ, q ≠ 0 ∧ dedekindZeta F (↑(i+2:ℕ)) =
      (((q:ℝ) * scale F (i+2) * (basis F i).det
        (fun j => classicalColumn F i (w j)) : ℝ) : ℂ)) :
    Manuscript F i R η := by
  let z : Place F (i+2) → Cycle F i := fun j => ⟨w j,hw j⟩
  obtain ⟨hb,hr⟩ := basis_and_rank F i R η z hl hd
  exact ⟨hr,z,hl,hb,hd,hz⟩

theorem manuscript (hη : 0 < η) (lower : ∀ j, j < i → Nonempty (Input F j))
    (hv : R.volume F i) : Manuscript F i R η := by
  obtain ⟨w,hw,hl,_,_,hd,hz⟩ := determinant F i R lower hη hv
  exact manuscript_of_columns F i R η w hw hl hd hz

open GoncharovCut.Presentation.Spec in
theorem both_from_tests (hη : 0 < η) (hg : GlobalTest F i) (hb : PrimitiveBound F i)
    (hv : VolumeLaw F i) :
    Claim F i η ∧ Manuscript F i R η := by
  obtain ⟨hc,w,hw,hl,hd,hz⟩ := joint_from_tests F i hη hg hb hv
  exact ⟨hc,manuscript_of_columns F i R η w hw hl hd hz⟩

end BBDR
#print axioms BBDR.basis_and_rank
#print axioms BBDR.manuscript_of_columns
#print axioms BBDR.manuscript
#print axioms BBDR.both_from_tests
