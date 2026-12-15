import ZagierLiterature

/-!
# Reconstructing all embedding coordinates from selected places

The usual parity law gives a two-sided inverse on the subspace of vectors
satisfying that law. This does not require any rank statement.
-/
noncomputable section
open NumberField PeriodCriterion ZagierIntegral
open scoped Classical
namespace BBDR

variable (F : Type) [Field F] (i : ℕ)

/-- Put zero in the unselected real coordinates at even weight. -/
def placeCoord (v : InfinitePlace F) : Reg F i →ₗ[ℝ] ℝ :=
  if h : Even (i+2) → v.IsComplex then
    LinearMap.proj (R := ℝ) (φ := fun _ : Place F (i+2) => ℝ) ⟨v,h⟩
  else 0

/-- Read the chosen representative with the required conjugation sign. -/
def extendPlaces : Reg F i →ₗ[ℝ] All F :=
  LinearMap.pi (fun φ : F →+* ℂ =>
    (if (InfinitePlace.mk φ).embedding = φ then (1 : ℝ) else (-1:ℝ)^((i+2)+1)) •
      placeCoord F i (InfinitePlace.mk φ))

theorem project_extend (x : Reg F i) : project F i (extendPlaces F i x) = x := by
  funext p
  change extendPlaces F i x p.val.embedding = _
  simp only [extendPlaces,LinearMap.pi_apply,InfinitePlace.mk_embedding,if_true,
    one_smul,placeCoord,dif_pos p.property]
  rfl

theorem extend_parity (x : Reg F i) : Parity F i (extendPlaces F i x) := by
  intro φ
  simp only [extendPlaces,LinearMap.pi_apply,InfinitePlace.mk_conjugate_eq,
    LinearMap.smul_apply,smul_eq_mul]
  rcases Nat.even_or_odd (i+2) with h | h
  · rw [pow_succ,h.neg_one_pow,one_mul]
    by_cases hc : ComplexEmbedding.conjugate φ = φ
    · have hr := InfinitePlace.isReal_mk_iff.mpr (ComplexEmbedding.isReal_iff.mpr hc)
      have hn : ¬(Even (i+2) → (InfinitePlace.mk φ).IsComplex) :=
        fun g => InfinitePlace.not_isComplex_iff_isReal.mpr hr (g h)
      simp [placeCoord,dif_neg hn]
    · rcases InfinitePlace.embedding_mk_eq φ with hp | hp
      · rw [if_neg (fun h' => hc (h'.symm.trans hp)),if_pos hp]
        ring
      · rw [if_pos hp,if_neg (fun h' => hc (hp.symm.trans h'))]
        ring
  · simp [pow_succ,h.neg_one_pow]

theorem extend_project (y : All F) (hy : Parity F i y) :
    extendPlaces F i (project F i y) = y := by
  apply sub_eq_zero.mp
  apply project_zero F i
  · intro φ
    rw [Pi.sub_apply,Pi.sub_apply,extend_parity F i _ φ,hy φ,mul_sub]
  · rw [map_sub,project_extend,sub_self]

theorem extend_periods (z : FormalZ F) :
    extendPlaces F i (sumPeriods F (globalValues F) i z) = allPeriods F i z := by
  rw [← project_periods,extend_project F i _ (period_parity F i z)]

theorem extend_injective : Function.Injective (extendPlaces F i) :=
  Function.LeftInverse.injective (project_extend F i)

end BBDR
#print axioms BBDR.project_extend
#print axioms BBDR.extend_parity
#print axioms BBDR.extend_project
#print axioms BBDR.extend_periods
#print axioms BBDR.extend_injective
