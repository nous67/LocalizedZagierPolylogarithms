import ZagierPrequotient

noncomputable section
namespace ZagierPrequotient

/-- With log|a| and -log|1-a| as the two logarithmic evaluations, the
half-symbol is not a cycle for the unmodified tower. Compare with
ZagierFlatCheck.half_primitive for the exterior boundary. -/
theorem half_distinction (T : Tower ℚ) (l : T.V →ₗ[ℚ] ℝ) (P : T.M 0 →ₗ[ℚ] ℝ)
    (hl : l (T.p (1/2)) = Real.log |(1/2:ℝ)|)
    (hp : P (T.symbol 0 (1/2)) = -Real.log |(1-1/2:ℝ)|) :
    ¬ T.Cycle 1 (Finsupp.single (1/2) 1) := by
  refine T.excluded l P _ ?_ ?_
  · rw [hl]
    exact (Real.log_neg (by norm_num) (by norm_num)).ne
  rw [hp,neg_ne_zero]
  exact (Real.log_neg (by norm_num) (by norm_num)).ne

end ZagierPrequotient
#print axioms ZagierPrequotient.half_distinction
