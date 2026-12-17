import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.NumberTheory.DirichletCharacter.LFunction.NonpositiveIntegers

/-! Rational special values for integral characters, with no primitivity hypothesis. -/
noncomputable section
namespace ZagierBridge

theorem riemann_rational {n : ℕ} (hn : 1 ≤ n) :
    ∃ q : ℚ, riemannZeta (1 - (n : ℂ)) = q := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  refine ⟨-bernoulli' (k+1) / ((k : ℚ) + 1), ?_⟩
  rw [show (1 : ℂ) - (↑k.succ : ℂ) = -(k : ℂ) by push_cast; ring,
    riemannZeta_neg_nat_eq_bernoulli']
  push_cast
  rfl

theorem character_rational {N n : ℕ} [NeZero N] (χ : DirichletCharacter ℤ N)
    (hn : 1 ≤ n) :
    ∃ q : ℚ, DirichletCharacter.LFunction (χ.ringHomComp (Int.castRingHom ℂ))
      (1 - (n : ℂ)) = q := by
  let ψ : DirichletCharacter ℚ N := χ.ringHomComp (Int.castRingHom ℚ)
  let ι := Algebra.ofId ℚ ℂ
  have he : ψ.ringHomComp (ι : ℚ →+* ℂ) = χ.ringHomComp (Int.castRingHom ℂ) := by
    ext x
    change ι (χ x : ℚ) = (χ x : ℂ)
    rw [map_intCast]
  refine ⟨ψ.algebraicDirichletValue n, ?_⟩
  rw [← he, DirichletCharacter.algebraicDirichletValue_complex ψ ι (by omega : n ≠ 0)]
  change ι _ = _
  exact map_ratCast ι _

end ZagierBridge
#print axioms ZagierBridge.character_rational
