import TileApprox

/-!
# Putting a product alphabet inside one translate of an integral cube

The same cube works for every tuple in any alphabet subject to the
archimedean bound. In particular its side is independent of the number
of points in the alphabet and of the modulus in any subsequent test.
-/

noncomputable section
open NumberField Finset Module.Free
open scoped Classical
namespace ProductCube

variable (F : Type) [Field F] [NumberField F]

/-- Convert a bound on every embedding to a bound on each coefficient
of the integral basis by the operator norm of the inverse chart. -/
theorem coordinate {A X : ℝ} (x : 𝓞 F)
    (hx : ∀ σ : F →+* ℂ, ‖σ (algebraMap (𝓞 F) F x)‖ ≤ A * X)
    (i : ChooseBasisIndex ℤ (𝓞 F)) :
    |((RingOfIntegers.basis F).equivFun x i : ℝ)| ≤ TileApprox.bound F A * X := by
  let y := mixedEmbedding F (algebraMap (𝓞 F) F x)
  have hy : ‖y‖ ≤ A * X := by
    rw [mixedEmbedding.norm_eq_sup'_normAtPlace]
    refine Finset.sup'_le _ _ (fun w _ => ?_)
    rw [mixedEmbedding.normAtPlace_apply, ← InfinitePlace.norm_embedding_eq]
    exact hx _
  have h : ‖(TileApprox.chart F).symm y‖ ≤ TileApprox.bound F A * X := by
    rw [TileApprox.bound, mul_assoc]
    exact ((TileApprox.chart F).symm.toContinuousLinearMap.le_opNorm y).trans
      (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  have he : TileApprox.chart F (AmbientTile.scaled (RingOfIntegers.basis F) 1 x) = y := by
    rw [TileApprox.chart_scaled, inv_one, one_smul]
  rw [← he, ContinuousLinearEquiv.symm_apply_apply] at h
  have hi := (norm_le_pi_norm (AmbientTile.scaled (RingOfIntegers.basis F) 1 x) i).trans h
  simpa only [AmbientTile.scaled, div_one, Real.norm_eq_abs] using hi

def factor (A : ℝ) := 2 * (TileApprox.bound F A + 1) + 3

theorem factor_ge {A : ℝ} (hA : 0 ≤ A) : 1 ≤ factor F A := by
  have h : 0 ≤ TileApprox.bound F A := mul_nonneg (norm_nonneg _) hA
  unfold factor
  linarith

/-- One translate covers all integral points with conjugates of size at
most A X. The side lies in a compact range after division by X. -/
theorem containing {A X : ℝ} (hA : 0 ≤ A) (hX : 1 ≤ X) :
    ∃ (z : 𝓞 F) (M : ℕ), X ≤ (M:ℝ) ∧ (M:ℝ) ≤ factor F A * X ∧
      ∀ x : 𝓞 F, (∀ σ : F →+* ℂ, ‖σ (algebraMap (𝓞 F) F x)‖ ≤ A * X) →
        x ∈ TileProgression.points (RingOfIntegers.basis F) z M := by
  let b := RingOfIntegers.basis F
  let N := ⌈(TileApprox.bound F A + 1) * X⌉₊
  let z := b.equivFun.symm fun _ => -(N:ℤ)
  have hn : 0 ≤ TileApprox.bound F A := mul_nonneg (norm_nonneg _) hA
  have xp : 0 ≤ X := zero_le_one.trans hX
  have lo : (TileApprox.bound F A + 1) * X ≤ N := Nat.le_ceil _
  have hi : (N:ℝ) < (TileApprox.bound F A + 1) * X + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨z,2*N+1,?_,?_,?_⟩
  · push_cast
    linarith only [lo, mul_nonneg hn xp, hX]
  · push_cast
    unfold factor
    linarith only [hi,hX]
  intro x hx
  rw [TileProgression.mem_points]
  intro i
  have hi' : |b.equivFun x i| ≤ (N:ℤ) := by
    have h : |(b.equivFun x i:ℝ)| ≤ (N:ℝ) :=
      (coordinate F x hx i).trans (by linarith only [lo,xp])
    exact_mod_cast h
  rw [abs_le] at hi'
  change 0 ≤ b.equivFun (x-z) i ∧ b.equivFun (x-z) i < _
  rw [map_sub, Pi.sub_apply, show b.equivFun z = fun _ => -(N:ℤ)
    from b.equivFun.apply_symm_apply _]
  dsimp only
  omega

theorem bound (A : ℝ) (k : ℕ) (hA : 0 ≤ A) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ H : ℝ, 1 ≤ H → ∀ S : Finset (𝓞 F),
      (∀ x ∈ S, ∀ σ : F →+* ℂ, ‖σ (algebraMap (𝓞 F) F x)‖ ≤ A * H) →
      ∃ (z : 𝓞 F) (M : ℕ), H^k ≤ (M:ℝ) ∧ (M:ℝ) ≤ D * H^k ∧
        ∀ y : Fin k → ↥S, ∏ i, (y i).val ∈
          TileProgression.points (RingOfIntegers.basis F) z M := by
  refine ⟨factor F (A^k), factor_ge F (pow_nonneg hA _), ?_⟩
  intro H hH S hS
  obtain ⟨z,M,hlo,hhi,hmem⟩ := containing F (pow_nonneg hA k) (one_le_pow₀ hH (n := k))
  refine ⟨z,M,hlo,hhi,?_⟩
  intro y
  apply hmem
  intro σ
  rw [map_prod, map_prod, norm_prod, ← mul_pow]
  calc
    _ ≤ ∏ _i : Fin k, A*H := prod_le_prod (fun _ _ => norm_nonneg _)
      (fun i _ => hS _ (y i).property σ)
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]

end ProductCube
#print axioms ProductCube.coordinate
#print axioms ProductCube.factor_ge
#print axioms ProductCube.containing
#print axioms ProductCube.bound
