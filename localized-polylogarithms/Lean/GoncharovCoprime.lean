import GoncharovAffine

/-!
# Coprime coefficient grids

Split a product of independent positive powers between A and C, with B = 1.
The denominator is either empty or supported on the one direction copied
into the first logarithm. All primes of norm two meet the product AC.
-/
noncomputable section
open Finset NumberField SingularProduct DirectSymbol
open scoped Classical
namespace Goncharov
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 310000
set_option maxRecDepth 4200

variable (F : Type) [Field F] [NumberField F]
    {E : Type*} [AddCommGroup E] [Module ℝ E] (ℓ : Additive Fˣ →+ E)

omit [Module ℝ E] in
private theorem split_point {m : ℕ} (A C : Fin m → 𝓞 F)
    (ha : ∀ i, A i ≠ 0) (hc : ∀ i, C i ≠ 0)
    (hpa : ∀ i, ∀ σ : F →+* ℝ, 0 < σ (A i : F))
    (hpc : ∀ i, ∀ σ : F →+* ℝ, 0 < σ (C i : F))
    (hac : ∀ i j, IsCoprime (A i) (C j))
    (htwo : ∀ v, primeNorm F v = 2 → ∃ i, A i * C i ∈ v.asIdeal) :
    (∑ i, (-logValue ℓ (C i : F), logValue ℓ (A i : F) - logValue ℓ (C i : F))) ∈
      (fun d : MainData.Coeff F => d.offsets ℓ) '' {d | d.TotallyPositive} := by
  have han : ∀ i, (A i : F) ≠ 0 := fun i => by exact_mod_cast ha i
  have hcn : ∀ i, (C i : F) ≠ 0 := fun i => by exact_mod_cast hc i
  let d : MainData.Coeff F :=
    { a := ∏ i, A i
      b := 1
      c := -(∏ i, C i)
      ne := by
        rw [mul_one]
        exact mul_ne_zero (prod_ne_zero_iff.mpr (fun i _ => ha i))
          (neg_ne_zero.mpr (prod_ne_zero_iff.mpr (fun i _ => hc i)))
      ab := ⟨0,1,by simp⟩
      ac := (IsCoprime.prod_left fun i _ =>
        IsCoprime.prod_right fun j _ => hac i j).neg_right
      bc := ⟨1,0,by simp⟩
      two := by
        intro v hv
        obtain ⟨i,hi⟩ := htwo v hv
        rw [mul_one,mul_neg,← prod_mul_distrib]
        exact v.asIdeal.neg_mem (v.asIdeal.prod_mem (mem_univ i) hi) }
  have cast_prod (x : Fin m → 𝓞 F) : ((∏ i, x i : 𝓞 F) : F) = ∏ i, (x i : F) := by
    simp only [RingOfIntegers.coe_eq_algebraMap, map_prod]
  have cast_one : ((1 : 𝓞 F) : F) = 1 := by simp
  have cast_neg (x : 𝓞 F) : ((-x : 𝓞 F) : F) = -(x : F) := by simp
  refine ⟨d,?_,?_⟩
  · intro σ
    simp only [d, cast_prod, cast_one, cast_neg, neg_neg,
      map_one, map_prod]
    exact ⟨prod_pos (fun i _ => hpa i σ), zero_lt_one, prod_pos (fun i _ => hpc i σ)⟩
  · have hA : (∏ i, (A i : F)) ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => han i)
    have hC : (∏ i, (C i : F)) ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => hcn i)
    simp only [d, MainData.Coeff.offsets, cast_prod, cast_one,
      cast_neg, neg_neg]
    rw [log_div ℓ one_ne_zero hC, log_div ℓ hA hC, log_one, zero_sub,
      log_prod ℓ _ _ han, log_prod ℓ _ _ hcn]
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, sum_sub_distrib]

theorem coprime_grids (N : ℕ)
    (hc : ∀ q p : E, ∃ (m : ℕ) (y : Fin m → 𝓞 F) (a b : Fin m → ℝ),
      (∀ j, y j ≠ 0) ∧ (∀ j, ∀ σ : F →+* ℝ, 0 < σ (y j : F)) ∧
      (Pairwise fun j k => IsCoprime (y j) (y k)) ∧
      (∀ v, primeNorm F v = 2 → ∃ j, y j ∈ v.asIdeal) ∧
      q = ∑ j, a j • logValue ℓ (y j : F) ∧ p = ∑ j, b j • logValue ℓ (y j : F)) :
    AffineGrids N ((fun d : MainData.Coeff F => d.offsets ℓ) '' {d | d.TotallyPositive}) := by
  intro q p
  obtain ⟨m,y,a,b,hy,hpos,hco,h2,hq,hp⟩ := hc q p
  refine ⟨m,fun i => logValue ℓ (y i : F),a,b,hq,hp,?_⟩
  intro j
  let t := fun (i : Fin m) (u : Fin (N+1)) =>
    if j = some i then -((u.val:ℝ)+1) else (u.val:ℝ)+1
  refine ⟨t,?_,?_⟩
  · intro i u v huv
    by_cases hj : j = some i <;> simpa [t,hj,Fin.ext_iff] using huv
  intro k
  let z := fun i => y i ^ ((k i).val+1)
  let A := fun i => if j = some i then (1:𝓞 F) else z i
  let C := fun i => if j = some i then z i else 1
  have hn (i) : z i ≠ 0 := pow_ne_zero _ (hy i)
  have hz (i) (σ : F →+* ℝ) : 0 < σ (z i : F) := by
    simpa [z] using pow_pos (hpos i σ) ((k i).val+1)
  have he : (∑ i, t i (k i) • direction (fun r => logValue ℓ (y r : F)) j i) =
      ∑ i, (-logValue ℓ (C i : F), logValue ℓ (A i : F) - logValue ℓ (C i : F)) := by
    refine sum_congr rfl fun i _ => ?_
    by_cases h : j = some i <;> ext <;>
      simp [A,C,t,direction,h,z,log_pow,log_one,← Nat.cast_smul_eq_nsmul ℝ, RingOfIntegers.coe_eq_algebraMap] <;>
      module
  rw [he]
  apply split_point F ℓ A C
  · intro i
    by_cases h : j = some i <;> simp [A,h,hn]
  · intro i
    by_cases h : j = some i <;> simp [C,h,hn]
  · intro i σ
    by_cases h : j = some i <;> simp [A,h,hz]
  · intro i σ
    by_cases h : j = some i <;> simp [C,h,hz]
  · intro i l
    by_cases hi : j = some i
    · exact ⟨1,0,by simp [A,hi]⟩
    by_cases hl : j = some l
    · have hil : i ≠ l := by rintro rfl; contradiction
      simp only [A,C,if_neg hi,if_pos hl]
      exact (hco hil).pow
    · exact ⟨0,1,by simp [C,hl]⟩
  · intro v hv
    obtain ⟨i,hi⟩ := h2 v hv
    refine ⟨i,?_⟩
    have hzi : z i ∈ v.asIdeal := v.asIdeal.pow_mem_of_mem hi _ (Nat.succ_pos _)
    by_cases h : j = some i <;> simpa [A,C,h] using hzi

end Goncharov

#print axioms Goncharov.coprime_grids

