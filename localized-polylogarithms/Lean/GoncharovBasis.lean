import GoncharovPowers
import GoncharovTwo
import GoncharovIdeals

/-!
# A finite coprime spanning family for prescribed logarithms

Principalize the primes dividing the input elements and two. Include a
unit for each factorization and square every generator, so all real
embeddings are positive. The logarithms still span the input logarithms.
-/
noncomputable section
open NumberField Finset DirectSymbol SingularProduct
open scoped Classical
namespace GoncharovBasis
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 280000
variable {F : Type} [Field F] [NumberField F] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ℓ : Additive Fˣ →+ E)

omit [NumberField F] in
private theorem from_power (V : Submodule ℝ E) (x : 𝓞 F) {m : ℕ} (hm : 0 < m)
    (h : logValue ℓ ((x^m : 𝓞 F) : F) ∈ V) : logValue ℓ (x : F) ∈ V := by
  apply (V.smul_mem_iff (show (m : ℝ) ≠ 0 by positivity)).mp
  rw [Nat.cast_smul_eq_nsmul, ← log_pow]
  simpa only [RingOfIntegers.coe_eq_algebraMap, map_pow] using h

theorem of_factor {J : Type} (z : J → 𝓞 F) (hn : ∀ j, z j ≠ 0)
    (hc : Pairwise fun j k => IsCoprime (z j) (z k))
    (n : 𝓞 F → J → ℕ) {b : ℕ} (hb : 0 < b)
    (hf : ∀ x : 𝓞 F, x ≠ 0 → ∃ U : Finset J, Associated (x^b) (∏ p ∈ U, z p ^ n x p))
    (S : Finset (𝓞 F)) :
    ∃ (m : ℕ) (y : Fin m → 𝓞 F), (∀ j, y j ≠ 0) ∧
      (∀ j, ∀ σ : F →+* ℝ, 0 < σ (y j : F)) ∧
      (Pairwise fun j k => IsCoprime (y j) (y k)) ∧
      (∀ v, primeNorm F v = 2 → ∃ j, y j ∈ v.asIdeal) ∧
      ∀ x ∈ S, logValue ℓ (x : F) ∈ Submodule.span ℝ (Set.range fun j => logValue ℓ (y j : F)) := by
  let T := (insert (2 : 𝓞 F) S).erase 0
  have hT (x : ↥T) : x.val ≠ 0 := (mem_erase.mp x.property).1
  let two : ↥T := ⟨2,mem_erase.mpr ⟨by norm_num,mem_insert_self _ _⟩⟩
  choose U u he using fun x : ↥T => hf x.val (hT x)
  let A := univ.biUnion U
  let I := ↥A ⊕ ↥T
  let a : I → 𝓞 F := Sum.elim (fun p => z p.val) (fun x => ↑(u x))
  have ha (j : I) : a j ≠ 0 := by
    cases j with
    | inl p => exact hn p.val
    | inr x => exact (u x).ne_zero
  have hpair : Pairwise fun j k => IsCoprime (a j) (a k) := by
    rintro (p|x) (q|y) h
    · exact hc (fun heq => h (congrArg Sum.inl (Subtype.ext heq)))
    · exact ⟨0,↑((u y)⁻¹),by simp [a]⟩
    · exact ⟨↑((u x)⁻¹),0,by simp [a]⟩
    · exact ⟨↑((u x)⁻¹),0,by simp [a]⟩
  let e := Fintype.equivFin I
  let y := fun j => a (e.symm j) ^ 2
  have hye (j : I) : y (e j) = a j ^ 2 := by simp [y]
  refine ⟨_, y, fun j => pow_ne_zero _ (ha _), ?_, ?_, ?_, ?_⟩
  · intro j σ
    have h0 : (a (e.symm j) : F) ≠ 0 := by exact_mod_cast ha _
    simp only [y,map_pow]
    exact sq_pos_of_ne_zero ((map_ne_zero σ).mpr h0)
  · intro j k hjk
    exact (hpair (e.symm.injective.ne hjk)).pow
  · intro v hv
    have h : Associated ((2:𝓞 F)^b) (∏ p ∈ U two, z p ^ n 2 p) := ⟨u two,he two⟩
    obtain ⟨p,hp,hv'⟩ := GoncharovTwo.cover F z (n 2) hb h v hv
    refine ⟨e (.inl ⟨p,mem_biUnion.mpr ⟨two,mem_univ _,hp⟩⟩),?_⟩
    rw [hye]
    exact hv'
  · let V := Submodule.span ℝ (Set.range fun j => logValue ℓ (y j : F))
    have hmem (j : I) : logValue ℓ (a j : F) ∈ V := by
      apply from_power ℓ V _ (show 0 < 2 by decide)
      exact Submodule.subset_span ⟨e j,congrArg (fun x : 𝓞 F => logValue ℓ (x : F)) (hye j)⟩
    intro x hx
    by_cases hx0 : x = 0
    · simp [hx0,logValue]
    let t : ↥T := ⟨x,mem_erase.mpr ⟨hx0,mem_insert_of_mem hx⟩⟩
    have hz (p : J) : (z p : F) ≠ 0 := by exact_mod_cast hn p
    have hu : ((u t : 𝓞 F) : F) ≠ 0 := by exact_mod_cast (u t).ne_zero
    have hx' : (t.val : F) ≠ 0 := by exact_mod_cast hT t
    have hr := congrArg (algebraMap (𝓞 F) F) (he t)
    simp only [map_mul,map_prod,map_pow,← RingOfIntegers.coe_eq_algebraMap] at hr
    have hsum : logValue ℓ ((t.val : F)^b) + logValue ℓ ((u t : 𝓞 F) : F) ∈ V := by
      rw [← log_mul ℓ (pow_ne_zero b hx') hu,hr,
        log_prod ℓ (U t) (fun p => (z p : F)^n t.val p) (fun p => pow_ne_zero _ (hz p))]
      apply V.sum_mem
      intro p hp
      rw [log_pow]
      exact V.smul_of_tower_mem _ (hmem (.inl ⟨p,mem_biUnion.mpr ⟨t,mem_univ _,hp⟩⟩))
    have hdiff := V.sub_mem hsum (hmem (.inr t))
    change logValue ℓ ((t.val : F)^b) + logValue ℓ ((u t : 𝓞 F) : F) -
      logValue ℓ ((u t : 𝓞 F) : F) ∈ V at hdiff
    rw [add_sub_cancel_right] at hdiff
    apply from_power ℓ V t.val hb
    simpa only [RingOfIntegers.coe_eq_algebraMap, map_pow] using hdiff

open GoncharovIdeals

theorem coprime_logs (S : Finset (𝓞 F)) :
    ∃ (m : ℕ) (y : Fin m → 𝓞 F), (∀ j, y j ≠ 0) ∧
      (∀ j, ∀ σ : F →+* ℝ, 0 < σ (y j : F)) ∧
      (Pairwise fun j k => IsCoprime (y j) (y k)) ∧
      (∀ v, primeNorm F v = 2 → ∃ j, y j ∈ v.asIdeal) ∧
      ∀ x ∈ S, logValue ℓ (x : F) ∈ Submodule.span ℝ (Set.range fun j => logValue ℓ (y j : F)) :=
  of_factor ℓ (θ F) (θ_ne_zero F) (fun _ _ h => coprime F h) (ord F)
    (classNumber_pos F) (factor F) S

end GoncharovBasis
#print axioms GoncharovBasis.of_factor
#print axioms GoncharovBasis.coprime_logs
