import CommonModulus
import MovingEuler
import UnitRatio
import PrimeSieve

/-! The unit cost for a common period depends only on its prime support.
This proof counts fibers of reduction to the radical and applies CRT. -/
noncomputable section
open Filter Finset NumberField IsDedekindDomain SingularProduct LocalEuler
open scoped Classical Topology
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 350000

namespace ArithmeticLocalization.Euler
variable (F : Type) [Field F] [NumberField F]

variable {I : Ideal (𝓞 F)} {S : Finset (Prime F)}

theorem field_card (p : Prime F) :
    Nat.card (𝓞 F ⧸ p.asIdeal)ˣ = primeNorm F p - 1 := by
  letI : Field (𝓞 F ⧸ p.asIdeal) := Ideal.Quotient.field _
  exact Nat.card_units _

theorem radical_card (S : Finset (Prime F)) :
    Nat.card (𝓞 F ⧸ modulus F S)ˣ = ∏ p ∈ S, (primeNorm F p - 1) := by
  let e := (_root_.Units.mapEquiv (splitRing F S).toMulEquiv).trans MulEquiv.piUnits
  rw [Nat.card_congr e.toEquiv, Nat.card_pi, ← prod_coe_sort S (fun p => primeNorm F p - 1)]
  exact prod_congr rfl fun p _ => field_card F p

theorem reduction (hs : ∀ p, p ∈ S ↔ I ≤ p.asIdeal) : I ≤ modulus F S := by
  rw [modulus_eq]
  exact le_iInf fun p => (hs _).mp p.property

theorem unit_iff (hi : I ≠ ⊥) (hs : ∀ p, p ∈ S ↔ I ≤ p.asIdeal) (x : 𝓞 F ⧸ I) :
    IsUnit x ↔ IsUnit (Ideal.Quotient.factor (reduction F hs) x) := by
  refine ⟨fun h => h.map _, ?_⟩
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.factor_mk]
  intro ha
  apply ScreenPrune.quotient_unit
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra h
  obtain ⟨m,hm,hle⟩ := Ideal.exists_le_maximal _ h
  obtain ⟨ham,him⟩ := sup_le_iff.mp hle
  let p : Prime F := ⟨m,hm.isPrime,fun e => hi (le_bot_iff.mp (e ▸ him))⟩
  have hmp : modulus F S ≤ p.asIdeal := by
    rw [modulus_eq]
    exact iInf_le _ (⟨p,(hs p).mpr him⟩ : S)
  have hu := ha.map (Ideal.Quotient.factor hmp)
  rw [Ideal.Quotient.factor_mk] at hu
  exact hu.ne_zero (Ideal.Quotient.eq_zero_iff_mem.mpr
    ((Ideal.span_singleton_le_iff_mem _).mp ham))

theorem fiber_units {R T : Type*} [CommRing R] [CommRing T] [Fintype R] [Fintype T]
    (q : R →+* T) (hq : Function.Surjective q) (hu : ∀ x, IsUnit x ↔ IsUnit (q x)) :
    Fintype.card Rˣ * Fintype.card T = Fintype.card Tˣ * Fintype.card R := by
  let A := univ.image (fun u : Rˣ => u.val)
  let B := univ.image (fun u : Tˣ => u.val)
  have ma (x : R) : x ∈ A ↔ IsUnit x := by simp [A, IsUnit]
  have mb (x : T) : x ∈ B ↔ IsUnit x := by simp [B, IsUnit]
  have e (v : T) (hv : v ∈ B) :
      A.filter (fun x => q x = v) = univ.filter (fun x => q x = v) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, ma, hu]
    exact ⟨And.right, fun h => ⟨h.symm ▸ (mb _).mp hv,h⟩⟩
  have hh : Set.MapsTo q (A : Set R) (B : Set T) :=
    fun x hx => (mb _).mpr ((hu x).mp ((ma x).mp hx))
  have eq : A.card * Fintype.card T = B.card * Fintype.card R := by
    rw [card_eq_sum_card_fiberwise hh, sum_mul]
    calc
      _ = ∑ _v ∈ B, Fintype.card R := sum_congr rfl fun v hv => by
        rw [e v hv]; exact UnitRatio.fiber_count q hq v
      _ = _ := by rw [sum_const, smul_eq_mul]
  simpa only [A, B, card_image_of_injective _ _root_.Units.val_injective, card_univ] using eq

theorem density_eq [Fintype (𝓞 F ⧸ I)] (hi : I ≠ ⊥)
    (hs : ∀ p, p ∈ S ↔ I ≤ p.asIdeal) :
    Units.ratio (𝓞 F ⧸ I) * ∏ p ∈ S, (1 - 1 / (primeNorm F p : ℝ)) = 1 := by
  let D := modulus F S
  letI : Finite (𝓞 F ⧸ D) := Ideal.finiteQuotientOfFreeOfNeBot D (modulus_ne_bot F S)
  letI : Fintype (𝓞 F ⧸ D) := Fintype.ofFinite _
  have h := fiber_units (Ideal.Quotient.factor (reduction F hs))
    (Ideal.Quotient.factor_surjective _) (unit_iff F hi hs)
  have hd : Fintype.card (𝓞 F ⧸ D) = ∏ p ∈ S, primeNorm F p := by
    rw [← Nat.card_eq_fintype_card]
    change Ideal.absNorm (modulus F S) = _
    rw [modulus, map_prod]
    rfl
  have hu : Fintype.card (𝓞 F ⧸ D)ˣ = ∏ p ∈ S, (primeNorm F p - 1) := by
    rw [← Nat.card_eq_fintype_card]; exact radical_card F S
  have hv (p : Prime F) : 1 - 1 / (primeNorm F p : ℝ) =
      ((primeNorm F p - 1 : ℕ) : ℝ) / primeNorm F p := by
    have hq : 1 ≤ primeNorm F p := le_trans (by decide) (primeNorm_ge_two F p)
    have hpos : (primeNorm F p : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
    rw [Nat.cast_sub hq, Nat.cast_one, sub_div, div_self hpos]
  simp_rw [hv]
  rw [prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, ← hd, ← hu, Units.ratio,
    div_mul_div_comm, div_eq_iff (by positivity), one_mul, mul_comm]
  exact_mod_cast h.symm

end ArithmeticLocalization.Euler
#print axioms ArithmeticLocalization.Euler.density_eq
