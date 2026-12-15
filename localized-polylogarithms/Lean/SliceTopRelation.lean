import SliceTopCoefficients

/-!
# Minimal relation and the two coefficients at the poles

The total operator acts on the coefficients and on the actual polynomial
variables. For each j it is enough that the two candidate residues are
constants for that one derivation. Joint identification of the entire
field of constants is unnecessary.
-/
noncomputable section
open MvPolynomial Finset
namespace SliceTop
set_option maxHeartbeats 1800000

variable {J K k L : Type*} {N : ℕ} [Field k] [Field K] [Algebra k K]
    [Field L] [Algebra K L] [Algebra k L]

def baseDiff {σ : Type*} (δ : Derivation k K K) (P : MvPolynomial σ K) :
    MvPolynomial σ K := Finsupp.mapRange δ (map_zero δ) P

theorem coeff_base {σ : Type*} (δ : Derivation k K K) (P : MvPolynomial σ K) (m : σ →₀ ℕ) :
    coeff m (baseDiff δ P) = δ (coeff m P) := coeff_mapRange _ _ _ _

variable (δ : J → Derivation k K K) (w : J → K)

def total (j : J) (P : Poly J K N) : Poly J K N :=
  baseDiff (δ j) P + C (w j)⁻¹ * A j P + C (1 - w j)⁻¹ * B j P

theorem coeff_total (j : J) (P : Poly J K N) (m : Mon J N) :
    coeff m (total δ w j P) = δ j (coeff m P) +
      (w j)⁻¹ * coeff m (A j P) + (1 - w j)⁻¹ * coeff m (B j P) := by
  rw [total,coeff_add,coeff_add,coeff_base,coeff_C_mul,coeff_C_mul]

theorem total_triangular (j : J) (P : Poly J K N) (m : Mon J N) (hm : deg P ≤ weight m) :
    coeff m (total δ w j P) = δ j (coeff m P) := by
  rw [coeff_total,(triangular j P m hm).1,(triangular j P m hm).2]
  simp

/-- The scalar input. Even if the field of constants depends on j, a
derivative cannot have these two simple poles with nonzero residues. -/
def ResidueRule (d : Derivation k K K) (z : K) : Prop :=
  ∀ a b t : K, d a = 0 → d b = 0 →
    d t + z⁻¹ * a + (1-z)⁻¹ * b = 0 → a = 0 ∧ b = 0

theorem residues (j : J) (P : Poly J K N) (hr : ResidueRule (δ j) (w j))
    (hd : total δ w j P = 0)
    (hc : ∀ m, weight m = deg P → δ j (coeff m P) = 0) :
    A j (top P) = 0 ∧ B j (top P) = 0 := by
  have hz (m : Mon J N) : coeff m (A j (top P)) = 0 ∧ coeff m (B j (top P)) = 0 := by
    by_cases hm : weight m + 1 = deg P
    · have he := constant_step j P m (δ j).toLinearMap.toAddMonoidHom hc hm
      have eq := coeff_total δ w j P m
      rw [hd,coeff_zero] at eq
      rw [← (extract j P m hm).1,← (extract j P m hm).2]
      exact hr _ _ (coeff m P) he.1 he.2 eq.symm
    · exact off_top j P m hm
  exact ⟨MvPolynomial.ext _ _ fun m => (hz m).1.trans (coeff_zero _).symm,
    MvPolynomial.ext _ _ fun m => (hz m).2.trans (coeff_zero _).symm⟩

theorem injective [Fintype J] [CharZero K]
    (ev : Poly J K N →ₐ[K] L) (target : J → Derivation k L L)
    (diff : ∀ j P, ev (total δ w j P) = target j (ev P))
    (hr : ∀ j, ResidueRule (δ j) (w j)) : Function.Injective ev := by
  rw [injective_iff_map_eq_zero]
  intro Q hQ
  by_contra hn
  obtain ⟨P,hp,hd,hz,hc⟩ := SliceRelation.common_relation
    (ev := ev) wt wt_pos (total δ w) δ target diff (total_triangular δ w) ⟨Q,hn,hQ⟩
  have he := fun j => residues δ w j P (hr j) (hz j) (hc j)
  exact no_top hp hd (fun j => (he j).1) (fun j => (he j).2)

end SliceTop
#print axioms SliceTop.coeff_total
#print axioms SliceTop.total_triangular
#print axioms SliceTop.residues
#print axioms SliceTop.injective
