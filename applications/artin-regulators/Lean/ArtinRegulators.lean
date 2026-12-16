import Mathlib

/-!
Sections 1–3. We work on coefficient functions u(g) = ℓ(gw).
Their parity cuts out Y. The operator may be extended linearly off Y,
but we use equivariance only on translates of the projected delta.
-/
open scoped Classical
noncomputable section
namespace ArtinRegulators
variable {G I : Type} [Group G] [Fintype G]

def shift (g : G) (p : G → ℂ) : G → ℂ := fun h => p (h*g)

def delta (c : G) (s : ℂ) (g : G) :=
  ((if g = 1 then (1:ℂ) else 0) + (if g = c then s else 0)) / 2

/-- Includes c = 1 and either sign. -/
theorem reconstruct (c : G) (hc : c⁻¹ = c) (s : ℂ) (hs : s*s = 1)
    (u : G → ℂ) (hu : ∀ g, u (c*g) = s * u g) :
    ∑ g : G, u (g⁻¹) • shift g (delta c s) = u := by
  funext x
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul,shift,delta,
    mul_div_assoc',mul_add,mul_ite,mul_zero,mul_one]
  have e (y g : G) : x*g = y ↔ g = x⁻¹*y := by rw [eq_inv_mul_iff_mul_eq]
  simp only [e,← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,
    if_true,mul_one,inv_inv,mul_inv_rev,hc,hu]
  linear_combination (u x / 2) * hs

/-- The paper's block matrix. U i j g stands for ℓ_j(g w_i). -/
def block (U : I → I → G → ℂ) (p : G → ℂ) : Matrix I I ℂ :=
  Matrix.of fun i j => ∑ g : G, U i j (g⁻¹) * p g

def multiplicity (U : I → I → G → ℂ) (A : (G → ℂ) →ₗ[ℂ] (G → ℂ)) :
    Matrix I I ℂ := Matrix.of fun i j => A (U i j) 1

theorem one_orbit (c : G) (hc : c⁻¹ = c) (s : ℂ) (hs : s*s = 1)
    (U : I → I → G → ℂ) (hu : ∀ i j g, U i j (c*g) = s * U i j g)
    (A : (G → ℂ) →ₗ[ℂ] (G → ℂ))
    (hA : ∀ g, A (shift g (delta c s)) 1 = A (delta c s) g) :
    multiplicity U A = block U (A (delta c s)) := by
  ext i j
  change A (U i j) 1 = ∑ g : G, U i j (g⁻¹) * A (delta c s) g
  conv_lhs => rw [← reconstruct c hc s hs (U i j) (hu i j)]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hA]

/-- Artin induction after the permutation-character comparison.
C is a character lattice written multiplicatively. S consists of the
permutation characters and Δ is the quotient T/D on virtual characters. -/
def rationalUnits : Subgroup ℂˣ :=
  (Units.map (algebraMap ℚ ℂ).toMonoidHom).range

theorem permutation_span {C : Type} [CommGroup C] (Δ : C →* ℂˣ)
    (S : Set C) (h : ∀ π ∈ S, Δ π ∈ rationalUnits) :
    Subgroup.closure S ≤ rationalUnits.comap Δ :=
  (Subgroup.closure_le _).mpr (fun x hx => h x hx)

theorem rational_power {C : Type} [CommGroup C] (Δ : C →* ℂˣ)
    (S : Set C) (h : ∀ π ∈ S, Δ π ∈ rationalUnits)
    (χ : C) (n : ℕ) (hi : χ^n ∈ Subgroup.closure S) :
    (Δ χ)^n ∈ rationalUnits := by
  rw [← map_pow]
  exact permutation_span Δ S h hi

theorem orbit_product {C J : Type} [CommGroup C] (Δ : C →* ℂˣ)
    (S : Set C) (h : ∀ π ∈ S, Δ π ∈ rationalUnits)
    (orbit : Finset J) (χ : J → C) (n : ℕ)
    (hi : (∏ j ∈ orbit, χ j)^n ∈ Subgroup.closure S) :
    (∏ j ∈ orbit, Δ (χ j))^n ∈ rationalUnits := by
  rw [← map_prod]
  exact rational_power Δ S h _ _ hi

/-- Scale one rational coordinate in a nonempty multiplicity block. -/
theorem normalize [Fintype I] [DecidableEq I] [Nonempty I] (M : Matrix I I ℂ)
    (T : ℂ) (q : ℚ) (hq : q ≠ 0) (ht : T = (q : ℂ) * M.det) :
    ∃ R : Matrix I I ℚ, R.det ≠ 0 ∧ (M * (algebraMap ℚ ℂ).mapMatrix R).det = T := by
  let i := Classical.arbitrary I
  let R : Matrix I I ℚ := Matrix.diagonal (fun j => if j = i then q else 1)
  have he : R.det = q := by simp [R,Matrix.det_diagonal]
  refine ⟨R,by rw [he]; exact hq,?_⟩
  rw [Matrix.det_mul,← RingHom.map_det,he,ht,mul_comm]
  simp

end ArtinRegulators
#print axioms ArtinRegulators.one_orbit
#print axioms ArtinRegulators.rational_power
#print axioms ArtinRegulators.orbit_product
#print axioms ArtinRegulators.normalize
