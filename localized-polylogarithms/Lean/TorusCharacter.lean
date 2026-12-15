import FourierCount
import ConductorImage

/-!
# Additive characters of residue rings as points of the counting torus

A character determines the phase of each element of the integral basis.
These phases give the unique torus point whose Fourier evaluation agrees
with the character on every algebraic integer.
-/

noncomputable section
open NumberField UnitAddTorus WeightFive.FourierCount
open scoped Classical
namespace TorusCharacter

variable {F : Type} [Field F] [NumberField F] {q : Ideal (𝓞 F)}

/-- The coordinate character associated to one basis vector. -/
theorem phase_basis (θ : UnitAddTorus (Axis F)) (i : Axis F) :
    phase (coords F) (RingOfIntegers.basis F i) θ = (AddCircle.toCircle (θ i) : ℂ) := by
  have he : coords F (RingOfIntegers.basis F i) = Pi.single i 1 := by
    change (RingOfIntegers.basis F).equivFun (RingOfIntegers.basis F i) = _
    ext j
    rw [Module.Basis.equivFun_self]
    by_cases hij : i = j
    · subst j; simp
    · simp [hij,Ne.symm hij]
  rw [phase, he, mFourier_single, fourier_one]

theorem phase_ext {θ τ : UnitAddTorus (Axis F)}
    (h : ∀ x : 𝓞 F, phase (coords F) x θ = phase (coords F) x τ) : θ = τ := by
  funext i
  have hi := h (RingOfIntegers.basis F i)
  rw [phase_basis, phase_basis, Subtype.coe_inj] at hi
  exact AddCircle.injective_toCircle one_ne_zero hi

/-- Take the inverse of the exponential coordinatewise on the unit circle. -/
def center (hq : q ≠ ⊥) (χ : AddChar (𝓞 F ⧸ q) ℂ) : UnitAddTorus (Axis F) :=
  letI : Finite (𝓞 F ⧸ q) := Ideal.finiteQuotientOfFreeOfNeBot q hq
  fun i => (AddCircle.homeomorphCircle (T := 1) one_ne_zero).symm
    ⟨χ (Ideal.Quotient.mk q (RingOfIntegers.basis F i)),
      mem_sphere_zero_iff_norm.mpr (χ.norm_apply _)⟩

theorem phase_center (hq : q ≠ ⊥) (χ : AddChar (𝓞 F ⧸ q) ℂ) (x : 𝓞 F) :
    phase (coords F) x (center hq χ) = χ (Ideal.Quotient.mk q x) := by
  letI : Finite (𝓞 F ⧸ q) := Ideal.finiteQuotientOfFreeOfNeBot q hq
  let b := RingOfIntegers.basis F
  let P (v : 𝓞 F) := phase (coords F) v (center hq χ) = χ (Ideal.Quotient.mk q v)
  have hb (i : Axis F) : P (b i) := by
    unfold P b
    rw [phase_basis, ← AddCircle.homeomorphCircle_apply one_ne_zero]
    unfold center
    rw [Homeomorph.apply_symm_apply]
  have hadd (u v : 𝓞 F) :
      Ideal.Quotient.mk q (u+v) = Ideal.Quotient.mk q u + Ideal.Quotient.mk q v := rfl
  have hneg (u : 𝓞 F) : Ideal.Quotient.mk q (-u) = -Ideal.Quotient.mk q u := rfl
  have hz (n : ℤ) (i : Axis F) : P (n • b i) := by
    have hn (k : ℕ) : P (k • b i) := by
      unfold P
      induction k with
      | zero => simp [phase_zero]
      | succ k ih => rw [succ_nsmul,phase_add,hadd,AddChar.map_add_eq_mul,ih,hb i]
    cases n with
    | ofNat k => simpa using hn k
    | negSucc k =>
      rw [Int.negSucc_eq, neg_smul, ← Nat.cast_succ, natCast_zsmul]
      unfold P
      rw [phase_neg, hneg, AddChar.map_neg_eq_conj, hn (k+1)]
  change P x
  rw [← b.sum_repr x]
  refine Finset.sum_induction _ P ?_ ?_ ?_
  · intro a c ha hc
    unfold P at *
    rw [phase_add, hadd, AddChar.map_add_eq_mul, ha, hc]
  · simp [P,phase_zero]
  · exact fun i _ => hz _ i

theorem exists_unique (hq : q ≠ ⊥) (χ : AddChar (𝓞 F ⧸ q) ℂ) :
    ∃! θ : UnitAddTorus (Axis F),
      ∀ x : 𝓞 F, phase (coords F) x θ = χ (Ideal.Quotient.mk q x) :=
  ⟨center hq χ, phase_center hq χ, fun _ h =>
    phase_ext (fun x => (h x).trans (phase_center hq χ x).symm)⟩

theorem center_injective (hq : q ≠ ⊥) : Function.Injective (center hq) := by
  intro χ ψ h
  ext u
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective u
  rw [← phase_center hq, ← phase_center hq, h]

/-- Addition on the frequency side gives multiplication of phases. -/
theorem phase_add_right (x : 𝓞 F) (θ τ : UnitAddTorus (Axis F)) :
    phase (coords F) x (θ+τ) = phase (coords F) x θ * phase (coords F) x τ := by
  simp only [phase, mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply,
    smul_add, AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

theorem phase_nsmul (x : 𝓞 F) (n : ℕ) (θ : UnitAddTorus (Axis F)) :
    phase (coords F) x (n • θ) = phase (coords F) (n • x) θ := by
  induction n with
  | zero => simp [phase, mFourier]
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul, phase_add_right, phase_add, ih]

/-- The residue center is torsion of order dividing the norm of q. -/
theorem torsion (hq : q ≠ ⊥) (χ : AddChar (𝓞 F ⧸ q) ℂ) :
    Ideal.absNorm q • center hq χ = 0 := by
  apply phase_ext
  intro x
  have hx : Ideal.absNorm q • x ∈ q := by
    rw [nsmul_eq_mul]
    exact q.mul_mem_right _ (Ideal.absNorm_mem q)
  rw [phase_nsmul,phase_center,Ideal.Quotient.eq_zero_iff_mem.mpr hx]
  simp [phase,mFourier]

/-- An exact character gives precisely q as the annihilator of its center. -/
theorem exact_mem (hq : q ≠ ⊥) (χ : AddChar (𝓞 F ⧸ q) ℂ) (hχ : ExactLevel.Exact χ)
    (x : 𝓞 F) :
    (∀ v : 𝓞 F, phase (coords F) (x*v) (center hq χ) = 1) ↔ x ∈ q := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  simp_rw [phase_center, map_mul]
  constructor
  · intro hv
    by_contra hx
    obtain ⟨u,hu⟩ := AddChar.ne_one_iff.mp
      ((ConductorImage.exact_iff_primitive χ).mp hχ hx)
    obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective u
    exact hu (hv v)
  · intro hx v
    rw [hx,zero_mul,AddChar.map_zero_eq_one]

theorem eq_conductor {r : Ideal (𝓞 F)} {hq : q ≠ ⊥} {hr : r ≠ ⊥}
    {χ : AddChar (𝓞 F ⧸ q) ℂ} {ψ : AddChar (𝓞 F ⧸ r) ℂ}
    (hχ : ExactLevel.Exact χ) (hψ : ExactLevel.Exact ψ)
    (h : center hq χ = center hr ψ) : q = r := by
  ext x
  rw [← exact_mem hq χ hχ, ← exact_mem hr ψ hψ, h]

end TorusCharacter
#print axioms TorusCharacter.phase_basis
#print axioms TorusCharacter.phase_ext
#print axioms TorusCharacter.phase_center
#print axioms TorusCharacter.exists_unique
#print axioms TorusCharacter.center_injective
#print axioms TorusCharacter.phase_add_right
#print axioms TorusCharacter.phase_nsmul
#print axioms TorusCharacter.torsion
#print axioms TorusCharacter.exact_mem
#print axioms TorusCharacter.eq_conductor
