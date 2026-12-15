import TorusCharacter

/-!
# Exact additive conductors classify the torsion frequencies

The conductor of a torus point is the largest integral ideal on which
its phase vanishes additively. On each conductor fiber the Fourier
coordinates identify the points with the exact additive characters of
the residue ring. Taking all nonzero fibers gives the full torsion set.
-/

noncomputable section
open NumberField WeightFive.FourierCount TorusCharacter
open scoped Classical
namespace TorusExact

variable {F : Type} [Field F] [NumberField F] {q : Ideal (𝓞 F)}

/-- The annihilator under all integral multipliers. -/
def conductor (θ : UnitAddTorus (Axis F)) : Ideal (𝓞 F) where
  carrier := {x | ∀ v : 𝓞 F, phase (coords F) (x*v) θ = 1}
  zero_mem' v := by rw [zero_mul,phase_zero]
  add_mem' := by
    intro x y hx hy v
    rw [add_mul,phase_add,hx v,hy v,one_mul]
  smul_mem' := by
    intro a x hx v
    rw [smul_eq_mul,mul_comm a x,mul_assoc]
    exact hx _

theorem mem_conductor (θ : UnitAddTorus (Axis F)) (x : 𝓞 F) :
    x ∈ conductor θ ↔ ∀ v : 𝓞 F, phase (coords F) (x*v) θ = 1 := Iff.rfl

theorem conductor_center (hq : q ≠ ⊥) (χ : AddChar (𝓞 F ⧸ q) ℂ)
    (hχ : ExactLevel.Exact χ) : conductor (center hq χ) = q := by
  ext x
  exact exact_mem hq χ hχ x

theorem le_conductor_iff (θ : UnitAddTorus (Axis F)) :
    q ≤ conductor θ ↔ ∀ x ∈ q, phase (coords F) x θ = 1 := by
  constructor
  · intro h x hx
    simpa only [mul_one] using (mem_conductor θ x).mp (h hx) 1
  · intro h x hx
    exact (mem_conductor θ x).mpr fun v => h _ (q.mul_mem_right v hx)

private def value (θ : UnitAddTorus (Axis F)) (h : q ≤ conductor θ) :
    (𝓞 F ⧸ q) → ℂ :=
  Quotient.lift (s := q.quotientRel) (fun x => phase (coords F) x θ) (by
    intro x y hxy
    have h1 := (le_conductor_iff θ).mp h _ (q.quotientRel_def.mp hxy)
    calc
      _ = phase (coords F) (x-y+y) θ := by rw [sub_add_cancel]
      _ = _ := by rw [phase_add,h1,one_mul])

/-- The character at any admissible level, evaluated on representatives. -/
def character (θ : UnitAddTorus (Axis F)) (h : q ≤ conductor θ) :
    AddChar (𝓞 F ⧸ q) ℂ where
  toFun := value θ h
  map_zero_eq_one' := phase_zero (coords F) θ
  map_add_eq_mul' := by
    intro u v
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective v
    exact phase_add (coords F) x y θ

theorem character_apply (θ : UnitAddTorus (Axis F)) (h : q ≤ conductor θ) (x : 𝓞 F) :
    character θ h (Ideal.Quotient.mk q x) = phase (coords F) x θ := rfl

theorem center_character (hq : q ≠ ⊥) (θ : UnitAddTorus (Axis F)) (h : q ≤ conductor θ) :
    center hq (character θ h) = θ :=
  phase_ext fun x => (phase_center hq _ x).trans (character_apply θ h x)

/-- At the full conductor the quotient character is exact. -/
theorem exact_character (θ : UnitAddTorus (Axis F)) (h : conductor θ = q) :
    ExactLevel.Exact (character θ h.ge) := by
  rw [ConductorImage.exact_iff_primitive]
  intro u hu he
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective u
  apply hu
  rw [Ideal.Quotient.eq_zero_iff_mem,← h,mem_conductor]
  intro v
  have h1 := congrArg (fun ψ : AddChar (𝓞 F ⧸ q) ℂ => ψ (Ideal.Quotient.mk q v)) he
  exact h1

theorem le_center (hq : q ≠ ⊥) (χ : AddChar (𝓞 F ⧸ q) ℂ) :
    q ≤ conductor (center hq χ) := by
  rw [le_conductor_iff]
  intro x hx
  rw [phase_center, Ideal.Quotient.eq_zero_iff_mem.mpr hx,AddChar.map_zero_eq_one]

/-- All characters, including those of lower conductor, correspond to
the points whose conductor divides the given modulus. -/
def levelEquiv (hq : q ≠ ⊥) :
    AddChar (𝓞 F ⧸ q) ℂ ≃ {θ : UnitAddTorus (Axis F) // q ≤ conductor θ} where
  toFun χ := ⟨center hq χ, le_center hq χ⟩
  invFun θ := character θ.val θ.property
  left_inv _ := center_injective hq (center_character hq _ _)
  right_inv _ := Subtype.ext (center_character hq _ _)

theorem level_card (hq : q ≠ ⊥) :
    Nat.card {θ : UnitAddTorus (Axis F) // q ≤ conductor θ} = Ideal.absNorm q := by
  letI : Finite (𝓞 F ⧸ q) := Ideal.finiteQuotientOfFreeOfNeBot q hq
  letI : Fintype (𝓞 F ⧸ q) := Fintype.ofFinite _
  rw [← Nat.card_congr (levelEquiv hq), Nat.card_eq_fintype_card, AddChar.card_eq,
    ← Nat.card_eq_fintype_card]
  rfl

/-- Bijection at one specified nonzero integral conductor. -/
def exactEquiv (hq : q ≠ ⊥) :
    {χ : AddChar (𝓞 F ⧸ q) ℂ // ExactLevel.Exact χ} ≃
      {θ : UnitAddTorus (Axis F) // conductor θ = q} where
  toFun χ := ⟨center hq χ.val, conductor_center hq χ.val χ.property⟩
  invFun θ := ⟨character θ.val θ.property.ge, exact_character θ.val θ.property⟩
  left_inv _ := Subtype.ext (center_injective hq (center_character hq _ _))
  right_inv _ := Subtype.ext (center_character hq _ _)

theorem exactEquiv_apply (hq : q ≠ ⊥)
    (χ : {χ : AddChar (𝓞 F ⧸ q) ℂ // ExactLevel.Exact χ}) :
    (exactEquiv hq χ).val = center hq χ.val := rfl

theorem exact_card_le (hq : q ≠ ⊥) :
    Nat.card {θ : UnitAddTorus (Axis F) // conductor θ = q} ≤ Ideal.absNorm q := by
  letI : Finite (𝓞 F ⧸ q) := Ideal.finiteQuotientOfFreeOfNeBot q hq
  letI : Fintype (𝓞 F ⧸ q) := Fintype.ofFinite _
  letI := Fintype.ofEquiv _ (levelEquiv hq)
  rw [← level_card hq]
  exact Nat.card_le_card_of_injective
    (fun θ => ⟨θ.val,θ.property.ge⟩) (fun _ _ h => by
      have hv := congrArg Subtype.val h
      exact Subtype.ext hv)

/-- Integer annihilators of a frequency are precisely the rational
integers contained in its ideal conductor. -/
theorem natCast_mem (θ : UnitAddTorus (Axis F)) (n : ℕ) :
    (n : 𝓞 F) ∈ conductor θ ↔ n • θ = 0 := by
  rw [mem_conductor]
  simp_rw [← nsmul_eq_mul, ← phase_nsmul]
  constructor
  · intro h
    exact phase_ext fun x => (h x).trans (by simp [phase,UnitAddTorus.mFourier])
  · intro h x
    rw [h]
    simp [phase,UnitAddTorus.mFourier]

theorem torsion_iff (θ : UnitAddTorus (Axis F)) :
    IsOfFinAddOrder θ ↔ conductor θ ≠ ⊥ := by
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  constructor
  · rintro ⟨n,hn,he⟩ h0
    have hu := (natCast_mem θ n).mpr he
    rw [h0,Submodule.mem_bot] at hu
    exact Nat.cast_ne_zero.mpr hn.ne' hu
  · intro h
    exact ⟨Ideal.absNorm (conductor θ),
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h),
      (natCast_mem θ _).mp (Ideal.absNorm_mem _)⟩

/-- The disjoint union over all nonzero integral conductor ideals. -/
def torsionEquiv (F : Type) [Field F] [NumberField F] :
    (Σ q : {q : Ideal (𝓞 F) // q ≠ ⊥},
      {χ : AddChar (𝓞 F ⧸ q.val) ℂ // ExactLevel.Exact χ}) ≃
      {θ : UnitAddTorus (Axis F) // IsOfFinAddOrder θ} :=
  (Equiv.sigmaCongrRight fun q => exactEquiv q.property).trans
    (Equiv.sigmaSubtypeFiberEquivSubtype conductor (torsion_iff (F := F)))

theorem torsionEquiv_apply (hq : q ≠ ⊥) (χ : AddChar (𝓞 F ⧸ q) ℂ)
    (hχ : ExactLevel.Exact χ) :
    (torsionEquiv F ⟨⟨q,hq⟩,⟨χ,hχ⟩⟩).val = center hq χ := rfl

theorem of_torsion (θ : UnitAddTorus (Axis F)) (h : IsOfFinAddOrder θ) :
    ∃ (hq : conductor θ ≠ ⊥), ∃! χ : AddChar (𝓞 F ⧸ conductor θ) ℂ,
       ExactLevel.Exact χ ∧ center hq χ = θ := by
  have hq := (torsion_iff θ).mp h
  refine ⟨hq,character θ le_rfl,⟨exact_character θ rfl,center_character hq θ le_rfl⟩,?_⟩
  exact fun _ hχ => center_injective hq (hχ.2.trans (center_character hq θ le_rfl).symm)

end TorusExact
#print axioms TorusExact.conductor_center
#print axioms TorusExact.le_conductor_iff
#print axioms TorusExact.character_apply
#print axioms TorusExact.center_character
#print axioms TorusExact.exact_character
#print axioms TorusExact.exactEquiv
#print axioms TorusExact.natCast_mem
#print axioms TorusExact.torsion_iff
#print axioms TorusExact.torsionEquiv
#print axioms TorusExact.levelEquiv
#print axioms TorusExact.level_card
#print axioms TorusExact.exact_card_le
#print axioms TorusExact.torsionEquiv_apply
#print axioms TorusExact.of_torsion
