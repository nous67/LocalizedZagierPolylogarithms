import MainData

/-!
# The complete family of admissible conductors

The norm of every candidate is bounded by the cutoff times the norm of
the product of the three prescribed principal ideals. Filtering this
finite norm interval gives a canonical choice containing every allowed
conductor. The prescribed values outside the three label sets are unused.
-/
noncomputable section
open NumberField Finset MainData CenterFamily
open scoped Classical

namespace AllCandidates

variable {F : Type} [Field F] [NumberField F] {C : Type*}
    {a b c : 𝓞 F} {X : ℝ}

def V (X : ℝ) (a b c : 𝓞 F) : Finset (Ideal (𝓞 F)) :=
  (TileIndex.moduli F (X * Ideal.absNorm (Ideal.span {a} * Ideal.span {b} * Ideal.span {c}))).filter
    fun q => ∃ J : Ideal (𝓞 F), J ≠ ⊥ ∧ (Ideal.absNorm J : ℝ) ≤ X ∧
      q ∣ J * Ideal.span {a} * Ideal.span {b} * Ideal.span {c}

theorem mem (hX : 0 < X) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (q : Ideal (𝓞 F)) :
    q ∈ V X a b c ↔ q ≠ ⊥ ∧ ∃ J : Ideal (𝓞 F), J ≠ ⊥ ∧ (Ideal.absNorm J : ℝ) ≤ X ∧
      q ∣ J * Ideal.span {a} * Ideal.span {b} * Ideal.span {c} := by
  let M : Ideal (𝓞 F) := Ideal.span {a} * Ideal.span {b} * Ideal.span {c}
  have hM : M ≠ ⊥ :=
    mul_ne_zero (mul_ne_zero (mt Ideal.span_singleton_eq_bot.mp ha)
      (mt Ideal.span_singleton_eq_bot.mp hb)) (mt Ideal.span_singleton_eq_bot.mp hc)
  have hN : 0 < (Ideal.absNorm M : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hM))
  rw [V,mem_filter,TileIndex.mem F (mul_pos hX hN)]
  refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
  obtain ⟨J,hJ,hj,hd⟩ := h.2
  have hdiv : q ∣ J*M := hd.trans (dvd_of_eq (by unfold M; ac_rfl))
  have hn : 0 < Ideal.absNorm (J*M) :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (mul_ne_zero hJ hM))
  refine (Nat.cast_le.mpr (Nat.le_of_dvd hn (map_dvd Ideal.absNorm hdiv))).trans ?_
  rw [map_mul,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right hj hN.le

theorem cover (hX : 0 < X) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (q : Ideal (𝓞 F)) (hq : q ≠ ⊥) (hn : (Ideal.absNorm q : ℝ) ≤ X) :
    q ∈ V X a b c :=
  (mem hX ha hb hc q).mpr ⟨hq,q,hq,hn,dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _⟩

variable {S : C → Finset (𝓞 F)} {A B D : Finset C} {u : C → 𝓞 F}

theorem frozen_ne (d : Coeff F) (hS : ∀ j, ∀ x ∈ S j, x ≠ 0)
    (hu : ∀ j ∈ A ∪ B ∪ D, u j ∈ S j) :
    freeze d.a A u ≠ 0 ∧ freeze d.b B u ≠ 0 ∧ freeze d.c D u ≠ 0 := by
  obtain ⟨hab,hc⟩ := mul_ne_zero_iff.mp d.ne
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hab
  have h := fun j hj => hS j _ (hu j hj)
  exact ⟨mul_ne_zero ha (prod_ne_zero_iff.mpr fun j hj =>
      h j (mem_union_left _ (mem_union_left _ hj))),
    mul_ne_zero hb (prod_ne_zero_iff.mpr fun j hj =>
      h j (mem_union_left _ (mem_union_right _ hj))),
    mul_ne_zero hc (prod_ne_zero_iff.mpr fun j hj => h j (mem_union_right _ hj))⟩

variable (d : Coeff F) (hS : ∀ j, ∀ x ∈ S j, x ≠ 0) (hX : 0 < X)
    (hab : Disjoint A B) (hac : Disjoint A D) (hbc : Disjoint B D)
    (hu : ∀ j ∈ A ∪ B ∪ D, u j ∈ S j)

include hS hX hab hac hbc hu

def full : Choice d S X where
  A := A
  B := B
  D := D
  u := u
  V := V X (freeze d.a A u) (freeze d.b B u) (freeze d.c D u)
  ab := hab
  ac := hac
  bc := hbc
  retained := hu
  cover := by
    obtain ⟨ha,hb,hc⟩ := frozen_ne d hS hu
    exact cover hX ha hb hc
  allowed := by
    obtain ⟨ha,hb,hc⟩ := frozen_ne d hS hu
    exact fun q hq => (mem hX ha hb hc q).mp hq

theorem mem_full (q : Ideal (𝓞 F)) :
    q ∈ (full d hS hX hab hac hbc hu).V ↔ q ≠ ⊥ ∧
      ∃ J : Ideal (𝓞 F), J ≠ ⊥ ∧ (Ideal.absNorm J : ℝ) ≤ X ∧
        q ∣ J * Ideal.span {freeze d.a A u} * Ideal.span {freeze d.b B u} *
          Ideal.span {freeze d.c D u} := by
  obtain ⟨ha,hb,hc⟩ := frozen_ne d hS hu
  exact mem hX ha hb hc q

theorem exists_choice :
    ∃ e : Choice d S X, e.A = A ∧ e.B = B ∧ e.D = D ∧ e.u = u ∧
      ∀ q : Ideal (𝓞 F), q ∈ e.V ↔ q ≠ ⊥ ∧
        ∃ J : Ideal (𝓞 F), J ≠ ⊥ ∧ (Ideal.absNorm J : ℝ) ≤ X ∧
          q ∣ J * Ideal.span {freeze d.a A u} * Ideal.span {freeze d.b B u} *
            Ideal.span {freeze d.c D u} :=
  ⟨full d hS hX hab hac hbc hu,rfl,rfl,rfl,rfl,mem_full d hS hX hab hac hbc hu⟩

theorem maximal (e : Choice d S X) (hA : e.A = A) (hB : e.B = B) (hD : e.D = D)
    (he : e.u = u) : e.V ⊆ (full d hS hX hab hac hbc hu).V := by
  intro q hq
  apply (mem_full d hS hX hab hac hbc hu q).mpr
  simpa only [hA,hB,hD,he] using e.allowed q hq

omit hS hX hab hac hbc hu in
/-- Below norm one the complete family is empty. At and above one, every
admissible choice contains at least the unit ideal. -/
theorem nonempty_iff {d : Coeff F} (e : Choice d S X) : e.V.Nonempty ↔ 1 ≤ X := by
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨_,J,hJ,hn,_⟩ := e.allowed q hq
    have hj : 1 ≤ Ideal.absNorm J := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hJ)
    exact (show (1:ℝ) ≤ Ideal.absNorm J by exact_mod_cast hj).trans hn
  · intro h
    exact ⟨1,e.cover 1 one_ne_zero (by simpa only [map_one,Nat.cast_one] using h)⟩

end AllCandidates

#print axioms AllCandidates.mem
#print axioms AllCandidates.cover
#print axioms AllCandidates.frozen_ne
#print axioms AllCandidates.full
#print axioms AllCandidates.mem_full
#print axioms AllCandidates.exists_choice
#print axioms AllCandidates.maximal
#print axioms AllCandidates.nonempty_iff
