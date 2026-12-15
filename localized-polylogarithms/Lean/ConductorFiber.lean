import ConductorImage

/-!
# Fibres of additive characters under multiplication

Disjointness of three coefficient ideals gives a rigidity property
for four characters. For a single coefficient the fibre size is at
most the norm of the common gcd, even with varying source moduli.
-/
noncomputable section
open NumberField Finset
open scoped Classical

namespace ConductorFiber

section
variable {R : Type*} [CommRing R] {q : Ideal R} {a b c : R}

theorem separate (hab : IsCoprime a b) {x y : AddChar (R ⧸ q) ℂ}
    (ha : ∀ t, x (Ideal.Quotient.mk q (a*t)) = y (Ideal.Quotient.mk q (a*t)))
    (hb : ∀ t, x (Ideal.Quotient.mk q (b*t)) = y (Ideal.Quotient.mk q (b*t))) : x = y := by
  obtain ⟨u,v,h⟩ := hab
  ext z
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective z
  have ht : t = a*(u*t) + b*(v*t) := by
    calc
      t = (u*a+v*b)*t := by rw [h, one_mul]
      _ = _ := by ring
  rw [ht, map_add, x.map_add_eq_mul, y.map_add_eq_mul, ha, hb]

theorem triangle (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    {x x' y y' : AddChar (R ⧸ q) ℂ}
    (h1 : ∀ t, x (Ideal.Quotient.mk q (a*t)) = x' (Ideal.Quotient.mk q (a*t)))
    (h2 : ∀ t, y (Ideal.Quotient.mk q (a*t)) = y' (Ideal.Quotient.mk q (a*t)))
    (h3 : ∀ t, x (Ideal.Quotient.mk q (b*t)) = y (Ideal.Quotient.mk q (b*t)))
    (h4 : ∀ t, x' (Ideal.Quotient.mk q (c*t)) = y' (Ideal.Quotient.mk q (c*t))) :
    x = y ∧ x' = y' := by
  have hxy : x = y := by
    refine separate (hab.symm.mul_right hbc) h3 ?_
    intro t
    rw [mul_assoc, h1, h2, mul_left_comm a c t, h4]
  refine ⟨hxy, separate hac ?_ h4⟩
  intro t
  rw [← h1, ← h2, hxy]

/-- Descent to an ideal on which the character vanishes. -/
theorem lift (χ : AddChar R ℂ) (hχ : ∀ x ∈ q, χ x = 1) :
    ∃ η : AddChar (R ⧸ q) ℂ, ∀ x, η (Ideal.Quotient.mk q x) = χ x := by
  let s := Function.surjInv (Ideal.Quotient.mk_surjective (I := q))
  have hs (x) : χ (s (Ideal.Quotient.mk q x)) = χ x := by
    have he : Ideal.Quotient.mk q (s (Ideal.Quotient.mk q x)) = Ideal.Quotient.mk q x :=
      Function.surjInv_eq _ _
    have hv := hχ _ (Ideal.Quotient.eq.mp he)
    rw [← sub_add_cancel (s (Ideal.Quotient.mk q x)) x, χ.map_add_eq_mul, hv, one_mul]
  refine ⟨⟨fun x => χ (s x), ?_, ?_⟩, hs⟩
  · simpa using hs 0
  · intro x y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
    simp only [← map_add, hs, χ.map_add_eq_mul]

end

variable {F : Type} [Field F] [NumberField F]

/-- A fibre of characters whose pairwise differences vanish on g. -/
theorem count {α : Type*} (T : Finset α) (c : α → AddChar (𝓞 F) ℂ)
    (hi : Set.InjOn c T) {g : Ideal (𝓞 F)} (hg : g ≠ ⊥)
    (hk : ∀ i ∈ T, ∀ j ∈ T, ∀ x ∈ g, (c i - c j) x = 1) :
    T.card ≤ Ideal.absNorm g := by
  obtain h|⟨j,hj⟩ := T.eq_empty_or_nonempty
  · simp [h]
  letI : Finite (𝓞 F ⧸ g) := (Ideal.absNorm_ne_zero_iff g).mp (mt Ideal.absNorm_eq_zero_iff.mp hg)
  letI : Fintype (𝓞 F ⧸ g) := Fintype.ofFinite _
  choose η hη using fun i : ↥T => lift (c i.val - c j) (hk i.val i.property j hj)
  have hin : Function.Injective η := by
    intro x y he
    apply Subtype.ext
    suffices hv : c x.val - c j = c y.val - c j from
      hi x.property y.property (sub_left_injective hv)
    ext t
    rw [← hη x, ← hη y, he]
  have hle := Fintype.card_le_of_injective η hin
  rw [Fintype.card_coe, AddChar.card_eq, ← Nat.card_eq_fintype_card] at hle
  exact hle

/-- For a common gcd, intersecting two moduli preserves the gcd. -/
theorem gcd_inter {g I J A : Ideal (𝓞 F)} (hg : g ≠ ⊥)
    (hi : I ⊔ A = g) (hj : J ⊔ A = g) :
    (I ⊓ J) ⊔ A = g := by
  have hi' : I ≤ g := hi ▸ le_sup_left
  have hj' : J ≤ g := hj ▸ le_sup_left
  have ha : A ≤ g := hi ▸ le_sup_right
  refine le_antisymm (sup_le (inf_le_left.trans hi') ha) ?_
  rw [← Ideal.dvd_iff_le, ← mul_dvd_mul_iff_left (show g ≠ 0 from hg), Ideal.dvd_iff_le]
  calc
    g * g = I * J ⊔ I * A ⊔ A * g := by
      calc
        _ = (I ⊔ A)*g := by rw [hi]
        _ = I*g ⊔ A*g := Ideal.sup_mul _ _ _
        _ = _ := by rw [← Ideal.mul_sup, hj]
    _ ≤ g * ((I ⊓ J) ⊔ A) := by
      rw [Ideal.mul_sup, ← Ideal.sup_mul_inf, mul_comm A g]
      exact sup_le (sup_le ((Ideal.mul_mono_left (sup_le hi' hj')).trans
        le_sup_left) ((Ideal.mul_mono_left hi').trans le_sup_right)) le_sup_right

/-- Fibres with varying moduli and a common gcd. No primitivity
assumption is required when the characters on the original ring are distinct. -/
theorem varying {α : Type*} (T : Finset α) (c : α → AddChar (𝓞 F) ℂ)
    (hi : Set.InjOn c T) (a : 𝓞 F) {g : Ideal (𝓞 F)} (hg : g ≠ ⊥)
    (q : α → Ideal (𝓞 F)) (hq : ∀ i ∈ T, q i ⊔ Ideal.span {a} = g)
    (hk : ∀ i ∈ T, ∀ x ∈ q i, c i x = 1)
    (he : ∀ i ∈ T, ∀ j ∈ T, ∀ x, c i (a*x) = c j (a*x)) :
    T.card ≤ Ideal.absNorm g := by
  apply count T c hi hg
  intro i hi' j hj x hx
  rw [← gcd_inter hg (hq i hi') (hq j hj)] at hx
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hv
  have ht : c i (u+a*y) = c j (u+a*y) := by
    rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, hk i hi' u hu.1, hk j hj u hu.2,
      he i hi' j hj]
  rw [AddChar.sub_apply, ht, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

theorem bound {q : Ideal (𝓞 F)} (hq : q ≠ ⊥) (a : 𝓞 F) {r : Ideal (𝓞 F)}
    (ψ : AddChar (𝓞 F ⧸ r) ℂ) (T : Finset (AddChar (𝓞 F ⧸ q) ℂ))
    (ht : ∀ χ ∈ T, ∀ x : 𝓞 F, χ (Ideal.Quotient.mk q (a*x)) = ψ (Ideal.Quotient.mk r x)) :
    T.card ≤ Ideal.absNorm (q ⊔ Ideal.span {a}) := by
  let c := fun χ : AddChar (𝓞 F ⧸ q) ℂ =>
    χ.compAddMonoidHom (Ideal.Quotient.mk q).toAddMonoidHom
  refine varying T c ?_ a (ne_bot_of_le_ne_bot hq le_sup_left) (fun _ => q)
    (fun _ _ => rfl) ?_ ?_
  · intro χ _ η _ he
    ext z
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact DFunLike.congr_fun he x
  · intro χ _ x hx
    change χ (Ideal.Quotient.mk q x) = 1
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, AddChar.map_zero_eq_one]
  · intro χ hχ η hη x
    exact (ht χ hχ x).trans (ht η hη x).symm

open ConductorImage

theorem descend_bound {q r : Ideal (𝓞 F)} (hq : q ≠ ⊥) (a : 𝓞 F)
    (h : q = (q ⊔ Ideal.span {a}) * r) (ψ : AddChar (𝓞 F ⧸ r) ℂ)
    (S : Finset (AddChar (𝓞 F ⧸ q) ℂ)) :
    (S.filter fun χ => descend a h χ = ψ).card ≤ Ideal.absNorm (q ⊔ Ideal.span {a}) := by
  refine bound hq a ψ _ ?_
  intro χ hχ x
  rw [← descend_apply a h, (mem_filter.mp hχ).2]

theorem indexed {q r : Ideal (𝓞 F)} (hq : q ≠ ⊥) (a : 𝓞 F)
    (h : q = (q ⊔ Ideal.span {a}) * r) {I : Type*} [Fintype I]
    (c : I → AddChar (𝓞 F ⧸ q) ℂ) (hc : Function.Injective c)
    (ψ : AddChar (𝓞 F ⧸ r) ℂ) :
    (univ.filter fun i => descend a h (c i) = ψ).card ≤ Ideal.absNorm (q ⊔ Ideal.span {a}) := by
  rw [← card_image_of_injective _ hc]
  refine bound hq a ψ _ ?_
  intro χ hχ x
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hχ
  rw [← descend_apply a h, (mem_filter.mp hi).2]

omit [NumberField F] in
theorem triangle_descend {q r s t : Ideal (𝓞 F)} {a b c : 𝓞 F}
    (ha : q = (q ⊔ Ideal.span {a}) * r) (hb : q = (q ⊔ Ideal.span {b}) * s)
    (hc : q = (q ⊔ Ideal.span {c}) * t)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    {x x' y y' : AddChar (𝓞 F ⧸ q) ℂ}
    (h1 : descend a ha x = descend a ha x') (h2 : descend a ha y = descend a ha y')
    (h3 : descend b hb x = descend b hb y) (h4 : descend c hc x' = descend c hc y') :
    x = y ∧ x' = y' :=
  triangle hab hac hbc (fun z => DFunLike.congr_fun h1 (Ideal.Quotient.mk r z))
    (fun z => DFunLike.congr_fun h2 (Ideal.Quotient.mk r z))
    (fun z => DFunLike.congr_fun h3 (Ideal.Quotient.mk s z))
    (fun z => DFunLike.congr_fun h4 (Ideal.Quotient.mk t z))

end ConductorFiber
#print axioms ConductorFiber.triangle
#print axioms ConductorFiber.count
#print axioms ConductorFiber.gcd_inter
#print axioms ConductorFiber.varying
#print axioms ConductorFiber.bound
#print axioms ConductorFiber.descend_bound
#print axioms ConductorFiber.indexed
#print axioms ConductorFiber.triangle_descend
