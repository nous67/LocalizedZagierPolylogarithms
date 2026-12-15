import MajorArc

/-!
# Small-prime candidates are already on the major arcs

If every prime of a candidate is small, all prescribed rough elements
are units modulo that candidate. Stripping these factors leaves only
the auxiliary ideal and the three fixed coefficients. A single extra
power of exp(t) absorbs their fixed norm, uniformly in the assignment.
-/
noncomputable section
open NumberField Finset Real Filter WeightFive.FourierCount
open scoped Classical

namespace SmallDivisor
open MainData CenterFamily CoeffBound TileScales ArcTest

variable {F : Type} [Field F] [NumberField F] {C : Type*}

/-- Strip all three products. Overlaps between the label sets are harmless. -/
theorem strip {W : ℝ} {q D : Ideal (𝓞 F)} (hq : q ≠ ⊥) (hs : ¬ Large W q)
    (a b c : 𝓞 F) (A B E : Finset C) (u : C → 𝓞 F)
    (hu : ∀ j ∈ A ∪ B ∪ E, RoughPrime.rough F W (u j))
    (hd : q ∣ D * Ideal.span {freeze a A u} * Ideal.span {freeze b B u} *
      Ideal.span {freeze c E u}) :
    q ∣ D * Ideal.span {a*b*c} := by
  have hc (T : Finset C) (ht : T ⊆ A ∪ B ∪ E) :
      IsCoprime q (∏ j ∈ T, Ideal.span {u j}) :=
    IsCoprime.prod_right fun j hj => (ArcCutoff.coprime F hq hs (hu j (ht hj))).symm
  have h := ((hc A (subset_union_left.trans subset_union_left)).mul_right
    (hc B (subset_union_right.trans subset_union_left))).mul_right (hc E subset_union_right)
  apply h.dvd_of_dvd_mul_right
  simp only [freeze,FrozenCoefficients.span] at hd
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton]
  exact hd.trans (dvd_of_eq (by ac_rfl))

theorem finite (d : Coeff F) (A B E : Finset C) (u : C → 𝓞 F)
    {W X : ℝ} {V : Finset (Ideal (𝓞 F))}
    (hu : ∀ j ∈ A ∪ B ∪ E, RoughPrime.rough F W (u j))
    (hc : Candidates X V (freeze d.a A u) (freeze d.b B u) (freeze d.c E u))
    (q : Ideal (𝓞 F)) (hv : q ∈ V) (hs : ¬ Large W q) :
    (Ideal.absNorm q : ℝ) ≤ X * Ideal.absNorm (Ideal.span {d.a*d.b*d.c}) := by
  obtain ⟨hq,D,hD,hn,hd⟩ := hc q hv
  have h := strip hq hs d.a d.b d.c A B E u hu hd
  have hnz : D * Ideal.span {d.a*d.b*d.c} ≠ ⊥ :=
    mul_ne_zero hD (mt Ideal.span_singleton_eq_bot.mp d.ne)
  have hp := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hnz)
  have hle := Nat.le_of_dvd hp (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp h))
  refine (Nat.cast_le (α := ℝ) |>.mpr hle).trans ?_
  rw [map_mul,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _)

/-- Uniform in all three prescribed products, the finite set of candidates,
and the exponent B, subject only to the indicated auxiliary cutoff. -/
theorem bound (d : Coeff F) (B : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ (A E G : Finset C) (u : C → 𝓞 F) (V : Finset (Ideal (𝓞 F))),
      (∀ j ∈ A ∪ E ∪ G, RoughPrime.rough F (exp ((t:ℝ)^2)) (u j)) →
      Candidates (exp ((B-1)*t)) V (freeze d.a A u) (freeze d.b E u) (freeze d.c G u) →
      ∀ q ∈ V, ¬ Large (exp ((t:ℝ)^2)) q → (Ideal.absNorm q : ℝ) ≤ exp (B*t) := by
  have hlarge : ∀ᶠ t : ℕ in atTop, (Ideal.absNorm (Ideal.span {d.a*d.b*d.c}) : ℝ) ≤ t :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop _)
  filter_upwards [hlarge] with t ht A E G u V hu hc q hv hs
  have hm := ht.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  refine (finite d A E G u hu hc q hv hs).trans
    ((mul_le_mul_of_nonneg_left hm (exp_pos _).le).trans_eq ?_)
  rw [← exp_add,sub_mul,one_mul,sub_add_cancel]

/-- Increasing the set of conductor ideals increases the corresponding
union of translated boxes, with no separation hypothesis. -/
theorem region_mono {U V : Finset (Ideal (𝓞 F))}
    (hU : ∀ q ∈ U, q ≠ ⊥) (hV : ∀ q ∈ V, q ≠ ⊥)
    (h : U ⊆ V) (Y b : ℝ) (t : ℕ) :
    TorusUnion.region hU Y b t ⊆ TorusUnion.region hV Y b t := by
  intro α hα
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hα
  let j : TorusUnion.Index hV := ⟨⟨i.1.val,h i.1.property⟩, i.2⟩
  exact Set.mem_iUnion.mpr ⟨j,hi⟩

def small (V : Finset (Ideal (𝓞 F))) (t : ℕ) :=
  V.filter fun q => ¬ Large (exp ((t:ℝ)^2)) q

variable [Fintype C] {P : GlobalSieve.Family (Axis F) C}
    {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}

theorem subset_initial (hg : FrozenLaws.Good F P S w) (d : Coeff F) (B : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ {X : ℝ} (e : Choice d (S t) X) (V : Finset (Ideal (𝓞 F))),
      Candidates (exp ((B-1)*t)) V (freeze d.a e.A e.u) (freeze d.b e.B e.u)
        (freeze d.c e.D e.u) →
      small V t ⊆ initial F (exp (B*t)) := by
  filter_upwards [hg 0 0 le_rfl le_rfl, bound (C := C) d B] with t ht h X e V hc
  intro q hq
  obtain ⟨hv,hs⟩ := mem_filter.mp hq
  have hu (j) (hj : j ∈ e.A ∪ e.B ∪ e.D) :=
    (ht.1.valid j _ (e.retained j hj)).2.1
  exact (mem_initial F _ q).mpr ⟨(hc q hv).1,h e.A e.B e.D e.u V hu hc q hv hs⟩

theorem region_subset (hg : FrozenLaws.Good F P S w) (d : Coeff F) (B : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ {X : ℝ} (e : Choice d (S t) X) (V : Finset (Ideal (𝓞 F)))
      (hc : Candidates (exp ((B-1)*t)) V (freeze d.a e.A e.u) (freeze d.b e.B e.u)
        (freeze d.c e.D e.u)) (r : ℕ) (b : ℝ),
      TorusUnion.region (V := small V t) (fun q hq => (hc q (mem_filter.mp hq).1).1)
        (height t ^ r) b t ⊆ MajorArc.region F r B b t := by
  filter_upwards [subset_initial hg d B] with t ht X e V hc r b
  exact region_mono _ _ (ht e V hc) _ _ _

/-- Every candidate arc reaching outside the major arcs must have
a prime divisor above the roughness cutoff. -/
theorem large_of_outside (hg : FrozenLaws.Good F P S w) (d : Coeff F) (B : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ {X : ℝ} (e : Choice d (S t) X) (V : Finset (Ideal (𝓞 F)))
      (hc : Candidates (exp ((B-1)*t)) V (freeze d.a e.A e.u) (freeze d.b e.B e.u)
        (freeze d.c e.D e.u)) (r : ℕ) (b : ℝ)
      (i : TorusUnion.Index (V := V) (fun q hq => (hc q hq).1))
      (α : UnitAddTorus (Axis F)), α ∈ TorusUnion.arc (height t ^ r) b t i →
      α ∉ MajorArc.region F r B b t → Large (exp ((t:ℝ)^2)) i.1.val := by
  filter_upwards [region_subset hg d B] with t ht X e V hc r b i α hα hnot
  by_contra hs
  have hi : i.1.val ∈ small V t := mem_filter.mpr ⟨i.1.property,hs⟩
  let j : TorusUnion.Index (V := small V t) (fun q hq => (hc q (mem_filter.mp hq).1).1) :=
    ⟨⟨i.1.val,hi⟩,i.2⟩
  exact hnot (ht e V hc r b (Set.mem_iUnion.mpr ⟨j,hα⟩))

end SmallDivisor
#print axioms SmallDivisor.strip
#print axioms SmallDivisor.finite
#print axioms SmallDivisor.bound
#print axioms SmallDivisor.region_mono
#print axioms SmallDivisor.subset_initial
#print axioms SmallDivisor.region_subset
#print axioms SmallDivisor.large_of_outside
