import TorusSeparation
import TorusBox
import TorusSum

/-!
# Haar integration over translated boxes at all small exact conductors

Each exact center belongs to a unique conductor. Quantitative separation
makes the images of the parameter box disjoint at the small levels. The
scaled integral over the union therefore equals the integral of the sum
of all translated evaluations, with the same normalization as inversion.
-/
noncomputable section
open NumberField WeightFive.FourierCount TorusExact TorusSum Finset Real Filter MeasureTheory
open scoped Classical
namespace TorusUnion

variable {F : Type} [Field F] [NumberField F] {V : Finset (Ideal (𝓞 F))}

abbrev Index (hV : ∀ q ∈ V, q ≠ ⊥) :=
  Σ q : ↥V, ↥(finiteCenters (hV q.val q.property))

def point {hV : ∀ q ∈ V, q ≠ ⊥} (i : Index hV) : UnitAddTorus (Axis F) := i.2.val

theorem exact_level {hV : ∀ q ∈ V, q ≠ ⊥} (i : Index hV) :
    conductor (point i) = i.1.val :=
  (mem_finiteCenters _ _).mp i.2.property

theorem injective (hV : ∀ q ∈ V, q ≠ ⊥) : Function.Injective (point (hV := hV)) := by
  rintro ⟨q,θ⟩ ⟨r,φ⟩ he
  have hqr : q = r := Subtype.ext
    ((exact_level (hV := hV) ⟨q,θ⟩).symm.trans
      ((congrArg conductor he).trans (exact_level (hV := hV) ⟨r,φ⟩)))
  subst r
  have hθ : θ = φ := Subtype.ext he
  subst φ
  rfl

def arc {hV : ∀ q ∈ V, q ≠ ⊥} (Y b : ℝ) (t : ℕ) (i : Index hV) :=
  TorusBox.scaled (point i) Y '' CenterIntegral.box (Axis F) b t

def region (hV : ∀ q ∈ V, q ≠ ⊥) (Y b : ℝ) (t : ℕ) :=
  ⋃ i : Index hV, arc Y b t i

theorem compact_arc {hV : ∀ q ∈ V, q ≠ ⊥} (Y b : ℝ) (t : ℕ) (i : Index hV) :
    IsCompact (arc Y b t i) :=
  isCompact_Icc.image (TorusBox.continuous_scaled _ _)

theorem compact (hV : ∀ q ∈ V, q ≠ ⊥) (Y b : ℝ) (t : ℕ) :
    IsCompact (region hV Y b t) := isCompact_iUnion (compact_arc Y b t)

theorem measurable (hV : ∀ q ∈ V, q ≠ ⊥) (Y b : ℝ) (t : ℕ) :
    MeasurableSet (region hV Y b t) := (compact hV Y b t).measurableSet

theorem disjoint (hV : ∀ q ∈ V, q ≠ ⊥) {Y b X : ℝ} {t : ℕ} (hx : 1 ≤ X)
    (hy : 0 < Y) (hgap : 2*exp (b*t)*X^2 < Y)
    (hN : ∀ q ∈ V, (Ideal.absNorm q : ℝ) ≤ X) :
    Pairwise fun i j : Index hV => Disjoint (arc Y b t i) (arc Y b t j) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro _ ⟨β,hβ,rfl⟩ ⟨γ,hγ,he⟩
  have ne (k : Index hV) : conductor (point k) ≠ ⊥ := by
    rw [exact_level]
    exact hV _ k.1.property
  have size (k : Index hV) : (Ideal.absNorm (conductor (point k)) : ℝ) ≤ X := by
    rw [exact_level]
    exact hN _ k.1.property
  have heq := TorusSeparation.unique hx (exp_pos _).le hy hgap (ne i) (size i)
    (ne j) (size j) (β := β) (γ := γ)
    (fun l => abs_le.mpr ⟨hβ.1 l,hβ.2 l⟩) (fun l => abs_le.mpr ⟨hγ.1 l,hγ.2 l⟩) he.symm
  exact hij (injective hV heq.1)

theorem sum (hV : ∀ q ∈ V, q ≠ ⊥) (f : UnitAddTorus (Axis F) → ℂ) :
    (∑ i : Index hV, f (point i)) =
      ∑ q : ↥V, ∑ θ ∈ finiteCenters (hV q.val q.property), f θ := by
  rw [Fintype.sum_sigma]
  exact sum_congr rfl fun q _ => sum_coe_sort _ f

theorem integral (hV : ∀ q ∈ V, q ≠ ⊥) {Y b : ℝ} {t : ℕ} (hy : 0 < Y)
    (hs : 2*exp (b*t) < Y)
    (hd : Pairwise fun i j : Index hV => Disjoint (arc Y b t i) (arc Y b t j))
    (f : UnitAddTorus (Axis F) → ℂ) (hf : Continuous f) :
    (Y ^ Fintype.card (Axis F)) • (∫ α in region hV Y b t, f α ∂prob (Axis F)) =
      ∫ β in CenterIntegral.box (Axis F) b t, ∑ q : ↥V,
        ∑ θ ∈ finiteCenters (hV q.val q.property), f (TorusBox.scaled θ Y β) := by
  have hi : Integrable f (prob (Axis F)) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm (i : Index hV) := (compact_arc Y b t i).measurableSet
  have hb : ∀ x ∈ CenterIntegral.box (Axis F) b t, ∀ j, |x j| < Y/2 := by
    intro x hx j
    exact lt_of_le_of_lt (abs_le.mpr ⟨hx.1 j,hx.2 j⟩) (by linarith)
  have hf' (i : Index hV) :
      IntegrableOn (fun β => f (TorusBox.scaled (point i) Y β))
        (CenterIntegral.box (Axis F) b t) :=
    (hf.comp (TorusBox.continuous_scaled _ _)).continuousOn.integrableOn_compact isCompact_Icc
  rw [region, integral_iUnion_fintype hm hd (fun _ => hi.integrableOn), Finset.smul_sum]
  calc
    _ = ∑ i : Index hV, ∫ β in CenterIntegral.box (Axis F) b t, f (TorusBox.scaled (point i) Y β) :=
      sum_congr rfl fun i _ => TorusBox.integral_scaled (point i) hy measurableSet_Icc hb f hf
    _ = ∫ β in CenterIntegral.box (Axis F) b t, ∑ i : Index hV, f (TorusBox.scaled (point i) Y β) :=
      (integral_finset_sum univ (fun i _ => hf' i)).symm
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun β => sum hV (fun θ => f (TorusBox.scaled θ Y β))

theorem eventual (F : Type) [Field F] [NumberField F] {K : ℝ} (hK : 0 ≤ K) (b : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ Y : ℝ, TileScales.height t ≤ Y →
      ∀ (V : Finset (Ideal (𝓞 F))) (hV : ∀ q ∈ V, q ≠ ⊥),
      (∀ q ∈ V, (Ideal.absNorm q : ℝ) ≤ exp (K*t)) →
      ∀ f : UnitAddTorus (Axis F) → ℂ, Continuous f →
      (Y ^ Fintype.card (Axis F)) • (∫ α in region hV Y b t, f α ∂prob (Axis F)) =
        ∫ β in CenterIntegral.box (Axis F) b t, ∑ q : ↥V,
          ∑ θ ∈ finiteCenters (hV q.val q.property), f (TorusBox.scaled θ Y β) := by
  filter_upwards [TorusSeparation.gap K b] with t ht Y hy V hV hn
  have hY : 0 < Y := lt_of_lt_of_le (exp_pos _) hy
  have hx : 1 ≤ exp (K*t) := one_le_exp_iff.mpr (mul_nonneg hK (Nat.cast_nonneg _))
  have hs : 2*exp (b*t) < Y :=
    lt_of_le_of_lt (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hx)) (ht.trans_le hy)
  exact integral hV hY hs (disjoint hV hx hY (ht.trans_le hy) hn)

end TorusUnion
#print axioms TorusUnion.exact_level
#print axioms TorusUnion.injective
#print axioms TorusUnion.compact_arc
#print axioms TorusUnion.compact
#print axioms TorusUnion.measurable
#print axioms TorusUnion.disjoint
#print axioms TorusUnion.sum
#print axioms TorusUnion.integral
#print axioms TorusUnion.eventual
