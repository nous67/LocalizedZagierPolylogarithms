import RealQuadratic
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Rat

/-!
# Transport of special values in equal regulator rank

At a fixed weight the two fields need only have the same order of vanishing.
If their zeta functions differ by a germ continuous at 1-n with rational
value there, the same candidate volume works for both fields. Nonvanishing
of the rational multiplier follows from the two leading term theorems.
-/
noncomputable section
namespace ZagierBridge
open Filter NumberField NumberField.InfinitePlace Module
open TauCeti.LFunctions TauCeti.Multiquadratic
open NumberField.QuadraticField (isFundamentalDiscr_discr)
open scoped Topology Classical

variable (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] {n : ℕ}

theorem limit_at_negative (hn : 2 ≤ n) :
    dedekindZetaCLeadingCoeff F n ≠ 0 ∧
    Tendsto (fun s => dedekindZetaC F s / (s - (1 - n)) ^ places F n)
      (𝓝[≠] (1 - (n : ℂ))) (𝓝 (dedekindZetaCLeadingCoeff F n : ℂ)) := by
  have h := dedekindZeta_continuation_leadingTerm F hn
    (Z := dedekindZetaC F) (fun _ h => analyticAt_dedekindZetaC F h)
      (fun _ h => dedekindZetaC_eq_dedekindZeta F h)
  dsimp only at h
  rw [tate_rank F hn] at h
  exact ⟨h.2.2.1,h.2.2.2.1⟩

theorem volume_transfer (hn : 2 ≤ n) (hr : places F n = places K n)
    {g : ℂ → ℂ} (hc : ContinuousAt g (1 - (n : ℂ)))
    (hz : ∀ᶠ s in 𝓝[≠] (1 - (n : ℂ)), dedekindZetaC F s = dedekindZetaC K s * g s)
    (hq : ∃ q : ℚ, g (1 - n) = q) (V : ℝ) :
    ZetaVolume F n V ↔ ZetaVolume K n V := by
  obtain ⟨q,hq⟩ := hq
  obtain ⟨hne,hf⟩ := limit_at_negative F hn
  have hk := (limit_at_negative K hn).2
  rw [hr] at hf
  have he : (dedekindZetaCLeadingCoeff F n : ℂ) =
      (dedekindZetaCLeadingCoeff K n : ℂ) * g (1 - n) := by
    apply tendsto_nhds_unique hf
    refine (hk.mul (hc.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
    filter_upwards [hz] with s hs
    simp only [hs,div_mul_eq_mul_div]
  rw [hq,← Complex.ofReal_ratCast,← Complex.ofReal_mul,Complex.ofReal_inj] at he
  have hq0 : q ≠ 0 := fun h => hne (by rw [he,h]; simp)
  rw [volume_iff F hn,volume_iff K hn,CoefficientVolume,CoefficientVolume,hr,he]
  constructor
  · rintro ⟨a,ha,e⟩
    refine ⟨a/q,div_ne_zero ha hq0,?_⟩
    have hqr : (q:ℝ) ≠ 0 := by exact_mod_cast hq0
    rw [Rat.cast_div,div_mul_eq_mul_div,eq_div_iff hqr,← e]
    ring
  · rintro ⟨a,ha,e⟩
    refine ⟨q*a,mul_ne_zero hq0 ha,?_⟩
    rw [Rat.cast_mul,mul_assoc (q:ℝ),← e]
    ring

theorem imaginary_places [IsTotallyComplex F] (hF : finrank ℚ F = 2) (n : ℕ) :
    places F n = 1 := by
  rw [places_eq,IsTotallyComplex.nrRealPlaces_eq_zero,ite_self,zero_add]
  rw [IsTotallyComplex.finrank F] at hF
  omega

theorem rational_odd_places (ho : Odd n) : places ℚ n = 1 := by
  rw [places_eq,ite_eq_right (Nat.not_even_iff_odd.mpr ho),
    IsTotallyReal.nrComplexPlaces_eq_zero, add_zero, ← IsTotallyReal.finrank ℚ]
  simp

theorem imaginary_odd_transfer [IsTotallyComplex F] (hF : finrank ℚ F = 2)
    (hn : 2 ≤ n) (ho : Odd n) (V : ℝ) : ZetaVolume F n V ↔ ZetaVolume ℚ n V := by
  have : NeZero (discr F).natAbs := ⟨Int.natAbs_ne_zero.mpr (discr_ne_zero F)⟩
  let χ := fundamentalDiscriminantChar (discr F) (@isFundamentalDiscr_discr F _ _ ⟨hF⟩)
  refine volume_transfer F ℚ hn ((imaginary_places F hF n).trans (rational_odd_places ho).symm)
    (g := DirichletCharacter.LFunction (χ.ringHomComp (Int.castRingHom ℂ))) ?_ ?_
    (character_rational χ (by omega)) V
  · exact (DirichletCharacter.differentiable_LFunction
      (ringHomComp_fundamentalDiscriminantChar_discr_ne_one hF) _).continuousAt
  · have h : (1 : ℂ) - n ≠ 1 :=
      fun e => (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)) (sub_eq_self.mp e)
    filter_upwards [(eventually_ne_nhds h).filter_mono nhdsWithin_le_nhds] with s hs
    rw [dedekindZetaC_eq_riemannZeta_mul_LFunction hF hs,dedekindZetaC_rat_eq_riemannZeta hs]

end ZagierBridge
#print axioms ZagierBridge.volume_transfer
#print axioms ZagierBridge.imaginary_odd_transfer
