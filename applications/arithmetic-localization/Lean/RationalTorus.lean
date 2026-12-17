import GroupLimit
import CanonicalSeparation

/-! Every center of nonzero conductor has a field representative.
This makes the local-square uniqueness argument available for full
arc separation too, by taking the multiplier to be one. -/

noncomputable section
open NumberField Finset Real Filter WeightFive.FourierCount TraceCenter
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
namespace ArithmeticLocalization.Frequency.TraceArcs
variable {F : Type} [Field F] [NumberField F]

open TraceLift TorusMultiply

theorem representative {t : UnitAddTorus (Axis F)} (h : TorusExact.conductor t ≠ ⊥) :
    ∃ θ : F, center F θ = t := by
  let n := Ideal.absNorm (TorusExact.conductor t)
  have hn : 0 < n := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h)
  have ht : n • t = 0 := TorusSeparation.annihilates le_rfl
  obtain ⟨y,hy,_⟩ := ChordLift.real_lift t
  have ints (i : Axis F) : ∃ z : ℤ, (z:ℝ) = n * y i := by
    have hz : ((n • y i : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_nsmul,hy]
      exact congrFun ht i
    rw [AddCircle.coe_eq_zero_iff] at hz
    obtain ⟨z,hz'⟩ := hz
    exact ⟨z,by simpa only [zsmul_eq_mul,mul_one,nsmul_eq_mul] using hz'⟩
  choose m hm using ints
  let θ := lattice F m / (n:F)
  have he : coord F θ = y := by
    apply TraceTransport.injective F
    funext v
    have e : TraceLift.lift F (coord F θ) v = v.embedding θ := eval F θ v
    rw [e,show θ = lattice F m / (n:F) from rfl,map_div₀, map_natCast,
      embedding_lattice,funext hm,div_eq_iff (show (n:ℂ) ≠ 0 by exact_mod_cast hn.ne')]
    simp only [TraceLift.lift,Complex.ofReal_mul,Complex.ofReal_natCast,sum_mul]
    exact sum_congr rfl (fun _ _ => by ring)
  refine ⟨θ,?_⟩
  funext i
  change ((coord F θ i : ℝ) : UnitAddCircle) = _
  rw [he,hy]

theorem same {t s : UnitAddTorus (Axis F)} {Y H : ℝ} {u v : Space F}
    (ht : TorusExact.conductor t ≠ ⊥) (hs : TorusExact.conductor s ≠ ⊥) (hy : 0 < Y) (hh : 0 ≤ H)
    (h₁ : (Ideal.absNorm (TorusExact.conductor t):ℝ) * ArcHeight.volume F u ≤ H)
    (h₂ : (Ideal.absNorm (TorusExact.conductor s):ℝ) * ArcHeight.volume F v ≤ H)
    (gap : (2/Y)^Module.finrank ℚ F * Lifts.norm (1 : 𝓞 F) * H^2 < TraceSeparation.constant F)
    (he : TorusBox.scaled t Y u = TorusBox.scaled s Y v) : t = s := by
  obtain ⟨θ,rfl⟩ := representative ht
  obtain ⟨φ,rfl⟩ := representative hs
  let α := TorusBox.scaled (center F θ) Y u
  obtain ⟨y,hy',_⟩ := ChordLift.real_lift (multiply (1 : 𝓞 F) α)
  obtain ⟨z,hz,hz'⟩ := TraceTransport.exists_lift F θ 1 Y u y (α := α) rfl hy'
  obtain ⟨w,hw,hw'⟩ := TraceTransport.exists_lift F φ 1 Y v y (α := α) he hy'
  have hz₁ : z = w := Lifts.unique hy hh gap y
    (P := fun a b => ArcHeight.size F a b ≤ H) (fun _ _ h => h)
    ⟨θ,u,h₁,hz,hz'⟩ ⟨φ,v,h₂,hw,hw'⟩
  rw [← TraceTransport.center_mul, map_one, one_mul] at hz hw
  exact hz.symm.trans ((congrArg (center F) hz₁).trans hw)

end ArithmeticLocalization.Frequency.TraceArcs
#print axioms ArithmeticLocalization.Frequency.TraceArcs.representative
#print axioms ArithmeticLocalization.Frequency.TraceArcs.same
