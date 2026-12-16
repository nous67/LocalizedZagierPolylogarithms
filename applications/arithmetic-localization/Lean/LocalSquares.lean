import LiftCollision

/-! Arithmetic Localization (31) on any measurable set carrying
approximations of height at most H and fixed gcd. -/
noncomputable section
open NumberField Finset WeightFive.FourierCount TorusMultiply TraceCenter
open scoped Classical
set_option maxHeartbeats 2100000
namespace ArithmeticLocalization.Frequency.Lifts
variable {F : Type} [Field F] [NumberField F] {A : 𝓞 F} {Y H : ℝ}
    {β γ : Space F} {u v : F}

open MeasureTheory
variable {S : Set (Torus F)} {D : Ideal (𝓞 F)}

def Approximated (A : 𝓞 F) (D : Ideal (𝓞 F)) (Y H : ℝ) (S : Set (Torus F)) :=
  ∀ α ∈ S, ∃ θ β, α = TorusBox.scaled (center F θ) Y β ∧
    ArcHeight.divisor F θ A = D ∧ ArcHeight.size F θ β ≤ H

theorem preimages (ha : A ≠ 0) (hd : D ≠ ⊥) (hy : 0 < Y) (hh : 0 ≤ H)
    (gap : (2/Y)^Module.finrank ℚ F * norm A * H^2 < TraceSeparation.constant F)
    (hs : Approximated A D Y H S) :
    HitTransport.Bound A S (Ideal.absNorm D) := by
  let P := fun θ β => ArcHeight.divisor F θ A = D ∧ ArcHeight.size F θ β ≤ H
  have hu : ∀ α ∈ S, ∃ θ β, P θ β ∧ α = TorusBox.scaled (center F θ) Y β := by
    intro α hα
    obtain ⟨θ,β,he,h⟩ := hs _ hα
    exact ⟨θ,β,h,he⟩
  rw [← mul_one (Ideal.absNorm D : ℝ)]
  refine FiberCount.bound ha hd P hu (fun _ _ h => h.1) ?_
  intro y s h
  have hc : s.card ≤ 1 := card_le_one.mpr fun u hu v hv =>
    unique hy hh gap y (P := P) (fun _ _ k => k.2) (h u hu) (h v hv)
  exact_mod_cast hc

theorem pullback (x : Draw F) (a : 𝓞 F) (t : Torus F) :
    x.poly 1 (multiply a t) = x.poly a t := by
  simp only [Draw.poly, poly, one_mul, phase_multiply]

theorem square (p : Trial F) (ha : A ≠ 0) (hd : D ≠ ⊥) (hy : 0 < p.a.Y)
    (hh : 0 ≤ H) (gap : (2/p.a.Y)^Module.finrank ℚ F * norm A * H^2 <
      TraceSeparation.constant F)
    (hm : MeasurableSet S) (hs : Approximated A D p.a.Y H S)
    {x : Draw F} {U : ℝ} (hu : 0 ≤ U) (hx : Trial.Atom x (U * norm A / p.weight)) :
    p.area (x.poly A) S ≤ U * Ideal.absNorm D := by
  have ht := HitTransport.energy ha hm (preimages ha hd hy hh gap hs)
    (x.poly 1) (continuous_poly _ _ _)
  simp only [pullback] at ht
  have hn : 0 < norm A := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
    (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp ha)))
  have hp : 0 < p.weight := by unfold Trial.weight; positivity
  have he := Trial.parseval (by positivity) hx (one_ne_zero : (1 : 𝓞 F) ≠ 0)
  have hb : 0 ≤ (Ideal.absNorm D : ℝ) / norm A := by positivity
  refine (mul_le_mul_of_nonneg_left (ht.trans
    (mul_le_mul_of_nonneg_left he hb)) hp.le).trans_eq ?_
  change p.weight * ((Ideal.absNorm D : ℝ) / norm A * (U * norm A / p.weight)) = _
  field_simp

end ArithmeticLocalization.Frequency.Lifts
#print axioms ArithmeticLocalization.Frequency.Lifts.preimages
#print axioms ArithmeticLocalization.Frequency.Lifts.square
