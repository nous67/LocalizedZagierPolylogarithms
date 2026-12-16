import ArcShapes
import ArcLimits

/-! Exact decomposition of a three-block product-test count, with
the sign included in the third coefficient. -/
noncomputable section
open Finset NumberField
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

namespace ArithmeticLocalization.Frequency
variable {F : Type} [Field F] [NumberField F]
    {I q : Ideal (𝓞 F)} {V : Finset (Ideal (𝓞 F))}

open WeightFive.FourierCount TorusCharacter TorusSum MeasureTheory Filter Topology


def Draw.poly (x : Draw F) (a : 𝓞 F) :=
  WeightFive.FourierCount.poly (coords F) (fun i => a * x.m i) x.w

def Draw.shift (x : Draw F) (a : 𝓞 F) (τ : Torus F) : Draw F :=
  { x with w := fun i => x.w i * phase (coords F) (a * x.m i) τ }

theorem Draw.wave_shift (x : Draw F) (a : 𝓞 F) (τ : Torus F)
    (hq : q ≠ ⊥) (χ : AddChar (𝓞 F ⧸ q) ℂ) :
    (x.shift a τ).wave a χ = x.poly a (center hq χ + τ) := by
  unfold Draw.wave Draw.poly WeightFive.FourierCount.poly
  simp only [Draw.shift, phase_add_right, phase_center]
  exact sum_congr rfl fun _ _ => by ac_rfl

structure Trial (F : Type) [Field F] [NumberField F] where
  e : MainData.Coeff F
  a : Arcs F
  x : Draw F
  y : Draw F
  z : Draw F

namespace Trial

variable (p : Trial F)

def weight := p.a.Y ^ Fintype.card (Axis F)

def count := p.weight • ∑ i, ∑ j, ∑ k,
    if p.e.a * p.x.m i + p.e.b * p.y.m j + p.e.c * p.z.m k = 0
    then p.x.w i * p.y.w j * p.z.w k else 0

def integrand (t : Torus F) :=
  p.x.poly p.e.a t * p.y.poly p.e.b t * p.z.poly p.e.c t

theorem continuous : Continuous p.integrand :=
  ((continuous_poly _ _ _).mul (continuous_poly _ _ _)).mul (continuous_poly _ _ _)

theorem fourier : p.count = p.weight • ∫ t, p.integrand t ∂prob (Axis F) := by
  unfold integrand Draw.poly
  rw [WeightFive.FourierCount.count _ (coords_injective F)]
  rfl

def outside := p.weight • ∫ t in p.a.regionᶜ, p.integrand t ∂prob (Axis F)

def sectionAt (b : Space F) : Section F :=
  let τ := TorusBox.scaled (0 : Torus F) p.a.Y b
  ⟨p.a.selected b, p.x.shift p.e.a τ, p.y.shift p.e.b τ, p.z.shift p.e.c τ⟩

theorem offsets :
    (fun b => (p.sectionAt b).sum p.e) = p.a.addUp p.integrand := by
  funext b
  rw [Arcs.sum_eq]
  unfold sectionAt Section.sum raw
  dsimp only
  refine sum_congr rfl fun q hq => ?_
  have hn := p.a.ne _ (mem_filter.mp hq).1
  refine sum_congr rfl fun χ _ => ?_
  have eq : TorusBox.scaled (center hn χ) p.a.Y b =
      center hn χ + TorusBox.scaled 0 p.a.Y b := by
    funext j
    simp only [TorusBox.scaled, Pi.add_apply, Pi.zero_apply, zero_add]
  rw [dif_pos hn, eq, integrand, Draw.wave_shift _ _ _ hn, Draw.wave_shift _ _ _ hn,
    Draw.wave_shift _ _ _ hn]

theorem decompose (h : p.a.Regular) :
    Integrable (fun b => (p.sectionAt b).sum p.e) ∧
    p.count = (∫ b, (p.sectionAt b).sum p.e) + p.outside := by
  rw [p.offsets]
  obtain ⟨hi,he⟩ := p.a.integral h p.integrand p.continuous
  refine ⟨hi, ?_⟩
  have h₁ : Integrable p.integrand (prob (Axis F)) :=
    p.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [fourier, ← integral_add_compl (p.a.compact_region h).measurableSet h₁, smul_add, ← he]
  rfl

end Trial
end ArithmeticLocalization.Frequency
#print axioms ArithmeticLocalization.Frequency.Trial.decompose
