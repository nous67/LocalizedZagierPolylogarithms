import DirectMarginal
import JointDeltaSupport

/-!
# A fixed density in the prescribed continuous coordinates

The signed multiplier in each group is the original coefficient times
the product of prescribed chart coordinates and the free tail product.
Only the prescribed coordinates of the argument affect the value.
-/
noncomputable section
open Finset PairedOne NumberField WeightFive.FourierCount MeasureTheory
open NumberField.mixedEmbedding (mixedSpace normAtPlace)
open GlobalSieve MainData CenterFamily HeadGeometry JointPhysical
open scoped Classical
namespace DirectLabels.Groups
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000

variable {C : Type} [Fintype C] {r : ℕ} (G : Groups C r) (T : Finset C)
    (h : T.card < r)
    {F : Type} [Field F] [NumberField F] (P : Family (Axis F) C)
    (S : C → Finset (𝓞 F)) (H : ℝ) (d : Coeff F)
    (f : (C → Axis F → ℝ) → ℝ)

def fixed (a : 𝓞 F) (x : C → Vec F) :=
  RealShift.embed a * ∏ j ∈ T, TileApprox.chart F (x j)

omit [Fintype C] in
theorem fixed_eq (a : 𝓞 F) (v : Row S) :
    RealShift.coeff H T.card (freeze a T (points S v)) = fixed T a (scaled S H v) := by
  have he : (∏ j ∈ T, TileApprox.chart F (scaled S H v j)) =
      (H ^ T.card)⁻¹ • RealShift.embed (∏ j ∈ T, points S v j) :=
    DisplacedPhase.point_prod H T (points S v)
  rw [fixed,he,mul_smul_comm,RealShift.coeff,freeze]
  simp only [RealShift.embed,map_mul]

abbrev Params (F : Type) [Field F] [NumberField F] :=
  Point F (len G.a T) (len G.b T) (len G.c T)

def third (x : C → Vec F) (p : G.Params T F) :=
  fixed (G.c ∩ T) d.c x * ∏ i, TileApprox.chart F (p.2.2.1 i)

def solved (x : C → Vec F) (p : G.Params T F) : Vec F :=
  WithLp.ofLp (action (reciprocal (G.third T d x p))
    (-(action (fixed (G.a ∩ T) d.a x * ∏ i, TileApprox.chart F (p.1 i)) (WithLp.toLp 2 p.2.2.2.1) +
       action (fixed (G.b ∩ T) d.b x * ∏ i, TileApprox.chart F (p.2.1 i)) (WithLp.toLp 2 p.2.2.2.2))))

def densityAt (x : C → Vec F) (p : G.Params T F) : ℂ :=
  (|(action (G.third T d x p)).det|⁻¹ : ℝ) *
    (P.ρ (G.z T h).head (G.solved T d x p) : ℂ) * series d *
      (f (G.paste T h x (JointDelta.tuple p (G.solved T d x p))) : ℂ)

def density (x : C → Vec F) : ℝ :=
  (∫ u, ∫ v, ∫ w, ∫ i, ∫ j, G.densityAt T h P d f x (u,v,w,i,j)
      ∂P.μ (G.y T h).head ∂P.μ (G.x T h).head ∂Measure.pi (fun j => P.μ ((G.z T h).tail j))
      ∂Measure.pi (fun j => P.μ ((G.y T h).tail j)) ∂Measure.pi (fun j => P.μ ((G.x T h).tail j))).re

theorem main_eq_density (v : Row S) :
    G.main T h P S H d f v = G.density T h P d f (scaled S H v) := by
  simp only [main,JointContinuous.raw,JointContinuous.value,JointContinuous.args,weight,last,
    SliceValue.multiplier,fixed_eq,density,densityAt,solved,third,JointDelta.tuple]

theorem density_congr {v v' : C → Vec F} (he : ∀ i ∈ T, v i = v' i) :
    G.density T h P d f v = G.density T h P d f v' := by
  have he₁ (A : Finset C) (a : 𝓞 F) : fixed (A ∩ T) a v = fixed (A ∩ T) a v' := by
    unfold fixed
    exact congrArg (_ * ·) (prod_congr rfl fun i hi =>
      congrArg (TileApprox.chart F) (he i (mem_inter.mp hi).2))
  have he₂ : G.paste T h v = G.paste T h v' := by
    funext q i
    obtain ⟨j,rfl⟩ := G.onto T h i
    rw [paste_at,paste_at]
    rcases j with j|j|j|j
    · exact he j.val j.property
    all_goals rfl
  simp only [density,densityAt,solved,third,he₁,he₂]

end DirectLabels.Groups
#print axioms DirectLabels.Groups.main_eq_density
#print axioms DirectLabels.Groups.density_congr
