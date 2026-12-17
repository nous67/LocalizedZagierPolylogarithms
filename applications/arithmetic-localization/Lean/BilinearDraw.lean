import WalkWindow
import ProductBilinear
import OutsideEnergy

/-! A replacement for the Gaussian estimate (29). Apply the project's
finite lattice walk to the actual weighted draws with collisions. -/

noncomputable section
open NumberField Finset Real Filter WeightFive.FourierCount TraceCenter
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
namespace ArithmeticLocalization.Frequency.Inverse
variable {F : Type} [Field F] [NumberField F]

variable {W R V A B : ℝ} {x y : Draw F}

def Box (x : Draw F) (B : ℝ) :=
  ∀ i, ∀ σ : F →+* ℂ, ‖σ (algebraMap (𝓞 F) F (x.m i))‖ ≤ B

def wave (x y : Draw F) (a : 𝓞 F) (α : UnitAddTorus (Axis F)) :=
  ∑ z : x.ι × y.ι, x.w z.1 * y.w z.2 *
    phase (coords F) (a * x.m z.1 * y.m z.2) α

structure Pair (x y : Draw F) (W V A B R : ℝ) : Prop where
  long : Box x (R * W)
  short : Box y (R/2 * V)
  lx : Trial.Atom x (A / W^Module.finrank ℚ F)
  ly : Trial.Atom y (B / V^Module.finrank ℚ F)
  left : 0 ≤ A
  right : 0 ≤ B

theorem bilinear (hp : Pair x y W V A B R) (hr : 1 ≤ R) (hv : 1 ≤ V)
    (hw : V^2 ≤ W) (a : 𝓞 F) :
    let M := Module.finrank ℚ F + 1
    ∃ (D : Finset (𝓞 F)) (C U : ℝ), 0 ≤ C ∧ W ≤ U ∧
      (∀ w ∈ D, ∀ v : InfinitePlace F, ‖v.embedding (algebraMap (𝓞 F) F w)‖ ≤ R * V) ∧
      2 * C * 3^M * budget F R * V^Module.finrank ℚ F ≤ cost F R * (A*B) ∧
      ∀ (α : UnitAddTorus (Axis F)) (f : 𝓞 F → Axis F),
        ‖wave x y a α‖^2 ≤ C * ∑ w ∈ D, (3 / (1 + U * ChordLift.defect a α w (f w)))^M := by
  intro M
  let d := Module.finrank ℚ F
  let U := ⌈W⌉₊
  let L := ⌈TileApprox.bound F R * W⌉₊
  let N := 2 * (L + M*U) + 1
  have h₁ := zero_lt_one.trans_le hv
  have h₂ := zero_lt_one.trans_le hr
  have h₃ := (one_le_pow₀ hv).trans hw
  have h₄ := zero_lt_one.trans_le h₃
  have ha := hp.left
  have hb := hp.right
  letI : NeZero U := ⟨(Nat.ceil_pos.mpr h₄).ne'⟩
  refine ⟨ProductBilinear.differences y.m, A / W^d * (B / V^d * (N:ℝ)^d), U,
    by positivity, Nat.le_ceil _, ?_, costBound F h₂ h₃ h₁ ha hb, ?_⟩
  · intro w hw' v
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hw'
    simp only [map_sub]
    exact (norm_sub_le _ _).trans ((add_le_add (hp.short i _) (hp.short j _)).trans_eq (by ring))
  · intro α f
    have ht := ProductBilinear.finite x.m y.m x.w y.w M U L a α f (fun i r => by
      have h := (ProductCube.coordinate F _ (hp.long i) r).trans (Nat.le_ceil _)
      exact_mod_cast h) (Trial.parseval (by positivity) hp.lx one_ne_zero)
        (Trial.parseval (by positivity) hp.ly one_ne_zero)
    rw [← Module.finrank_eq_card_chooseBasisIndex,RingOfIntegers.rank] at ht
    exact ht

end ArithmeticLocalization.Frequency.Inverse
#print axioms ArithmeticLocalization.Frequency.Inverse.bilinear
