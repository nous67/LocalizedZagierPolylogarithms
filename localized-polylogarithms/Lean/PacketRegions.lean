import PacketCount
import TraceCenter

/-!
# Measurable packet regions

Membership is witnessed by a field element and a real displacement.
For each fixed center the closed inequalities cut out a compact set
on each closed ball. The images form a countable cover by Borel sets,
without requiring a selection of witnesses.
-/

noncomputable section
open NumberField WeightFive.FourierCount Real
open scoped Classical
namespace PacketRegions
open TileScales

variable (F : Type) [Field F] [NumberField F]

theorem continuous_size (θ : F) : Continuous (ArcHeight.size F θ) := by
  have hc (v : InfinitePlace F) :
      Continuous (fun β : Axis F → ℝ => TraceLift.lift F β v) :=
    continuous_finset_sum _ fun i _ =>
      (Complex.continuous_ofReal.comp (continuous_apply i)).mul continuous_const
  exact continuous_const.mul (continuous_finset_prod _ fun v _ =>
    (continuous_const.max (hc v).norm).pow _)

variable (a b c : 𝓞 F) (r t : ℕ) (L : ℝ)
    (f : UnitAddTorus (Axis F) → ℂ) (i : PacketCount.Index F)

def piece : Set (UnitAddTorus (Axis F)) :=
  {α | ∃ θ β, α = TorusBox.scaled (TraceCenter.center F θ) (height t ^ r) β ∧
    ArcHeight.divisor F θ a = i.1 ∧ ArcHeight.divisor F θ b = i.2.1 ∧
    ArcHeight.divisor F θ c = i.2.2.1 ∧ ArcHeight.size F θ β ≤ (2:ℝ)^i.2.2.2 ∧
    (2:ℝ)^i.2.2.2 ≤ 2 * ArcHeight.size F θ β ∧
    ‖f α‖^2 * (2:ℝ)^i.2.2.2 ≤ 2 * exp (L*t) * (Ideal.absNorm i.1 : ℝ)}

/-- A frequency may belong to more than one region. Each region is
measurable independently of any rule for resolving those overlaps. -/
theorem measurable (hf : Continuous f) : MeasurableSet (piece F a b c r t L f i) := by
  let Q : Set F := {θ | ArcHeight.divisor F θ a = i.1 ∧
    ArcHeight.divisor F θ b = i.2.1 ∧ ArcHeight.divisor F θ c = i.2.2.1}
  let g := fun θ : Q => TorusBox.scaled (TraceCenter.center F θ.val) (height t ^ r)
  let K := fun θ : Q => {β : Axis F → ℝ |
    ArcHeight.size F θ.val β ≤ (2:ℝ)^i.2.2.2 ∧
    (2:ℝ)^i.2.2.2 ≤ 2 * ArcHeight.size F θ.val β ∧
    ‖f (g θ β)‖^2 * (2:ℝ)^i.2.2.2 ≤ 2 * exp (L*t) * (Ideal.absNorm i.1 : ℝ)}
  have hg (θ : Q) : Continuous (g θ) := TorusBox.continuous_scaled _ _
  have hk (θ : Q) : IsClosed (K θ) := by
    have hs := continuous_size F θ.val
    unfold K
    rw [Set.setOf_and,Set.setOf_and]
    exact (isClosed_le hs continuous_const).inter
      ((isClosed_le continuous_const (continuous_const.mul hs)).inter
        (isClosed_le (((hf.comp (hg θ)).norm.pow 2).mul continuous_const) continuous_const))
  have he : piece F a b c r t L f i =
      ⋃ θ : Q, ⋃ n : ℕ, g θ '' (Metric.closedBall 0 (n:ℝ) ∩ K θ) := by
    ext α
    simp only [piece,Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_image,Set.mem_inter_iff,
      Metric.mem_closedBall,dist_zero_right]
    constructor
    · rintro ⟨θ,β,rfl,ha,hb,hc,hs,he,hf'⟩
      obtain ⟨n,hn⟩ := exists_nat_gt ‖β‖
      exact ⟨⟨θ,ha,hb,hc⟩, n, β, ⟨hn.le,hs,he,hf'⟩,rfl⟩
    · rintro ⟨θ,_,β,⟨_,hs,he,hf'⟩,rfl⟩
      exact ⟨θ.val,β,rfl,θ.property.1,θ.property.2.1,θ.property.2.2,hs,he,hf'⟩
  letI : Countable F := (integralBasis F).equivFun.injective.countable
  rw [he]
  exact MeasurableSet.iUnion fun θ => MeasurableSet.iUnion fun n =>
    (((isCompact_closedBall _ _).inter_right (hk θ)).image (hg θ)).measurableSet

end PacketRegions
#print axioms PacketRegions.continuous_size
#print axioms PacketRegions.measurable
