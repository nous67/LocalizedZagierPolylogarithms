import OutsideCofactor
import PacketRegions
import OutsideDecay

/-! Measurable groups indexed only by the last two gcd ideals. The
same frequency can have many witnesses. No ordering of lifts is used. -/
noncomputable section
open NumberField Finset WeightFive.FourierCount TorusMultiply TraceCenter
open scoped Classical
set_option maxHeartbeats 2100000
namespace ArithmeticLocalization.Frequency.Lifts
variable {F : Type} [Field F] [NumberField F] {A : 𝓞 F} {Y H : ℝ}
    {β γ : Space F} {u v : F}

open MeasureTheory
variable {p : Trial F} {D E : Ideal (𝓞 F)} {U R : ℝ} {α : Torus F}

def labels (a : 𝓞 F) := (TileIndex.moduli F (norm a)).filter fun D => D ∣ Ideal.span {a}

theorem mem_labels (ha : A ≠ 0) (θ : F) : ArcHeight.divisor F θ A ∈ labels A := by
  have hn : Ideal.span {A} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp ha
  have hx := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hn)
  have hd : ArcHeight.divisor F θ A ≠ ⊥ := ne_bot_of_le_ne_bot hn le_sup_right
  have hle : Ideal.span {A} ≤ ArcHeight.divisor F θ A := le_sup_right
  exact mem_filter.mpr ⟨(TileIndex.mem F (Nat.cast_pos.mpr hx) _).mpr
    ⟨hd, Nat.cast_le.mpr (Nat.le_of_dvd hx (Ideal.absNorm_dvd_absNorm_of_le hle))⟩,
    Ideal.dvd_iff_le.mpr hle⟩

theorem label_ne (h : D ∈ labels A) : D ≠ ⊥ :=
  (mem_filter.mp (mem_filter.mp h).1).2

def locus (p : Trial F) (H : ℝ) (D E : Ideal (𝓞 F)) : Set (Torus F) :=
  {α | ∃ θ β, α = TorusBox.scaled (center F θ) p.a.Y β ∧
    ArcHeight.divisor F θ p.e.b = D ∧ ArcHeight.divisor F θ p.e.c = E ∧
    ArcHeight.size F θ β ≤ H}

def group (p : Trial F) (H U R : ℝ) (D E : Ideal (𝓞 F)) : Set (Torus F) :=
  locus p H D E ∩ {α | ‖p.first α‖^2 ≤ U / ((Ideal.absNorm D : ℝ) * Ideal.absNorm E * R)}

theorem measurable (p : Trial F) (H U R : ℝ) (D E : Ideal (𝓞 F)) :
    MeasurableSet (group p H U R D E) := by
  apply MeasurableSet.inter _ (isClosed_le
    ((show Continuous p.first from continuous_poly _ _ _).norm.pow 2) continuous_const).measurableSet
  let Q := {θ : F // ArcHeight.divisor F θ p.e.b = D ∧ ArcHeight.divisor F θ p.e.c = E}
  let g (θ : Q) := TorusBox.scaled (center F θ.val) p.a.Y
  let K (θ : Q) := {β | ArcHeight.size F θ.val β ≤ H}
  have hk (θ : Q) : IsClosed (K θ) :=
    isClosed_le (PacketRegions.continuous_size F θ.val) continuous_const
  have he : locus p H D E = ⋃ θ : Q, ⋃ n : ℕ,
      g θ '' (Metric.closedBall 0 (n:ℝ) ∩ K θ) := by
    ext x
    simp only [locus, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_image, Set.mem_inter_iff,
      Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨θ,β,rfl,h₁,h₂,hb⟩
      obtain ⟨n,hn⟩ := exists_nat_gt ‖β‖
      exact ⟨⟨θ,h₁,h₂⟩, n, β, ⟨hn.le,hb⟩,rfl⟩
    · rintro ⟨θ,_,β,⟨_,hb⟩,rfl⟩
      exact ⟨θ.val,β,rfl,θ.property.1,θ.property.2,hb⟩
  letI : Countable F := (integralBasis F).equivFun.injective.countable
  rw [he]
  exact MeasurableSet.iUnion fun θ => MeasurableSet.iUnion fun n =>
    (((isCompact_closedBall _ _).inter_right (hk θ)).image
      (TorusBox.continuous_scaled _ _)).measurableSet

theorem second_group :
    Approximated p.e.b D p.a.Y H (group p H U R D E) := by
  rintro x ⟨⟨θ,β,h,hD,_,hb⟩,_⟩
  exact ⟨θ,β,h,hD,hb⟩

theorem third_group :
    Approximated p.e.c E p.a.Y H (group p H U R D E) := by
  rintro x ⟨⟨θ,β,h,_,hE,hb⟩,_⟩
  exact ⟨θ,β,h,hE,hb⟩

end ArithmeticLocalization.Frequency.Lifts
#print axioms ArithmeticLocalization.Frequency.Lifts.measurable
#print axioms ArithmeticLocalization.Frequency.Lifts.mem_labels
