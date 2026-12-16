import ArcShapes
import ConductorPrimes
import ArcHeight
import TileIndex

/-! Full arcs in (32) via an auxiliary ideal. Asking for some D of
small norm with q | D(abc) avoids choosing a minimal cofactor. We take
a union of offsets before integration, so no center is counted twice. -/
noncomputable section
open Filter Finset NumberField Real TorusExact TraceLift
open scoped Classical Topology
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 220000
namespace ArithmeticLocalization.Frequency.Canonical
variable {F : Type} [Field F] [NumberField F] {L Y : ℝ} {e : MainData.Coeff F}
    {q : Ideal (𝓞 F)} {b : Space F}

def size (e : MainData.Coeff F) : ℝ := Ideal.absNorm (Ideal.span {e.a*e.b*e.c})

theorem norm_one (h : q ≠ ⊥) : 1 ≤ (Ideal.absNorm q : ℝ) := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp h)

theorem size_one (e : MainData.Coeff F) : 1 ≤ size e :=
  norm_one (mt Ideal.span_singleton_eq_bot.mp e.ne)

def cofactors (e : MainData.Coeff F) (L : ℝ) (q : Ideal (𝓞 F)) :=
  (TileIndex.moduli F L).filter fun D =>
    q ∣ D * Ideal.span {e.a} * Ideal.span {e.b} * Ideal.span {e.c}

def full (e : MainData.Coeff F) (L Y : ℝ) : Arcs F where
  V := TileIndex.moduli F (L * size e)
  ne := fun _ h => (mem_filter.mp h).2
  Y := Y
  A := fun q => ⋃ D ∈ cofactors e L q,
    {b | (Ideal.absNorm D : ℝ) * ArcHeight.volume F b ≤ L}

theorem offset :
    b ∈ (full e L Y).A q ↔
      ∃ D ∈ cofactors e L q, (Ideal.absNorm D : ℝ) * ArcHeight.volume F b ≤ L := by
  simp only [full, Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]

theorem candidates (hl : 0 < L) (b : Space F) :
    CenterFamily.Candidates L ((full e L Y).selected b) e.a e.b e.c := by
  intro q hq
  obtain ⟨hv,hb⟩ := mem_filter.mp hq
  obtain ⟨D,hD,_⟩ := offset.mp hb
  obtain ⟨hd,hd'⟩ := mem_filter.mp hD
  obtain ⟨h₁,h₂⟩ := (TileIndex.mem F hl D).mp hd
  exact ⟨(full e L Y).ne _ hv, D,h₁,h₂,hd'⟩

theorem admits (hl : 0 < L) (hq : q ≠ ⊥) {D : Ideal (𝓞 F)} (hd : D ≠ ⊥)
    (h : q ∣ D * Ideal.span {e.a} * Ideal.span {e.b} * Ideal.span {e.c})
    (hL : (Ideal.absNorm D : ℝ) * ArcHeight.volume F b ≤ L) :
    q ∈ (full e L Y).selected b := by
  have hd' := (le_mul_of_one_le_right (Nat.cast_nonneg _) (ArcHeight.volume_one F b)).trans hL
  have hp : 0 < size e := zero_lt_one.trans_le (size_one e)
  exact mem_filter.mpr ⟨(TileIndex.mem F (mul_pos hl hp) q).mpr
    ⟨hq,(bounded_norm (e := e) hd h).trans (mul_le_mul_of_nonneg_right hd' hp.le)⟩,
    offset.mpr ⟨D, mem_filter.mpr ⟨(TileIndex.mem F hl D).mpr ⟨hd,hd'⟩,h⟩,hL⟩⟩

theorem includes (hl : 0 < L) (hq : q ≠ ⊥)
    (h : (Ideal.absNorm q : ℝ) * ArcHeight.volume F b ≤ L) :
    q ∈ (full e L Y).selected b :=
  admits hl hq hq (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) h

theorem bound (h : b ∈ (full e L Y).A q) : ArcHeight.volume F b ≤ L := by
  obtain ⟨D,hD,hL⟩ := offset.mp h
  have hd : D ≠ ⊥ := (mem_filter.mp (mem_filter.mp hD).1).2
  exact (le_mul_of_one_le_left (zero_le_one.trans (ArcHeight.volume_one F b))
    (norm_one hd)).trans hL

theorem radius (h : b ∈ (full e L Y).A q) : ‖b‖ ≤ lowerWidth F * L :=
  (ArcHeight.norm_le F b).trans (mul_le_mul_of_nonneg_left (bound h) (lowerWidth_nonneg F))

theorem compact (q : Ideal (𝓞 F)) : IsCompact ((full e L Y).A q) := by
  refine (isCompact_closedBall 0 (lowerWidth F * L)).of_isClosed_subset ?_ ?_
  · apply isClosed_biUnion_finset
    intro D _
    apply isClosed_le _ continuous_const
    unfold ArcHeight.volume TraceLift.lift
    fun_prop
  · intro b hb
    rw [Metric.mem_closedBall, dist_zero_right]
    exact radius hb

end ArithmeticLocalization.Frequency.Canonical
#print axioms ArithmeticLocalization.Frequency.Canonical.candidates
#print axioms ArithmeticLocalization.Frequency.Canonical.includes
#print axioms ArithmeticLocalization.Frequency.Canonical.compact
