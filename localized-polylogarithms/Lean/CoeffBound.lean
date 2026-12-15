import RealShift

/-!
# Scaled prescribed coefficients and canonical initial conductors

An archimedean upper bound is enough for the prescribed factors.
The same radius works for every subtuple and every conductor cutoff.
Truncating the list of conductors keeps every prescribed value unchanged.
-/
noncomputable section
open NumberField Finset Filter Module.Free
open scoped Classical
namespace CoeffBound
open MainData CenterFamily DisplacedPhase TileScales
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

def initial (F : Type) [Field F] [NumberField F] (X : ℝ) : Finset (Ideal (𝓞 F)) :=
  if 0 < X then TileIndex.moduli F X else ∅

theorem mem_initial (F : Type) [Field F] [NumberField F] (X : ℝ) (q : Ideal (𝓞 F)) :
    q ∈ initial F X ↔ q ≠ ⊥ ∧ (Ideal.absNorm q : ℝ) ≤ X := by
  by_cases hX : 0 < X
  · rw [initial, if_pos hX, TileIndex.mem F hX]
  simp only [initial, if_neg hX, notMem_empty, false_iff]
  rintro ⟨hq,hn⟩
  exact hX ((Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hq))).trans_le hn)

variable {F : Type} [Field F] [NumberField F] {C : Type*} [Fintype C]

def truncate {d : Coeff F} {S : C → Finset (𝓞 F)} {X : ℝ} (e : Choice d S X) :
    Choice d S X where
  A := e.A
  B := e.B
  D := e.D
  u := e.u
  V := initial F X
  ab := e.ab
  ac := e.ac
  bc := e.bc
  retained := e.retained
  cover q hq hn := (mem_initial F X q).mpr ⟨hq,hn⟩
  allowed := by
    intro q hq
    obtain ⟨hn,hx⟩ := (mem_initial F X q).mp hq
    exact e.allowed q (e.cover q hn hx)

omit [Fintype C] in
theorem truncate_subset {d : Coeff F} {S : C → Finset (𝓞 F)} {X : ℝ} (e : Choice d S X) :
    (truncate e).V ⊆ e.V := by
  intro q hq
  obtain ⟨hn,hx⟩ := (mem_initial F X q).mp hq
  exact e.cover q hn hx

omit [Fintype C] in
theorem factor (H : ℝ) (a : 𝓞 F) (T : Finset C) (u : C → 𝓞 F) :
    RealShift.coeff H T.card (freeze a T u) =
      RealShift.embed a * ∏ j ∈ T, point H (u j) := by
  rw [point_prod]
  unfold RealShift.coeff RealShift.embed freeze
  rw [map_mul, map_mul, mul_smul_comm]

theorem bound (H : ℝ) (a : 𝓞 F) (T : Finset C) (u : C → 𝓞 F) {R : ℝ} (hr : 1 ≤ R)
    (hu : ∀ j ∈ T, ‖point H (u j)‖ ≤ R) :
    ‖RealShift.coeff H T.card (freeze a T u)‖ ≤ ‖RealShift.embed a‖ * R^Fintype.card C := by
  rw [factor]
  refine (mixed_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (mixed_prod T hu).trans (pow_le_pow_right₀ hr (card_le_univ T))

variable (F) (P : GlobalSieve.Family (ChooseBasisIndex ℤ (𝓞 F)) C)
    {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}

theorem eventual (hg : FrozenLaws.Good F P S w) (d : Coeff F) :
    ∃ R : ℝ, ∀ᶠ t : ℕ in atTop, ∀ {X : ℝ} (e : Choice d (S t) X),
      ‖RealShift.coeff (height t) e.A.card (freeze d.a e.A e.u)‖ ≤ R ∧
      ‖RealShift.coeff (height t) e.B.card (freeze d.b e.B e.u)‖ ≤ R ∧
      ‖RealShift.coeff (height t) e.D.card (freeze d.c e.D e.u)‖ ≤ R := by
  let R := max 1 (‖(TileApprox.chart F).toContinuousLinearMap‖ * P.R)
  let M := fun a : 𝓞 F => ‖RealShift.embed a‖ * R ^ Fintype.card C
  refine ⟨max (M d.a) (max (M d.b) (M d.c)), ?_⟩
  filter_upwards [hg 0 0 le_rfl le_rfl] with t g X e
  have hr : 1 ≤ R := le_max_left _ _
  have hu (j) (hj : j ∈ e.A ∪ e.B ∪ e.D) : ‖point (height t) (e.u j)‖ ≤ R := by
    have hj' := P.bound j _ (g.1.valid j _ (e.retained j hj)).2.2
    exact ((TileApprox.chart F).toContinuousLinearMap.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left hj' (norm_nonneg _)).trans (le_max_right _ _))
  refine ⟨(bound _ _ _ _ hr (fun j hj => hu j ?_)).trans (le_max_left _ _),
    (bound _ _ _ _ hr (fun j hj => hu j ?_)).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (bound _ _ _ _ hr (fun j hj => hu j ?_)).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  · exact mem_union_left _ (mem_union_left _ hj)
  · exact mem_union_left _ (mem_union_right _ hj)
  · exact mem_union_right _ hj

end CoeffBound
#print axioms CoeffBound.mem_initial
#print axioms CoeffBound.truncate
#print axioms CoeffBound.truncate_subset
#print axioms CoeffBound.factor
#print axioms CoeffBound.bound
#print axioms CoeffBound.eventual
