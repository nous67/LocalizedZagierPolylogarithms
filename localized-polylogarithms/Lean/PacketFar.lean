import ResidualArc
import AllCandidates
import ArcHeight

/-!
# Height lower bound on the residual arcs

Splitting the three coprime gcd ideals from a rational center leaves a
residual conductor D. If the height divided by the three gcd norms were
too small, both the norm of D and the archimedean displacement would
fit the excluded arcs. The same factorization gives the ideals needed
for packing in each of the other two groups.
-/

noncomputable section
open NumberField Finset Filter Real WeightFive.FourierCount TorusExact
open scoped Classical
namespace PacketFar
open ArcHeight CenterFamily MainData TileScales

variable {F : Type} [Field F] [NumberField F] {a b c : 𝓞 F}

theorem factor (θ : F) (hab : IsCoprime a b) (hac : IsCoprime a c)
    (hbc : IsCoprime b c) :
    ∃ D, ConductorSplit.Split (conductor (TraceCenter.center F θ))
      (Ideal.span {a}) (Ideal.span {b}) (Ideal.span {c}) D :=
  ConductorSplit.split (TraceCenter.nonzero F θ)
    ((Ideal.isCoprime_span_singleton_iff _ _).mpr hab)
    ((Ideal.isCoprime_span_singleton_iff _ _).mpr hac)
    ((Ideal.isCoprime_span_singleton_iff _ _).mpr hbc)

/-- The reduced conductor is divisible by the product of the other gcd ideals. -/
theorem reduced_le (θ : F) (hab : IsCoprime a b) (hac : IsCoprime a c)
    (hbc : IsCoprime b c) :
    reduced F θ a ≤ divisor F θ b * divisor F θ c := by
  obtain ⟨D,hD⟩ := factor θ hab hac hbc
  have hne : divisor F θ a ≠ 0 :=
    ne_zero_of_dvd_ne_zero (TraceCenter.nonzero F θ) (Ideal.dvd_iff_le.mpr le_sup_left)
  have he : reduced F θ a = D * divisor F θ b * divisor F θ c :=
    mul_left_cancel₀ hne ((TorusMultiply.factor a (TraceCenter.nonzero F θ)).symm.trans hD.eqA)
  rw [he,mul_assoc]
  exact Ideal.mul_le_left

private theorem eventual_constant (x : ℝ) :
    ∀ᶠ t : ℕ in atTop, x ≤ exp t ∧ x ≤ exp ((t:ℝ)^2) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop x)]
    with t ht
  exact ⟨(ht.trans (le_add_of_nonneg_right zero_le_one)).trans (add_one_le_exp _),
    (show x ≤ (t:ℝ)^2 + 1 by nlinarith [sq_nonneg ((t:ℝ)-1)]).trans (add_one_le_exp _)⟩

variable {C : Type*} [Fintype C] {P : GlobalSieve.Family (Axis F) C}
    {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}

theorem coprime (hg : FrozenLaws.Good F P S w) (d : Coeff F) :
    ∀ᶠ t : ℕ in atTop, ∀ {X : ℝ} (e : Choice d (S t) X),
      IsCoprime (freeze d.a e.A e.u) (freeze d.b e.B e.u) ∧
      IsCoprime (freeze d.a e.A e.u) (freeze d.c e.D e.u) ∧
      IsCoprime (freeze d.b e.B e.u) (freeze d.c e.D e.u) := by
  obtain ⟨hab,hc⟩ := mul_ne_zero_iff.mp d.ne
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hab
  filter_upwards [hg 0 0 le_rfl le_rfl, eventual_constant (Ideal.absNorm (Ideal.span {d.a})),
    eventual_constant (Ideal.absNorm (Ideal.span {d.b})),
    eventual_constant (Ideal.absNorm (Ideal.span {d.c}))] with t law na nb nc X e
  refine ⟨FrozenCoefficients.coprime law.1 e.ab d.ab ha hb na.2 nb.2
    (fun j hj => e.retained _ (mem_union_left _ hj)),
    FrozenCoefficients.coprime law.1 e.ac d.ac ha hc na.2 nc.2 ?_,
    FrozenCoefficients.coprime law.1 e.bc d.bc hb hc nb.2 nc.2 ?_⟩
  all_goals
    intro j hj
    apply e.retained
    simp only [mem_union] at hj ⊢
    tauto

/-- A failure of the height bound simultaneously gives a small residual
conductor and a displacement in the original coordinate box. -/
theorem small {t : ℕ} {b₀ B : ℝ} (hlt : b₀ < B)
    (hw : TraceLift.lowerWidth F ≤ exp t) (θ : F) (β : Axis F → ℝ)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (hs : size F θ β < exp ((b₀-1)*t) * ((Ideal.absNorm (divisor F θ a) : ℝ) *
      Ideal.absNorm (divisor F θ b) * Ideal.absNorm (divisor F θ c))) :
    β ∈ CenterIntegral.box (Axis F) b₀ t ∧
    ∃ D : Ideal (𝓞 F), D ≠ ⊥ ∧ (Ideal.absNorm D : ℝ) ≤ exp ((B-1)*t) ∧
      conductor (TraceCenter.center F θ) ∣ D * Ideal.span {a} * Ideal.span {b} * Ideal.span {c} := by
  obtain ⟨D,hD⟩ := factor θ hab hac hbc
  have hd : (Ideal.absNorm D : ℝ) * volume F β < exp ((b₀-1)*t) := by
    refine lt_of_mul_lt_mul_right (lt_of_eq_of_lt ?_ hs) (by positivity)
    unfold size divisor
    rw [hD.norm]
    push_cast
    ring
  have hn : 1 ≤ (Ideal.absNorm D : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hD.ne))
  have hv : volume F β ≤ exp ((b₀-1)*t) :=
    (le_mul_of_one_le_left (zero_le_one.trans (volume_one F β)) hn).trans hd.le
  have hnorm : ‖β‖ ≤ exp (b₀*t) := by
    refine (ArcHeight.norm_le F β).trans ((mul_le_mul hw hv
      (zero_le_one.trans (volume_one F β)) (exp_pos _).le).trans_eq ?_)
    rw [← exp_add]
    congr 1
    ring
  have hbox (i : Axis F) : -exp (b₀*t) ≤ β i ∧ β i ≤ exp (b₀*t) :=
    abs_le.mp (by simpa using (pi_norm_le_iff_of_nonneg (exp_pos _).le).mp hnorm i)
  refine ⟨⟨fun i => (hbox i).1,fun i => (hbox i).2⟩,D,hD.ne,?_,?_⟩
  · exact ((le_mul_of_one_le_right (Nat.cast_nonneg _) (volume_one F β)).trans hd.le).trans
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (sub_le_sub_right hlt.le _) (Nat.cast_nonneg _)))
  · exact (dvd_of_eq hD.eq).trans (mul_dvd_mul (mul_dvd_mul
      (mul_dvd_mul_left D (Ideal.dvd_iff_le.mpr le_sup_right))
      (Ideal.dvd_iff_le.mpr le_sup_right)) (Ideal.dvd_iff_le.mpr le_sup_right))

/-- The residual set excludes every scaled arc at which the height
is smaller than the three gcd norms times the indicated exponential. -/
theorem bound (hg : FrozenLaws.Good F P S w) (d : Coeff F) {b B : ℝ} (hlt : b < B) :
    ∀ᶠ t : ℕ in atTop, ∀ {k : ℕ} {L : ℝ} (e : Choice d (S t) (exp (B*t)))
      (x : Test F P k (e.B ∪ e.D) L) (r : ℕ),
      e.V = AllCandidates.V (exp (B*t)) (freeze d.a e.A e.u) (freeze d.b e.B e.u)
        (freeze d.c e.D e.u) →
      ∀ α ∈ ResidualArc.remainder (w t) e x r B b t, ∀ θ β,
        α = TorusBox.scaled (TraceCenter.center F θ) (height t ^ r) β →
        exp ((b-1)*t) * ((Ideal.absNorm (divisor F θ (freeze d.a e.A e.u)) : ℝ) *
          Ideal.absNorm (divisor F θ (freeze d.b e.B e.u)) *
          Ideal.absNorm (divisor F θ (freeze d.c e.D e.u))) ≤ size F θ β := by
  filter_upwards [hg 0 0 le_rfl le_rfl, coprime hg d, ResidualArc.outside F P hg d B,
      eventual_constant (TraceLift.lowerWidth F)]
    with t law hcop hout hw k L e x r hV α hα θ β he
  by_contra! hs
  obtain ⟨hab,hac,hbc⟩ := hcop e
  obtain ⟨hβ,D,hD,hn,hd⟩ := small hlt hw.1 θ β hab hac hbc hs
  let q := conductor (TraceCenter.center F θ)
  have hq : q ≠ ⊥ := TraceCenter.nonzero F θ
  have hqV : q ∈ e.V := by
    obtain ⟨ha,hb,hc⟩ := AllCandidates.frozen_ne d (fun i z hz => (law.1.valid i z hz).1)
      e.retained
    rw [hV,AllCandidates.mem (exp_pos _) ha hb hc]
    exact ⟨hq,D,hD,hn.trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (Nat.cast_nonneg _))),hd⟩
  have hc : Candidates (exp ((B-1)*t)) {q} (freeze d.a e.A e.u)
      (freeze d.b e.B e.u) (freeze d.c e.D e.u) := by
    intro q' hq'
    rw [mem_singleton] at hq'
    subst q'
    exact ⟨hq,D,hD,hn,hd⟩
  have hdis := hout e x {q} (singleton_subset_iff.mpr hqV) hc r b
  let i : TorusUnion.Index (V := {q}) (fun j hj => (hc j hj).1) :=
    ⟨⟨q,mem_singleton_self _⟩,⟨TraceCenter.center F θ,(TorusSum.mem_finiteCenters _ _).mpr rfl⟩⟩
  exact Set.disjoint_left.mp hdis hα (Set.mem_iUnion.mpr ⟨i,β,hβ,he.symm⟩)

end PacketFar
#print axioms PacketFar.factor
#print axioms PacketFar.reduced_le
#print axioms PacketFar.coprime
#print axioms PacketFar.small
#print axioms PacketFar.bound
