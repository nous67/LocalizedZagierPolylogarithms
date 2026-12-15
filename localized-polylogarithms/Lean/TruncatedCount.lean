import RemainderBound

/-!
# Uniform count against a truncated singular integral

One sequence of discrete laws works for every fixed set of admissible
lengths, every prescribed accuracy and every fixed exponential test
bound. Neither the candidate list supplied with the prescription nor a
localization witness is an input to the comparison.
-/
noncomputable section
open NumberField Finset Real Filter MeasureTheory WeightFive.FourierCount
open scoped Classical
namespace TruncatedCount
open MainData GlobalSieve CenterFamily TileScales ShiftedMain ArcLaws EquationReduction
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 200000

variable (F : Type) [Field F] [NumberField F] {C : Type*} [Fintype C]
    (P : Family (Axis F) C)
    {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}

variable (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
    (hg : System F P S w) (he : ResidualArc.Uniform F P S w)



theorem compare {a b c : ℂ} {R E : ℝ} (hR : 0 ≤ R)
    (hc : ‖R • (a-b)-c‖ ≤ 3*E) (hb : R*‖b‖ ≤ E) :
    ‖R • a - c‖ ≤ 4*E := by
  rw [smul_sub,sub_right_comm] at hc
  have hh : ‖R • b‖ ≤ E := by rw [norm_smul,Real.norm_of_nonneg hR]; exact hb
  exact (norm_le_norm_sub_add (R • a - c) (R • b)).trans
    ((add_le_add hc hh).trans_eq (by ring))

def widen {T : Finset C} {k : ℕ} {L M : ℝ} (x : Test F P k T L) (hL : L ≤ M) :
    Test F P k T M :=
  { x with lip := fun a ha b hb =>
      (x.lip a ha b hb).trans (mul_le_mul_of_nonneg_right hL dist_nonneg) }

def Uniform (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ) : Prop :=
  ∀ (d : Coeff F) (k l m r : ℕ) (p : ℝ), 0 ≤ p → k+1 ≤ r →
    2*((r-(k+1))+(r-(l+1))+(r-(m+1)))-(r-(k+1))+2 ≤ r →
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ b : ℝ, b₀ ≤ b → ∀ A : ℝ,
    ∀ᶠ t : ℕ in atTop, ∀ {X L : ℝ} (e : Choice d (S t) X)
      (x : Test F P k (e.B ∪ e.D) L)
      (y : Test F P l (e.A ∪ e.D) L)
      (z : Test F P m (e.A ∪ e.B) L),
      L ≤ exp (A*t) → Balanced (k:=k) (l:=l) (m:=m) e r → BlockSplit.Product x →
      ‖((height t ^ r) ^ Fintype.card (Axis F)) • solutions (w t) (height t) e x y z -
        (∫ β in CenterIntegral.box (Axis F) b t, target (height t) e x y z β)‖ ≤ 4*exp (-p*t)

include h hg he in
theorem uniform : Uniform F P S w := by
  intro d k l m r p hp hk hbgt
  obtain ⟨b₀,h₀,hr⟩ := RemainderBound.uniform F P h hg.sieve d k l m r p hk hbgt
  refine ⟨b₀,h₀,?_⟩
  intro b hb A
  let B := max (max A (b+1)) (2*(p+(Fintype.card (Axis F) : ℝ)*b+2))
  have hab : A ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hlt : b < B := (lt_add_one b).trans_le ((le_max_right _ _).trans (le_max_left _ _))
  have hB : 2*(p+(Fintype.card (Axis F) : ℝ)*b+2) ≤ B := le_max_right _ _
  have hb' : 0 ≤ b := zero_le_one.trans (h₀.trans hb)
  filter_upwards [hr b B hb hlt,he d k l m r p b B hp hb' hlt hB,hg.sieve 0 0 le_rfl le_rfl]
    with t hR hE hd X L e x y z hL hbal hx
  have valid : ∀ j, ∀ a ∈ S t j, a ≠ 0 := fun j a ha => (hd.1.valid _ _ ha).1
  let v := AllCandidates.full d valid (exp_pos (B*t)) e.ab e.ac e.bc e.retained
  have hM := hL.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg _)))
  let x' := widen F P x hM
  let y' := widen F P y hM
  let z' := widen F P z hM
  have h₁ := hE v x' y' z' hbal
  have h₂ := hR v x' y' z' hbal hx rfl
  have hpos : 0 ≤ (height t ^ r)^Fintype.card (Axis F) := by unfold height; positivity
  exact compare hpos h₁ ((mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hpos).trans h₂)

include h in
theorem laws [Nonempty C] :
    ∃ (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ),
      System F P S w ∧ Uniform F P S w := by
  obtain ⟨S,w,hg,_,he⟩ := ResidualArc.laws F P h
  exact ⟨S,w,hg,uniform F P h hg he⟩

end TruncatedCount
#print axioms TruncatedCount.compare
#print axioms TruncatedCount.uniform
#print axioms TruncatedCount.laws
