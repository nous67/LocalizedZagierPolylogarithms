import SlopeLocal

/-!
# Pointwise localization with the full conductor

The prescribed-factor budget permits a split with a short side of
length one more than the number frozen in the other two groups. The
slope estimate first controls the reduced conductor. Multiplication by
the gcd restores the full height and leaves a loss which the large-value
threshold absorbs. The boundary of the large-value region is included.
-/

noncomputable section
open NumberField Finset Filter Real WeightFive.FourierCount
open scoped Classical
namespace Pointwise
open TileScales GlobalSieve MainData CenterFamily

theorem above {d h k t : ℕ} {f : ℝ} (hf : BelowThreshold.threshold d h k t ≤ f) :
    0 < f^2 ∧ 1 ≤ f^2 * (height t ^ d)^(h+k) * SlopeCount.scale t ^ d := by
  rcases hf.eq_or_lt with he | ht
  · rw [← he, SlopeHeight.identity]
    exact ⟨pow_pos (BelowThreshold.threshold_pos _ _ _ _) _,le_rfl⟩
  · exact SlopeHeight.above ht

theorem restore (F : Type) [Field F] [NumberField F]
    (θ : F) (β : Axis F → ℝ) (a : 𝓞 F) {q L : ℝ}
    (h : q * ((Ideal.absNorm (ArcHeight.reduced F θ a):ℝ) * ArcHeight.volume F β) ≤ L) :
    q * ArcHeight.size F θ β ≤ L * (Ideal.absNorm (ArcHeight.divisor F θ a):ℝ) := by
  rw [ArcHeight.height_factor F θ a β, mul_comm (Ideal.absNorm (ArcHeight.divisor F θ a) : ℝ),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

variable (F : Type) [Field F] [NumberField F] {C : Type*} [Fintype C]
  (P : Family (Axis F) C)
  {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}

/-- A single exponential loss works for all assignments and product tests.
The test Lipschitz constant and the choice's conductor cutoff need no bound. -/
theorem uniform
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
    (hg : FrozenLaws.Good F P S w) (d : Coeff F) (g j l r k : ℕ)
    (hr : g+k+1 = r) (hbudget : 2*(g+j+l)-g+2 ≤ r) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ t : ℕ in atTop,
      ∀ {X Ltest : ℝ} (e : Choice d (S t) X) (x : Test F P k (e.B ∪ e.D) Ltest),
      e.A.card = g → e.B.card = j → e.D.card = l → BlockSplit.Product x →
      ∀ α : UnitAddTorus (Axis F),
      BelowThreshold.threshold (Fintype.card (Axis F)) e.B.card e.D.card t ≤
        ‖TorusSum.polynomial (draw (S t) (height t) x) (w t) (freeze d.a e.A e.u) α‖ →
      ∃ (θ : F) (β : Axis F → ℝ),
        α = TorusBox.scaled (TraceCenter.center F θ) (height t^r) β ∧
        ArcHeight.size F θ β ≤ (height t^(g+j+l))^(Module.finrank ℚ F) *
          PacketDecay.scale (Module.finrank ℚ F) t ∧
        ‖TorusSum.polynomial (draw (S t) (height t) x) (w t) (freeze d.a e.A e.u) α‖^2 *
          ArcHeight.size F θ β ≤ exp (L*t) *
            (Ideal.absNorm (ArcHeight.divisor F θ (freeze d.a e.A e.u)):ℝ) := by
  let m := j+l
  let u := k+1-(m+1)
  have hu : m+1 ≤ u := by omega
  have hsplit : u+(m+1) = k+1 := by omega
  have hscale : g+u+(m+1) = r := by omega
  have hd : 1 ≤ Module.finrank ℚ F := Module.finrank_pos
  have hcard : Fintype.card (Axis F) = Module.finrank ℚ F := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank]
  obtain ⟨c,K,hc,hK,hs⟩ := FrozenSize.eventual F P h hg d
  obtain ⟨L,hL,hlocal⟩ := SlopeLocal.uniform F P h hg hc g u m hu
  refine ⟨L,hL,?_⟩
  filter_upwards [hs,hlocal,SlopeHeight.upper hd L K hK] with
    t hf ht hup X Ltest e x hA hB hD hx α hα
  let a := freeze d.a e.A e.u
  obtain ⟨ha,hemb,hgcd⟩ := hf e
  rw [hA] at hemb hgcd
  rw [hB,hD,hcard] at hα
  obtain ⟨hq,hlarge⟩ := above hα
  obtain ⟨θ,β,he,hred⟩ := ht x hx hsplit a ha hemb α hq hlarge
  rw [hscale] at he
  have hfull := restore F θ β a hred
  refine ⟨θ,β,he,?_,hfull⟩
  rw [Nat.add_assoc g j l]
  exact hup g m hq (zero_le_one.trans (ArcHeight.size_one F θ β)) hlarge
    (hfull.trans (mul_le_mul_of_nonneg_left
      (hgcd _ (TraceCenter.nonzero F θ)) (exp_pos _).le))

end Pointwise
#print axioms Pointwise.above
#print axioms Pointwise.restore
#print axioms Pointwise.uniform
