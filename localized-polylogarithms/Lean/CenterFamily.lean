import ArcLaws
import ArcReplace

/-!
# Conditional counts at bounded residual conductor

Over all large-prime levels the estimate takes absolute values inside
the sum over centers. At the coprime levels the target uses the fixed
coefficient ideal term with the three unmodulated means. The estimate
is uniform in the finite family of levels and every permitted test.
-/
noncomputable section
open NumberField Finset Filter Real Module.Free
open scoped Classical
namespace CenterFamily
open ArcTest ArcCompare TileScales ArcLaws ArcReplace
set_option maxHeartbeats 1800000
variable {F : Type} [Field F] [NumberField F] {C : Type*} [Fintype C]
    {S : C → Finset (𝓞 F)} {k l m : ℕ}
    (w : C → 𝓞 F → ℝ) (x : Block S k) (y : Block S l) (z : Block S m)

def charge (W : ℝ) (q : Ideal (𝓞 F)) (a b c : 𝓞 F) (target : ℂ) : ℝ :=
  if Large W q then ∑ χ ∈ exactSet q, ‖value w x y z q a b c χ‖
  else ‖block w x y z q a b c - factor w x y z * target‖

theorem charge_le {q : Ideal (𝓞 F)} {a b c : 𝓞 F} {H X δ W : ℝ} {A B D : Finset C}
    (hw : ∀ i, ∀ e ∈ S i, 0 ≤ w i e) (ht : ∀ i, ∑ e ∈ S i, w i e = 1)
    (hd : 0 ≤ δ) (hδ : δ^2 ≤ X)
    (hx : Admissible x H X A) (hy : Admissible y H X B) (hz : Admissible z H X D)
    (h₁ : Ready S w k H X W δ) (h₂ : Ready S w l H X W δ) (h₃ : Ready S w m H X W δ)
    (f : FrozenFrame.Frame F S X q a b c A B D) :
    charge w x y z W q a b c (principal W q a b c) ≤ 9*X*δ := by
  by_cases hl : Large W q
  · letI : Finite (𝓞 F ⧸ q) :=
      (Ideal.absNorm_ne_zero_iff q).mp (mt Ideal.absNorm_eq_zero_iff.mp f.hq)
    letI : Fintype (𝓞 F ⧸ q) := Fintype.ofFinite _
    have h := packet w x y z hw ht hd hδ hx hy hz h₁ h₂ h₃ f (exactSet q)
      (fun χ hχ => (ArcCompare.mem f.hq χ).mp hχ)
    simpa only [charge, prediction, if_pos hl, sub_zero] using h
  · simpa only [charge, ArcReplace.principal, if_neg hl] using
      full w x y z hw ht hd hδ hx hy hz h₁ h₂ h₃ f

theorem aggregate (W : ℝ) (V : Finset (Ideal (𝓞 F))) (a b c a₀ b₀ c₀ : 𝓞 F) :
    ‖(∑ q ∈ V, block w x y z q a b c) -
      factor w x y z * ∑ q ∈ V, principal W q a₀ b₀ c₀‖ ≤
      ∑ q ∈ V, charge w x y z W q a b c (principal W q a₀ b₀ c₀) := by
  rw [mul_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_)
  by_cases h : Large W q
  · simp only [charge,ArcReplace.principal,if_pos h,mul_zero,sub_zero,block]
    exact norm_sum_le _ _
  · simp only [charge,if_neg h,le_refl]

def Candidates (X : ℝ) (V : Finset (Ideal (𝓞 F))) (a b c : 𝓞 F) : Prop :=
  ∀ q ∈ V, q ≠ ⊥ ∧ ∃ D : Ideal (𝓞 F), D ≠ ⊥ ∧ (Ideal.absNorm D : ℝ) ≤ X ∧
    q ∣ D * Ideal.span {a} * Ideal.span {b} * Ideal.span {c}

def freeze (a : 𝓞 F) (T : Finset C) (u : C → 𝓞 F) := a * ∏ j ∈ T, u j

variable (F) (P : GlobalSieve.Family (ChooseBasisIndex ℤ (𝓞 F)) C)
    {S' : ℕ → C → Finset (𝓞 F)} {w' : ℕ → C → 𝓞 F → ℝ}

theorem uniform
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
    (hg : System F P S' w') {a b c : 𝓞 F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (k l m : ℕ) {p d : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ d) :
    ∀ᶠ t : ℕ in atTop, ∀ (A B D : Finset C) (u : C → 𝓞 F)
      (V : Finset (Ideal (𝓞 F))), Disjoint A B → Disjoint A D → Disjoint B D →
      (∀ j ∈ A ∪ B ∪ D, u j ∈ S' t j) →
      Candidates (exp (d*t)) V (freeze a A u) (freeze b B u) (freeze c D u) →
      ∀ (x : Block (S' t) k) (y : Block (S' t) l) (z : Block (S' t) m),
      Admissible x (height t) (exp ((d+1)*t)) (B ∪ D) →
      Admissible y (height t) (exp ((d+1)*t)) (A ∪ D) →
      Admissible z (height t) (exp ((d+1)*t)) (A ∪ B) →
      (∑ q ∈ V, charge (w' t) x y z (exp ((t:ℝ)^2)) q (freeze a A u) (freeze b B u)
        (freeze c D u) (principal (exp ((t:ℝ)^2)) q a b c)) ≤ exp (-p*t) := by
  obtain ⟨K,hK,hframe⟩ := ArcFamily.uniform F P h hg.sieve ha hb hc hab hac hbc hd
  let b₀ := d+1
  let N := p+K+b₀+10
  have hb₀ : 0 ≤ b₀ := by unfold b₀; positivity
  have hN : 0 ≤ N := by unfold N; positivity
  filter_upwards [hframe, hg.sieve 0 0 le_rfl le_rfl, ArcLaws.decay hp hK hb₀,
    hg.mix k N b₀ hN hb₀, hg.mix l N b₀ hN hb₀, hg.mix m N b₀ hN hb₀]
    with t hf G hdec h₁ h₂ h₃ A B D u V hAB hAD hBD hu hV x y z hx hy hz
  obtain ⟨hcard,hr,hfr⟩ := hf A B D u V hAB hAD hBD hu hV
  let X := exp (b₀*t)
  let δ := exp (-N*t)
  have he : ∀ q ∈ V, charge (w' t) x y z (exp ((t:ℝ)^2)) q (freeze a A u) (freeze b B u)
      (freeze c D u) (principal (exp ((t:ℝ)^2)) q a b c) ≤ 9*X*δ := by
    intro q hq
    rw [← ArcReplace.eq F _ q (hV q hq).1 a b c A B D u hr]
    exact charge_le (w' t) x y z (fun i e h' => (G.1.atom i e h').1.le) G.1.total
      (exp_pos _).le hdec.1 hx hy hz h₁ h₂ h₃ (hfr q hq)
  refine (sum_le_sum he).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hcard (by unfold X δ; positivity)).trans hdec.2

end CenterFamily
#print axioms CenterFamily.charge_le
#print axioms CenterFamily.aggregate
#print axioms CenterFamily.uniform
