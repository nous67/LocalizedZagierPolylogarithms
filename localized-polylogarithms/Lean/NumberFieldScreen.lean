import PrimitiveFlags
import PrimeIncidence
import NetPrune
import ScreenDecay
import LargeDivisors
import GluingScreen
import SupportWindow

/-!
# Removing exceptional conductors simultaneously over a number field

All tests refer to the original laws. The single deletion is pulled
back from a common alphabet. The correlation conclusion holds at every
label, including those whose supports do not meet the conductor.
-/
noncomputable section
open scoped Classical
open NumberField Finset Filter Real
namespace NumberFieldScreen
open RoughPrime TileScales GluingScreen

variable {F : Type} [Field F] [NumberField F] {J C : Type*}

/-- The character test with the conductor bound X. The labels on the
retained factor and on the correlation are independent. -/
def Cancellation (z : 𝓞 F → J → ℝ) (X ε : ℝ) (T : C → Finset (𝓞 F))
    (w : C → 𝓞 F → ℝ) : Prop :=
  ∀ i, ∀ x ∈ T i, ∀ q : Ideal (𝓞 F), q ≠ ⊥ → (Ideal.absNorm q : ℝ) ≤ X →
    (∃ p : Pr F, q ≤ p.asIdeal ∧ x ∈ p.asIdeal) →
    ∀ χ : MulChar (𝓞 F ⧸ q) ℂ, PrimitiveOrthogonality.Primitive χ →
    ∀ j, ∀ R : J → Set ℝ, (∀ l, (R l).OrdConnected) →
    ‖∑ y ∈ T j with ∀ l, z y l ∈ R l,
      (w j y : ℂ) * χ (Ideal.Quotient.mk q y)‖ ≤ ε

structure Screen (z : 𝓞 F → J → ℝ) (X ε : ℝ)
    (S : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ) (T : C → Finset (𝓞 F)) : Prop where
  subset : ∀ i, T i ⊆ S i
  loss : ∀ i, 1 - ∑ x ∈ T i, w i x ≤ ε
  cancel : Cancellation z X ε T (GlobalPruning.condition T w)

theorem Screen.mono {z : 𝓞 F → J → ℝ} {X ε X' ε' : ℝ}
    {S T : C → Finset (𝓞 F)} {w : C → 𝓞 F → ℝ} (s : Screen z X ε S w T)
    (hx : X' ≤ X) (he : ε ≤ ε') : Screen z X' ε' S w T :=
  ⟨s.subset, fun i => (s.loss i).trans he, fun i x hx' q hq hn =>
    fun hp χ hχ j R hR => (s.cancel i x hx' q hq (hn.trans hx) hp χ hχ j R hR).trans he⟩

def divisors (W : ℝ) (S : Finset (𝓞 F)) (x : S) :=
  LargeDivisors.big F W (Ideal.span {x.val})

theorem mem_divisors {S : Finset (𝓞 F)} {W : ℝ} (hw : 0 < W)
    (x : S) (hx : x.val ≠ 0) (hr : rough F W x.val) (p : Pr F) :
    p ∈ divisors W S x ↔ x.val ∈ p.asIdeal := by
  have hn : Ideal.span {x.val} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hx
  rw [divisors, LargeDivisors.mem F W hn,Ideal.span_singleton_le_iff_mem]
  exact ⟨And.right, fun h => ⟨lt_of_not_ge fun hp => hr p
    ((SingularProduct.mem_primesUpTo F hw p).mpr hp) h, h⟩⟩

variable [Fintype C] [Fintype J]

theorem one_scale (S : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ) (z : 𝓞 F → J → ℝ)
    {W X B b δ : ℝ} {K : ℕ}
    (hw : 0 < W) (hX : 0 < X)
    (hz : ∀ x ∈ sites S, x ≠ 0) (hr : ∀ x ∈ sites S, rough F W x)
    (ha : ∀ i, ∀ x ∈ S i, 0 < w i x) (ht : ∀ i, ∑ x ∈ S i, w i x = 1)
    (hδ : 0 < δ) (hhalf : δ ≤ 1/2)
    (hB : ∀ i, ∀ a : ↥(sites S) → ℝ, (∀ y, 0 ≤ a y) → (∀ y, a y ≤ extend S w i y) →
      ((ScreenPrune.flags a (PrimitiveFlags.values (sites S) X) δ).card : ℝ) ≤ B)
    (hK : ∀ q : ↥(TileIndex.moduli F X), (LargeDivisors.big F W q.val).card ≤ K)
    (hb : 0 ≤ b)
    (hpack : ∀ i, ∀ p : Pr F, ∑ y : ↥(sites S) with y.val ∈ p.asIdeal, extend S w i y ≤ b)
    (hcost : ((Fintype.card C : ℝ) * (((⌊1/δ⌋₊ : ℝ)+1)^(2*Fintype.card J))) *
      (B * K) * b ≤ δ) :
    ∃ T, Screen z X (2*δ + 2*(Fintype.card J:ℝ)*δ + δ) S w T := by
  have hp (i : C) (x : ↥(sites S)) : 0 ≤ extend S w i x := by
    unfold extend
    split_ifs with hx
    · exact (ha i _ hx).le
    · exact le_rfl
  have he (y : ↥(sites S)) (p : Pr F) :=
    mem_divisors hw y (hz _ y.property) (hr _ y.property) p
  have hpack' (i : C) (p : Pr F) :
      ∑ y : ↥(sites S) with p ∈ divisors W (sites S) y, extend S w i y ≤ b := by
    simp only [he]
    exact hpack i p
  obtain ⟨T, hloss, hcorr⟩ := NetPrune.cut (extend S w) (fun x => z x.val)
    (divisors W (sites S)) (PrimitiveFlags.values (sites S) X)
    (fun q => LargeDivisors.big F W q.val) hp (prob S w ht) hδ hhalf
    hB hK hb hpack' hcost (PrimitiveFlags.norm_le (sites S) X)
  refine ⟨cut S T, fun _ => filter_subset _ _, ?_, ?_⟩
  · intro i
    rw [GluingScreen.loss]
    exact (hloss i).trans (le_add_of_nonneg_left (by positivity))
  intro i x hx q hq hn hf χ hχ j R hR
  have hx' := (mem_filter.mp hx).1
  let y : ↥(sites S) := ⟨x,mem_biUnion.mpr ⟨i,mem_univ _,hx'⟩⟩
  have hy := ((GluingScreen.mem S T i y).mp hx).1
  have hy' : extend S w i y ≠ 0 := by
    simpa only [extend, y, if_pos hx'] using (ha i x hx').ne'
  let Q : ↥(TileIndex.moduli F X) := ⟨q, (TileIndex.mem F hX q).mpr ⟨hq,hn⟩⟩
  obtain ⟨p,hpq,hpx⟩ := hf
  have hpy := (he y p).mpr hpx
  have hnz : Ideal.span {y.val} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (hz _ y.property)
  have hlarge := ((LargeDivisors.mem F W hnz p).mp hpy).1
  have hpq' : p ∈ LargeDivisors.big F W Q.val :=
    (LargeDivisors.mem F W hq p).mpr ⟨hlarge,hpq⟩
  have hgl := GluingScreen.sum_eq S w T j (fun y => ∀ l, z y l ∈ R l)
    (fun x => χ (Ideal.Quotient.mk q x))
  have htest := hcorr i y hy hy' Q ⟨p,hpq',hpy⟩ ⟨χ,hχ⟩ j R hR
  refine le_trans (le_of_eq (congrArg (fun u : ℂ => ‖u‖) ?_)) htest
  refine Eq.trans ?_ (hgl.trans ?_)
  · apply sum_congr _ (fun _ _ => rfl)
    ext u
    simp only [mem_filter]
  · refine sum_congr ?_ (fun u _ => ?_)
    · ext u; simp only [RectangleNet.box,mem_filter]
    · by_cases hu : u ∈ T <;> simp [WeightFive.UniformPruning.conditioned, hu, PrimitiveFlags.values, Q]

end NumberFieldScreen
namespace NumberFieldScreen
open RoughPrime TileScales GluingScreen

variable (F : Type) [Field F] [NumberField F] (C : Type*) [Fintype C]
local notation "Idx" => Module.Free.ChooseBasisIndex ℤ (𝓞 F)

/-- Before diagonalization, a single scale can handle every subset of
a given family. H^B is the conductor norm threshold. -/
theorem fixed {l A P : ℝ} (hl : 0 < l) (ha : 0 ≤ A) (hp : 0 ≤ P)
    (B : ℕ) (E : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ (S : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ)
      (z : 𝓞 F → Idx → ℝ),
      (∀ x ∈ sites S, x ≠ 0) → (∀ x ∈ sites S, rough F (exp ((t:ℝ)^2)) x) →
      (∀ x ∈ sites S, ∀ σ : F →+* ℂ, l*height t ≤ ‖σ (algebraMap (𝓞 F) F x)‖ ∧
        ‖σ (algebraMap (𝓞 F) F x)‖ ≤ A*height t) →
      (∀ i, ∀ x ∈ S i, 0 < w i x ∧ w i x ≤ exp (E*t)/(height t)^Module.finrank ℚ F) →
      (∀ i, ∑ x ∈ S i, w i x = 1) →
      ∃ T, Screen z ((height t)^B) (exp (-P*t)) S w T := by
  let k := 2*B+1
  let U := (TileWindow.centers F (A/l) 1 1).card
  let d := Module.finrank ℚ F
  have hd : Fintype.card Idx = d := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank]
  obtain ⟨D,hD,hcube⟩ := ProductCube.bound F A k ha
  filter_upwards [ScreenDecay.bounds d (Fintype.card C) B k U (Nat.lt_succ_self _) ha hD hp
      (J := E), TileLaws.eventual F C ha hp, eventually_gt_atTop 0]
      with t hb hn ht S w z hz hr hbox hatom htotal
  let H := height t
  let W := exp ((t:ℝ)^2)
  let K := (10*d+1)*t
  let X := H^B
  let δ := exp (-(P+1)*t)
  let L := exp (E*t)/H^d
  let V := (D * H^k)^d * (((U:ℝ)*2^(k*K))^k * L^k)
  let r := (4*A)^d * exp (E*t) / W
  have hh : 0 < H := exp_pos _
  have hw : 1 < W := one_lt_exp_iff.mpr (by positivity)
  have hw0 : 0 < W := exp_pos _
  have hX : 0 < X := by unfold X; positivity
  have hδ : 0 < δ := exp_pos _
  have hu (x) hx σ := (hbox x hx σ).2
  obtain ⟨c,M,hm,hM,hp'⟩ := hcube H (one_le_exp_iff.mpr (by positivity)) (sites S) hu
  obtain ⟨hhalf,hsmall,hcost,hend⟩ := hb
  have hwt (i : C) (x : ↥(sites S)) : extend S w i x ≤ L := by
    unfold extend
    split_ifs with hx
    · exact (hatom i _ hx).2
    · unfold L; positivity
  have hflags (i : C) (a : ↥(sites S) → ℝ) (ha' : ∀ y, 0 ≤ a y)
      (hle : ∀ y, a y ≤ extend S w i y) :
      ((ScreenPrune.flags a (PrimitiveFlags.values (sites S) X) δ).card : ℝ) ≤ 2*V/δ^(2*k) :=
    PrimitiveFlags.size (sites S) k hl ha hh hw hX hδ (L := L) (by unfold L; positivity) hD
      hn.2.2.1 hr hbox c M hm hM hp' a
      (fun x => ⟨ha' x,(hle x).trans (hwt i x)⟩)
      ((sum_le_sum fun x _ => hle x).trans_eq (prob S w htotal i)) hsmall
  have hbig (q : ↥(TileIndex.moduli F X)) :
      (LargeDivisors.big F W q.val).card ≤ 10*B*t+1 :=
    LargeDivisors.count F (TileIndex.ne_bot F q) t B ht ((TileIndex.mem F hX _).mp q.property).2
  have hpack (i : C) (p : Pr F) :
      ∑ y : ↥(sites S) with y.val ∈ p.asIdeal, extend S w i y ≤ r :=
    PrimeIncidence.bound (sites S) hw0 hh ha (exp_pos (E*t)).le hz hr hu
      (extend S w i) (hwt i) p
  have hcost' : ((Fintype.card C:ℝ) * (((⌊1/δ⌋₊:ℝ)+1)^(2*Fintype.card Idx))) *
        (2*V/δ^(2*k) * ((10*B*t+1:ℕ):ℝ)) * r ≤ δ := by rw [hd]; exact hcost
  obtain ⟨T,hT⟩ := one_scale S w z hw0 hX hz hr (fun i x hx => (hatom i x hx).1)
    htotal hδ hhalf hflags hbig (b := r) (by unfold r; positivity) hpack hcost'
  exact ⟨T,hT.mono le_rfl (by rw [hd]; exact hend)⟩

end NumberFieldScreen
#print axioms NumberFieldScreen.one_scale
#print axioms NumberFieldScreen.fixed
