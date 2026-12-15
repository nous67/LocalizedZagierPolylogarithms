import ArcHeight
import AllCandidates
import ArcFamily
import DyadicBins

/-!
# Counting the assigned packets

The three gcd ideals divide the product of the frozen principal ideals,
so the same finite list at residual norm one suffices for each of them.
The fourth coordinate records the upper endpoint of the dyadic height
range. The total cost is independent of the conductor cutoff in the
choice of prescribed values.
-/

noncomputable section
open NumberField Finset Filter Real Module.Free
open scoped Classical

namespace PacketCount
open TileScales CenterFamily MainData GlobalSieve

abbrev Index (F : Type) [Field F] :=
  Ideal (𝓞 F) × Ideal (𝓞 F) × Ideal (𝓞 F) × ℕ

variable {F : Type} [Field F] [NumberField F] {C : Type*}
    {d : Coeff F} {S : C → Finset (𝓞 F)} {X : ℝ}

def levels (e : Choice d S X) : Finset (Ideal (𝓞 F)) :=
  AllCandidates.V 1 (freeze d.a e.A e.u) (freeze d.b e.B e.u) (freeze d.c e.D e.u)

def list (e : Choice d S X) (s t : ℕ) : Finset (Index F) :=
  levels e ×ˢ (levels e ×ˢ (levels e ×ˢ range (DyadicBins.depth (Module.finrank ℚ F) s t + 1)))

theorem bin {d s t : ℕ} {X : ℝ} (h₁ : 1 ≤ X)
    (h₂ : X ≤ (height t^s)^d * PacketDecay.scale d t) :
    ∃ n < DyadicBins.depth d s t + 1, X ≤ (2:ℝ)^n ∧ (2:ℝ)^n ≤ 2*X := by
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near h₁ (by norm_num : (1:ℝ) < 2)
  have hs : (2:ℝ)^j < (2:ℝ)^DyadicBins.depth d s t := by
    refine hj.trans_lt ((show X < 2*X by linarith only [h₁]).trans_le ?_)
    refine (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [← mul_assoc]
    exact DyadicBins.cover d s t
  have hlt : j < DyadicBins.depth d s t := by
    by_contra! h
    exact hs.not_ge (pow_le_pow_right₀ (by norm_num) h)
  exact ⟨j+1,Nat.succ_lt_succ hlt,hj'.le,by rw [pow_succ']; gcongr⟩

theorem mem_of_dvd (hS : ∀ j, ∀ x ∈ S j, x ≠ 0) (e : Choice d S X)
    {q : Ideal (𝓞 F)} (hd : q ∣ Ideal.span {freeze d.a e.A e.u} *
      Ideal.span {freeze d.b e.B e.u} * Ideal.span {freeze d.c e.D e.u}) :
    q ∈ levels e := by
  obtain ⟨ha,hb,hc⟩ := AllCandidates.frozen_ne d hS e.retained
  have hn : Ideal.span {freeze d.a e.A e.u} * Ideal.span {freeze d.b e.B e.u} *
      Ideal.span {freeze d.c e.D e.u} ≠ (0 : Ideal (𝓞 F)) :=
    mul_ne_zero (mul_ne_zero (mt Ideal.span_singleton_eq_bot.mp ha)
      (mt Ideal.span_singleton_eq_bot.mp hb)) (mt Ideal.span_singleton_eq_bot.mp hc)
  exact (AllCandidates.mem zero_lt_one ha hb hc q).mpr
    ⟨ne_zero_of_dvd_ne_zero hn hd,1,one_ne_zero,by simp,by simpa only [one_mul] using hd⟩

theorem divisors (hS : ∀ j, ∀ x ∈ S j, x ≠ 0) (e : Choice d S X) (θ : F) :
    ArcHeight.divisor F θ (freeze d.a e.A e.u) ∈ levels e ∧
    ArcHeight.divisor F θ (freeze d.b e.B e.u) ∈ levels e ∧
    ArcHeight.divisor F θ (freeze d.c e.D e.u) ∈ levels e := by
  have hd (a : 𝓞 F) : ArcHeight.divisor F θ a ∣ Ideal.span {a} :=
    Ideal.dvd_iff_le.mpr le_sup_right
  exact ⟨mem_of_dvd hS e (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hd _) _) _),
    mem_of_dvd hS e (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hd _) _) _),
    mem_of_dvd hS e (dvd_mul_of_dvd_right (hd _) _)⟩

variable (F : Type) [Field F] [NumberField F] [Fintype C]
    (P : Family (ChooseBasisIndex ℤ (𝓞 F)) C)
    {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
    (hg : FrozenLaws.Good F P S w) (d : Coeff F)

include h hg

theorem uniform :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t : ℕ in atTop, ∀ {X : ℝ} (e : Choice d (S t) X),
      ((levels e).card : ℝ) ≤ exp (K*t) ∧
      ∀ θ : F, ArcHeight.divisor F θ (freeze d.a e.A e.u) ∈ levels e ∧
        ArcHeight.divisor F θ (freeze d.b e.B e.u) ∈ levels e ∧
        ArcHeight.divisor F θ (freeze d.c e.D e.u) ∈ levels e := by
  obtain ⟨hab,hc⟩ := mul_ne_zero_iff.mp d.ne
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hab
  obtain ⟨K,hK,hs⟩ := ArcFamily.uniform F P h hg ha hb hc d.ab d.ac d.bc
    (show (0:ℝ) ≤ 0 from le_rfl)
  refine ⟨K,hK,?_⟩
  filter_upwards [hg 0 0 le_rfl le_rfl,hs] with t g ht X e
  have hS : ∀ j, ∀ x ∈ S t j, x ≠ 0 := fun j x hx => (g.1.valid j x hx).1
  obtain ⟨ha',hb',hc'⟩ := AllCandidates.frozen_ne d hS e.retained
  refine ⟨(ht e.A e.B e.D e.u (levels e) e.ab e.ac e.bc e.retained ?_).1,divisors hS e⟩
  intro q hq
  rw [zero_mul,exp_zero]
  exact (AllCandidates.mem zero_lt_one ha' hb' hc' q).mp hq

theorem mem :
    ∀ᶠ t : ℕ in atTop, ∀ {X : ℝ} (e : Choice d (S t) X) (θ : F),
      ArcHeight.divisor F θ (freeze d.a e.A e.u) ∈ levels e ∧
      ArcHeight.divisor F θ (freeze d.b e.B e.u) ∈ levels e ∧
      ArcHeight.divisor F θ (freeze d.c e.D e.u) ∈ levels e := by
  obtain ⟨_,_,hu⟩ := uniform F P h hg d
  filter_upwards [hu] with t ht X e
  exact (ht e).2

theorem card (s : ℕ) :
    ∃ Δ : ℝ, 0 ≤ Δ ∧ ∀ᶠ t : ℕ in atTop, ∀ {X : ℝ} (e : Choice d (S t) X),
      ((list e s t).card : ℝ) ≤ exp (Δ*t) := by
  obtain ⟨K,hK,hu⟩ := uniform F P h hg d
  refine ⟨3*K+1,by positivity,?_⟩
  filter_upwards [hu,DyadicBins.cost F s] with t ht hc X e
  let n := DyadicBins.depth (Module.finrank ℚ F) s t + 1
  have he : Function.Injective (fun i : Fin n => fun _ : InfinitePlace F => i) := by
    intro i j hij
    exact congrFun hij (Classical.arbitrary (InfinitePlace F))
  have hn : (n:ℝ) ≤ exp t := by
    have hle := Fintype.card_le_of_injective _ he
    rw [Fintype.card_fin] at hle
    exact (Nat.cast_le.mpr hle).trans hc
  have hl := (ht e).1
  simp only [list,card_product,card_range,Nat.cast_mul]
  calc
    _ ≤ exp (K*t) * (exp (K*t) * (exp (K*t) * exp t)) := by
      change (levels e).card * ((levels e).card * ((levels e).card * (n:ℝ))) ≤ _
      gcongr
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

end PacketCount
#print axioms PacketCount.bin
#print axioms PacketCount.mem_of_dvd
#print axioms PacketCount.divisors
#print axioms PacketCount.uniform
#print axioms PacketCount.mem
#print axioms PacketCount.card
