import ArcTest
import LargeLevel
import UnitDescent
import FrozenFrame

/-!
# A uniform estimate over all or any subset of the exact centers

The source is an additive character at the original conductor. The three
image levels can be much smaller. Their squared errors enter with no
multiplicity loss. For a large prime in the source the model vanishes.
-/
noncomputable section
open NumberField Finset
open scoped Classical
namespace ArcCompare
open ArcTest ConductorImage UnitDescent
set_option maxHeartbeats 1300000
variable {F : Type} [Field F] [NumberField F] {C : Type*} [Fintype C]
  {S : C → Finset (𝓞 F)} {k l m : ℕ}

def exactSet (q : Ideal (𝓞 F)) : Finset (AddChar (𝓞 F ⧸ q) ℂ) :=
  if h : q ≠ ⊥ then
    letI : Finite (𝓞 F ⧸ q) := (Ideal.absNorm_ne_zero_iff q).mp
      (mt Ideal.absNorm_eq_zero_iff.mp h)
    letI : Fintype (𝓞 F ⧸ q) := Fintype.ofFinite _
    univ.filter ExactLevel.Exact
  else ∅

theorem mem {q : Ideal (𝓞 F)} (hq : q ≠ ⊥) (χ : AddChar (𝓞 F ⧸ q) ℂ) :
    χ ∈ exactSet q ↔ ExactLevel.Exact χ := by simp [exactSet,hq]

variable (w : C → 𝓞 F → ℝ) (x : Block S k) (y : Block S l) (z : Block S m)

def value (q : Ideal (𝓞 F)) (a b c : 𝓞 F) (χ : AddChar (𝓞 F ⧸ q) ℂ) :=
  wave x w q a χ * wave y w q b χ * wave z w q c χ

def block (q : Ideal (𝓞 F)) (a b c : 𝓞 F) :=
  ∑ χ ∈ exactSet q, value w x y z q a b c χ

def factor := mean x w * mean y w * mean z w

def prediction (W : ℝ) (q : Ideal (𝓞 F)) [Fintype (𝓞 F ⧸ q)]
    (a b c : 𝓞 F) (χ : AddChar (𝓞 F ⧸ q) ℂ) :=
  if Large W q then 0 else factor w x y z * (average q a χ * average q b χ * average q c χ)

variable {q r s u : Ideal (𝓞 F)} {a b c : 𝓞 F} {W H X δ : ℝ}

theorem prediction_eq [Fintype (𝓞 F ⧸ q)] [Fintype (𝓞 F ⧸ r)]
    [Fintype (𝓞 F ⧸ s)] [Fintype (𝓞 F ⧸ u)]
    (hq : q ≠ ⊥) (hab : IsCoprime a b)
    (ha : q = (q ⊔ Ideal.span {a}) * r) (hb : q = (q ⊔ Ideal.span {b}) * s)
    (hc : q = (q ⊔ Ideal.span {c}) * u) (χ : AddChar (𝓞 F ⧸ q) ℂ) :
    prediction w x y z W q a b c χ =
      model x w W r (descend a ha χ) * model y w W s (descend b hb χ) *
        model z w W u (descend c hc χ) := by
  by_cases h : Large W q
  · rw [prediction,if_pos h]
    obtain ⟨p,hp,hn⟩ := h
    obtain hl|hl := LargeLevel.either hq hab ha hb (p := p) hp
    · have hr : Large W r := ⟨p,hl,hn⟩
      simp [model,hr]
    · have hs : Large W s := ⟨p,hl,hn⟩
      simp [model,hs]
  have small {d e : Ideal (𝓞 F)} (he : q = e*d) : ¬Large W d := by
    rintro ⟨p,hp,hn⟩
    exact h ⟨p,(le_of_eq he).trans (Ideal.mul_le_left.trans hp),hn⟩
  simp only [prediction,if_neg h,model,if_neg (small ha),if_neg (small hb),
    if_neg (small hc), UnitDescent.eq, factor]
  ring

def Ready (S : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ) (k : ℕ) (H X W δ : ℝ) : Prop :=
  ∀ (T : Finset C) (r : Ideal (𝓞 F)), T.card ≤ k → FrozenLaws.Allowed F S X T r → r ≠ ⊥ ∧
    (Ideal.absNorm r : ℝ) / Nat.card (𝓞 F ⧸ r)ˣ ≤ 2*X ∧
    ∀ [Fintype (𝓞 F ⧸ r)] (i : C) (j : Fin k → C), i ∉ T → (∀ a, j a ∉ T) →
      SimultaneousMix.Estimates S w H X (δ^2) W r i j

theorem image_control
    (hw : ∀ i, ∀ e ∈ S i, 0 ≤ w i e) (ht : ∀ i, ∑ e ∈ S i, w i e = 1)
    (hδ : δ^2 ≤ X) (hr : Ready S w k H X W δ)
    {A : Finset C} (hx : Admissible x H X A)
    (hq : q ≠ ⊥) (ha : q = (q ⊔ Ideal.span {a}) * r)
    (hA : FrozenLaws.Allowed F S X A r) [Fintype (𝓞 F ⧸ r)]
    (T : Finset (AddChar (𝓞 F ⧸ q) ℂ)) (hT : ∀ χ ∈ T, ExactLevel.Exact χ) :
    TriangleApprox.Control (T.image (descend a ha)) (reduced x w r) (model x w W r) (3*X) δ := by
  obtain ⟨_,hn,hs⟩ := hr A r hx.1 hA
  apply control x w hw ht hx (hs _ _ hx.2.1 hx.2.2.1) hn hδ
  intro ψ hψ
  obtain ⟨χ,hχ,rfl⟩ := mem_image.mp hψ
  exact exact_descend a ha hq χ (hT χ hχ)

variable {A B D : Finset C}
theorem packet [Fintype (𝓞 F ⧸ q)] (hw : ∀ i, ∀ e ∈ S i, 0 ≤ w i e)
    (ht : ∀ i, ∑ e ∈ S i, w i e = 1)
    (hd : 0 ≤ δ) (hδ : δ^2 ≤ X) (hx : Admissible x H X A)
    (hy : Admissible y H X B) (hz : Admissible z H X D)
    (h₁ : Ready S w k H X W δ) (h₂ : Ready S w l H X W δ) (h₃ : Ready S w m H X W δ)
    (f : FrozenFrame.Frame F S X q a b c A B D)
    (T : Finset (AddChar (𝓞 F ⧸ q) ℂ)) (hT : ∀ χ ∈ T, ExactLevel.Exact χ) :
    (∑ χ ∈ T, ‖value w x y z q a b c χ - prediction w x y z W q a b c χ‖) ≤ 9*X*δ := by
  obtain ⟨r,s,u,ha,hb,hc,hA,hB,hD⟩ := f.levels
  have fin (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) : Finite (𝓞 F ⧸ I) :=
    (Ideal.absNorm_ne_zero_iff I).mp (mt Ideal.absNorm_eq_zero_iff.mp hI)
  letI := fin r (h₁ _ _ hx.1 hA).1
  letI := fin s (h₂ _ _ hy.1 hB).1
  letI := fin u (h₃ _ _ hz.1 hD).1
  letI : Fintype (𝓞 F ⧸ r) := Fintype.ofFinite _
  letI : Fintype (𝓞 F ⧸ s) := Fintype.ofFinite _
  letI : Fintype (𝓞 F ⧸ u) := Fintype.ofFinite _
  have hX : 0 ≤ X := (sq_nonneg _).trans hδ
  have h := TriangleApprox.compare (TriangleApprox.arithmetic ha hb hc f.ab f.ac f.bc T)
    (show 0 ≤ 3*X by positivity) hd
    (image_control w x hw ht hδ h₁ hx f.hq ha hA T hT)
    (image_control w y hw ht hδ h₂ hy f.hq hb hB T hT)
    (image_control w z hw ht hδ h₃ hz f.hq hc hD T hT)
  refine le_trans (le_of_eq ?_) (h.trans_eq (by ring))
  refine sum_congr rfl fun χ _ => ?_
  rw [prediction_eq w x y z f.hq f.ab ha hb hc]
  rfl

theorem full (hw : ∀ i, ∀ e ∈ S i, 0 ≤ w i e)
    (ht : ∀ i, ∑ e ∈ S i, w i e = 1)
    (hd : 0 ≤ δ) (hδ : δ^2 ≤ X) (hx : Admissible x H X A)
    (hy : Admissible y H X B) (hz : Admissible z H X D)
    (h₁ : Ready S w k H X W δ) (h₂ : Ready S w l H X W δ) (h₃ : Ready S w m H X W δ)
    (f : FrozenFrame.Frame F S X q a b c A B D) :
    ‖block w x y z q a b c - (if Large W q then 0 else
      factor w x y z * LocalEuler.idealTerm F q a b c)‖ ≤ 9*X*δ := by
  letI : Finite (𝓞 F ⧸ q) := (Ideal.absNorm_ne_zero_iff q).mp (mt Ideal.absNorm_eq_zero_iff.mp f.hq)
  letI : Fintype (𝓞 F ⧸ q) := Fintype.ofFinite _
  have h := packet w x y z hw ht hd hδ hx hy hz h₁ h₂ h₃ f (exactSet q)
    (fun χ hχ => (mem f.hq χ).mp hχ)
  have hm : (∑ χ ∈ exactSet q, prediction w x y z W q a b c χ) =
      if Large W q then 0 else factor w x y z * LocalEuler.idealTerm F q a b c := by
    by_cases hh : Large W q
    · simp [prediction, hh]
    have hs : exactSet q = univ.filter ExactLevel.Exact := by ext χ; simp [mem f.hq]
    simp only [prediction, if_neg hh, hs, ← mul_sum, UnitDescent.block q f.hq]
  rw [← hm,block,← sum_sub_distrib]
  exact (norm_sum_le _ _).trans h

end ArcCompare
#print axioms ArcCompare.prediction_eq
#print axioms ArcCompare.image_control
#print axioms ArcCompare.packet
#print axioms ArcCompare.full
