import DirectProduct

/-!
# Exact projected masses on the single equation

A tuple may miss the equation even after its frozen coordinates are fixed.
The comparison below also covers this case. The error is proportional
to the mass of that cylinder before imposing the equation.
-/
noncomputable section
open Finset PairedOne NumberField WeightFive.FourierCount JointSamples
open GlobalSieve MainData CenterFamily TileScales Real PairTransfer
open scoped Classical
namespace DirectLabels.Groups
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 230000

variable {C : Type} [Fintype C] {r : ℕ} (G : Groups C r) (T : Finset C)
    (h : T.card < r)
    {F : Type} [Field F] [NumberField F] (P : Family (Axis F) C)
    (S : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ) (H : ℝ) (d : Coeff F)
    (f : (C → Axis F → ℝ) → ℝ)

def solves (u : Row S) : Prop :=
  d.a * (∏ i ∈ G.a, (u i).val) + d.b * (∏ i ∈ G.b, (u i).val) +
    d.c * (∏ i ∈ G.c, (u i).val) = 0

def signed (u : Row S) : ℝ :=
  if G.solves S d u then
    (H^r)^Fintype.card (Axis F) * prob S w u * f (scaled S H u)
  else 0

def main (v : Row S) :=
  JointContinuous.raw P H d (G.a ∩ T) (G.b ∩ T) (G.c ∩ T) (points S v)
    (G.x T h) (G.y T h) (G.z T h) (fun q => f (G.paste T h (scaled S H v) q))

def discrete (v : Row S) :=
  JointSamples.raw P S w H r d (G.a ∩ T) (G.b ∩ T) (G.c ∩ T) (points S v)
    (G.x T h) (G.y T h) (G.z T h) (fun q => f (G.paste T h (scaled S H v) q))

omit [Fintype C] [NumberField F] in
theorem product (s : Finset C) (hs : T.card < s.card) (a : 𝓞 F)
    (u v : Row S) (hu : ∀ i ∈ T, u i = v i) :
    a * (∏ i ∈ s, (u i).val) = freeze a (s ∩ T) (points S v) *
      value S (free s T hs) (extract S (free s T hs) u) := by
  rw [prod_split s T hs (fun i => (u i).val),← mul_assoc]
  have he : (∏ i ∈ s ∩ T, (u i).val) = ∏ i ∈ s ∩ T, (v i).val :=
    prod_congr rfl fun i hi => by rw [hu i (mem_inter.mp hi).2]
  rw [he]
  rfl

variable {A : Type*} [DecidableEq A] (p : Row S → A)

theorem disintegrate (hp : KernelAssembly.Freezes p T)
    (hw : ∀ i, ∑ a ∈ S i, w i a = 1) (v : Row S) :
    mass p (G.signed S w H d f) (p v) =
      G.discrete T h P S w H d f v * mass p (prob S w) (p v) := by
  have hnorm (i : C) : ∑ a : ↥(S i), w i a.val = 1 := by
    rw [sum_coe_sort, hw]
  have hm := KernelAssembly.raw_cylinder p T hp (fun i a => w i a.val) hnorm v
  change mass p (prob S w) (p v) = _ at hm
  rw [hm]
  unfold discrete JointSamples.raw
  simp only [mul_sum,sum_mul]
  let x := G.x T h
  let y := G.y T h
  let z := G.z T h
  let g (q : G.Free T h S) :=
    ((H^r)^Fintype.card (Axis F) *
     (if freeze d.a (G.a ∩ T) (points S v) * value S x q.1 +
       freeze d.b (G.b ∩ T) (points S v) * value S y q.2.1 +
       freeze d.c (G.c ∩ T) (points S v) * value S z q.2.2 = 0
      then weight S w x q.1 * weight S w y q.2.1 * weight S w z q.2.2 *
        f (G.paste T h (scaled S H v)
          (vector S H x q.1,vector S H y q.2.1,vector S H z q.2.2))
      else 0)) * (∏ i ∈ T, w i (v i).val)
  refine (G.sum_fiber T h S p hp v _ g ?_).trans ?_
  · intro u hu
    have he := (hp u v).mp hu
    have ha := product T S G.a (h.trans_eq G.ca.symm) d.a u v he
    have hb := product T S G.b (h.trans_eq G.cb.symm) d.b u v he
    have hc := product T S G.c (h.trans_eq G.cc.symm) d.c u v he
    unfold signed solves g
    rw [ha,hb,hc,G.factor T h S w u v he,← G.scaled_paste T h S H u v he]
    dsimp only [x,y,z,Groups.x,Groups.y,Groups.z,pick]
    split <;> ring
  · simp only [Free,Fintype.sum_prod_type]
    rfl

theorem paste_mem (hv : ∀ i, ∀ a ∈ S i, AmbientTile.scaled (RingOfIntegers.basis F) H a ∈ P.Z i)
    (v : Row S) (q : JointPullback.Space (Axis F) (len G.a T) (len G.b T) (len G.c T))
    (hq : q ∈ JointPullback.support P (G.x T h) (G.y T h) (G.z T h)) :
    ∀ i, G.paste T h (scaled S H v) q i ∈ P.Z i := by
  intro i
  obtain ⟨j,rfl⟩ := G.onto T h i
  rw [paste_at]
  rcases j with j|j|j|j
  · exact hv _ _ (v j.val).property
  · exact hq.1 j
  · exact hq.2.1 j
  · exact hq.2.2 j

def Test (L : ℝ) : Prop :=
  (∀ a, (∀ i, a i ∈ P.Z i) → |f a| ≤ L) ∧
    ∀ a, (∀ i, a i ∈ P.Z i) → ∀ b, (∀ i, b i ∈ P.Z i) →
      |f a - f b| ≤ L * dist a b

theorem estimate {t : ℕ} {b q : ℝ} (ht : JointRaw.Estimate F P S w d r t b q)
    (hb : 2*T.card + 2 ≤ r)
    (hv : ∀ i, ∀ a ∈ S i, AmbientTile.scaled (RingOfIntegers.basis F) (height t) a ∈ P.Z i)
    (hf : Test P f (exp (q*t))) (v : Row S) :
    |G.discrete T h P S w (height t) d f v - G.main T h P S (height t) d f v| ≤ exp (-b*t) := by
  unfold discrete main
  refine ht _ _ _ _ _ _ _ (G.ab' T) (G.ac' T) (G.bc' T) (fun i _ => (v i).property)
    ((leftOver G.a T (h.trans_eq G.ca.symm)).2.trans G.ca)
    ((leftOver G.b T (h.trans_eq G.cb.symm)).2.trans G.cb)
    ((leftOver G.c T (h.trans_eq G.cc.symm)).2.trans G.cc)
    (by rw [G.sum_card]; omega) (avoids _ _ _ _ _) (avoids _ _ _ _ _) (avoids _ _ _ _ _)
    _ (fun u hu => hf.1 _ (G.paste_mem T h P S _ hv v u hu)) ?_
  intro u hu u' hu'
  exact (hf.2 _ (G.paste_mem T h P S _ hv v u hu) _ (G.paste_mem T h P S _ hv v u' hu')).trans
    (mul_le_mul_of_nonneg_left (G.paste_dist T h _ _ _) (exp_pos _).le)

end DirectLabels.Groups
#print axioms DirectLabels.Groups.disintegrate
#print axioms DirectLabels.Groups.estimate
