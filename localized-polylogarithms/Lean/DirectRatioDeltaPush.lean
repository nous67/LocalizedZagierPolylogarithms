import DirectRatioDelta
import FiniteANOVAMap

/-!
# The conditional law of the free coordinates

The input consists of three tails and three single heads. Reordering
these coordinates and filling the prescribed slots gives exactly the
product law with point masses on the fixed coordinates.
-/
noncomputable section
open Finset Filter NumberField WeightFive.FourierCount GlobalSieve MeasureTheory Metric
open MainData HeadGeometry JointPhysical
open scoped Classical Topology
namespace DirectLabels.Groups
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000

variable {C : Type} [Fintype C] {r : ℕ} (G : Groups C r) (T : Finset C) (h : T.card < r)
    {F : Type} [Field F] [NumberField F] (P : Family (Axis F) C)

abbrev FI := Slot G.a T ⊕ Slot G.b T ⊕ Slot G.c T
abbrev Inputs (F : Type) [Field F] [NumberField F] :=
  JointDelta.Six F (len G.a T) (len G.b T) (len G.c T)

def remaining : G.FI T ↪ C where
  toFun j := G.order T h (.inr j)
  inj' := fun _ _ he => Sum.inr.inj ((G.order T h).injective he)

theorem omitted : univ \ univ.map (G.remaining T h) = T := by
  ext i
  simp only [mem_sdiff,mem_univ,true_and]
  constructor
  · intro hi
    obtain ⟨j,rfl⟩ := G.onto T h i
    rcases j with j | j
    · exact j.property
    · exact (hi (mem_map.mpr ⟨j,mem_univ _,rfl⟩)).elim
  · intro hi hin
    obtain ⟨j,_,hj⟩ := mem_map.mp hin
    have he : G.order T h (.inr j) = G.order T h (.inl ⟨i,hi⟩) := hj
    cases (G.order T h).injective he

def put (x : C → Vec F) (z : G.FI T → Vec F) : C → Vec F :=
  G.paste T h x (fun i => z (.inl i),fun i => z (.inr (.inl i)),fun i => z (.inr (.inr i)))

theorem put_at (x : C → Vec F) (z : G.FI T → Vec F) (j : G.FI T) :
    G.put T h x z (G.remaining T h j) = z j := by
  unfold put
  change G.paste T h x _ (G.index T h (.inr j)) = _
  rw [paste_at]
  rcases j with j | j | j <;> rfl

theorem put_fixed (x : C → Vec F) (z : G.FI T → Vec F) (i : C) (hi : i ∈ T) :
    G.put T h x z i = x i := G.paste_at T h x _ (.inl ⟨i,hi⟩)

def frozenLaw (x : C → Vec F) :=
  Measure.pi (fun i => if i ∈ T then Measure.dirac (x i) else P.μ i)

theorem put_preserving (x : C → Vec F) :
    MeasurePreserving (G.put T h x) (Measure.pi (fun i => P.μ (G.remaining T h i)))
      (frozenLaw T P x) := by
  letI hμ (i : C) : IsProbabilityMeasure (P.μ i) := P.prob _
  have hf : ∀ j ∈ (univ \ univ.map (G.remaining T h)), ∀ z y, G.put T h x z j = G.put T h x y j := by
    rw [G.omitted T h]
    intro j hj z y
    rw [put_fixed _ _ _ _ _ _ hj,put_fixed _ _ _ _ _ _ hj]
  refine ⟨FiniteANOVA.slice_measurable (X:=fun _ => Vec F) _ _ (G.put_at T h x) hf 0,?_⟩
  rw [FiniteANOVA.slice_map (X:=fun _ => Vec F) _ _ (G.put_at T h x) hf P.μ 0,
    G.omitted T h,frozenLaw]
  congr 1
  funext i
  split_ifs with hi
  · rw [G.put_fixed T h x _ i hi]
  · rfl

def recombine (q : G.Inputs T F) : G.FI T → Vec F :=
  Sum.elim (JointDelta.assemble q).1
    (Sum.elim (JointDelta.assemble q).2.1 (JointDelta.assemble q).2.2)

theorem recombine_preserving :
    MeasurePreserving (G.recombine T)
      (JointDelta.sixLaw P (G.x T h) (G.y T h) (G.z T h))
      (Measure.pi fun i => P.μ (G.remaining T h i)) := by
  letI hμ (i : C) : IsProbabilityMeasure (P.μ i) := P.prob _
  let a := G.x T h
  let b := G.y T h
  let c := G.z T h
  let β := fun j => P.μ (G.remaining T h j)
  have hr := JointDelta.regroup (Measure.pi fun j => P.μ (a.tail j))
    (Measure.pi fun j => P.μ (b.tail j)) (Measure.pi fun j => P.μ (c.tail j))
    (P.μ a.head) (P.μ b.head) (P.μ c.head)
  have hb := measurePreserving_sumPiEquivProdPi_symm
    (X := fun _ : Slot G.b T ⊕ Slot G.c T => Vec F) (fun i => β (.inr i))
  have ha := measurePreserving_sumPiEquivProdPi_symm (X := fun _ : G.FI T => Vec F) β
  have hbc := hb.comp ((JointDelta.pack_preserving P b).prod (JointDelta.pack_preserving P c))
  have hh := (ha.comp ((JointDelta.pack_preserving P a).prod hbc)).comp hr
  convert hh using 1

theorem conditional_preserving (x : C → Vec F) :
    MeasurePreserving (fun q : G.Inputs T F => G.paste T h x (JointDelta.assemble q))
      (JointDelta.sixLaw P (G.x T h) (G.y T h) (G.z T h)) (frozenLaw T P x) :=
  (G.put_preserving T h P x).comp (G.recombine_preserving T h P)

end DirectLabels.Groups
#print axioms DirectLabels.Groups.put_preserving
#print axioms DirectLabels.Groups.recombine_preserving
#print axioms DirectLabels.Groups.conditional_preserving
