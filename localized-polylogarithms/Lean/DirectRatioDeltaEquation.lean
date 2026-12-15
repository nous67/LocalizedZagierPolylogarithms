import DirectRatioDelta

/-!
# The unpaired equation in the ambient coordinates

Writing each product as its frozen factors, its tails and its head
identifies the affine output with the same equation for all subsets.
-/
noncomputable section
open Finset Filter NumberField WeightFive.FourierCount GlobalSieve MeasureTheory Metric
open MainData HeadGeometry JointPhysical
open scoped Classical Topology
namespace DirectLabels.Groups
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000

variable {C : Type} [Fintype C] {r : ℕ} (G : Groups C r) (T : Finset C) (h : T.card < r)
    {F : Type} [Field F] [NumberField F] (d : Coeff F)

def fullEquation (z : C → Vec F) : E F :=
  (coordinates F).symm
    (RealShift.embed d.a * (∏ i ∈ G.a, TileApprox.chart F (z i)) +
     RealShift.embed d.b * (∏ i ∈ G.b, TileApprox.chart F (z i)) +
     RealShift.embed d.c * (∏ i ∈ G.c, TileApprox.chart F (z i)))

theorem fullEquation_continuous : Continuous (G.fullEquation d) := by
  unfold fullEquation
  fun_prop

theorem fullEquation_paste (x : C → Vec F) (p : G.Params T F) (t : Vec F) :
    G.fullEquation d (G.paste T h x (JointDelta.tuple p t)) =
      G.firstTwo T d (x,p) + action (G.third T d x p) (WithLp.toLp 2 t) := by
  let w := G.paste T h x (JointDelta.tuple p t)
  have hf (j : C) (hj : j ∈ T) : w j = x j := G.paste_at T h x _ (.inl ⟨j,hj⟩)
  have aux (A : Finset C) (hA : T.card < A.card) (a : 𝓞 F)
      (y : Tail F (len A T)) (z : Vec F)
      (he : ∀ i, w (lab (free A T hA) i) = i.elim z y) :
      RealShift.embed a * (∏ i ∈ A, TileApprox.chart F (w i)) =
      (fixed (A ∩ T) a x * ∏ j, TileApprox.chart F (y j)) * TileApprox.chart F z := by
    have hprod : (∏ i ∈ A ∩ T, TileApprox.chart F (w i)) =
        ∏ i ∈ A ∩ T, TileApprox.chart F (x i) :=
      prod_congr rfl fun i hi => congrArg _ (hf i (mem_inter.mp hi).2)
    rw [prod_split A T hA (fun i => TileApprox.chart F (w i)),hprod,Fintype.prod_option]
    simp only [he,Option.elim_none,Option.elim_some,fixed]
    ac_rfl
  have ha := aux G.a (h.trans_eq G.ca.symm) d.a p.1 p.2.2.2.1
    (fun i => G.paste_at T h x (JointDelta.tuple p t) (.inr (.inl i)))
  have hb := aux G.b (h.trans_eq G.cb.symm) d.b p.2.1 p.2.2.2.2
    (fun i => G.paste_at T h x (JointDelta.tuple p t) (.inr (.inr (.inl i))))
  have hc := aux G.c (h.trans_eq G.cc.symm) d.c p.2.2.1 t
    (fun i => G.paste_at T h x (JointDelta.tuple p t) (.inr (.inr (.inr i))))
  change G.fullEquation d w = _
  rw [fullEquation,ha,hb,hc,map_add,map_add]
  simp only [firstTwo,third,action_apply]
  rfl

end DirectLabels.Groups
#print axioms DirectLabels.Groups.fullEquation_continuous
#print axioms DirectLabels.Groups.fullEquation_paste
