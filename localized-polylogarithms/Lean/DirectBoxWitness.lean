import DirectRatioDeltaEquation

/-!
# The solved-head chart contains every interior solution
-/
noncomputable section
open NumberField Finset MeasureTheory Filter WeightFive.FourierCount
open NumberField.mixedEmbedding (mixedSpace normAtPlace)
open GlobalSieve MainData JointPhysical HeadGeometry
open scoped Classical
namespace DirectLabels.Groups
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000

variable {C : Type} [Fintype C] {r : ℕ} (G : Groups C r) (T : Finset C)
  (h : T.card < r)
  {F : Type} [Field F] [NumberField F] (P : Family (Axis F) C) (d : Coeff F)
  (hP : ∀ i : C, ∀ y ∈ P.Z i, ∀ ν, normAtPlace ν (TileApprox.chart F y) ≠ 0)

def recover (y : C → Vec F) : G.Params T F :=
  (fun i => y ((G.x T h).tail i),fun i => y ((G.y T h).tail i),
    fun i => y ((G.z T h).tail i),y (G.x T h).head,y (G.y T h).head)

theorem recover_eq {x y : C → Vec F} (he : ∀ i ∈ T, y i = x i) :
    G.paste T h x (JointDelta.tuple (G.recover T h y) (y (G.z T h).head)) = y := by
  funext i
  obtain ⟨j,rfl⟩ := G.onto T h i
  rw [paste_at]
  rcases j with j|j|j|j
  · exact (he j.val j.property).symm
  all_goals cases j <;> rfl

theorem recover_interior (y : C → Vec F) (hy : ∀ i ∉ T, y i ∈ interior (P.Z i)) :
    G.recover T h y ∈ interior (domain P (G.x T h) (G.y T h) (G.z T h)) ∧
    y (G.z T h).head ∈ interior (P.Z (G.z T h).head) := by
  have aux (A : Finset C) (ha : T.card < A.card) (i : Slot A T) :
      y (lab (free A T ha) i) ∈ interior (P.Z (lab (free A T ha) i)) := by
    rw [entry]
    exact hy _ (mem_sdiff.mp (enum A T ha i).property).2
  have hx := aux G.a (h.trans_eq G.ca.symm)
  have hb := aux G.b (h.trans_eq G.cb.symm)
  have hc := aux G.c (h.trans_eq G.cc.symm)
  simp only [domain,interior_prod_eq,Set.mem_prod,support,interior_pi_set Set.finite_univ,
    Set.mem_univ_pi]
  exact ⟨⟨fun i => hx (some i),fun i => hb (some i),fun i => hc (some i),
    hx none,hb none⟩,hc none⟩

include hP in
theorem recover_solved {x y : C → Vec F} (hx : x ∈ Set.univ.pi P.Z)
    (he : ∀ i ∈ T, y i = x i) (hy : ∀ i ∉ T, y i ∈ interior (P.Z i))
    (heq : G.fullEquation d y = 0) :
    G.solved T d x (G.recover T h y) = y (G.z T h).head := by
  let p := G.recover T h y
  let u := y (G.z T h).head
  have eq := G.fullEquation_paste T h d x p u
  rw [G.recover_eq T h he,heq] at eq
  have he' := eq_neg_of_add_eq_zero_left eq.symm
  have hu : -(G.firstTwo T d (x,p)) = action (G.third T d x p) (WithLp.toLp 2 u) :=
    by rw [he',neg_neg]
  have hn := G.third_valid T h P d hP (x,p)
    ⟨hx,interior_subset (G.recover_interior T h P y hy).1⟩
  change WithLp.ofLp (action (reciprocal (G.third T d x p)) (-(G.firstTwo T d (x,p)))) = u
  rw [hu]
  exact congrArg WithLp.ofLp ((JointDelta.change _ hn).symm_apply_apply (WithLp.toLp 2 u))

end DirectLabels.Groups
#print axioms DirectLabels.Groups.recover_interior
#print axioms DirectLabels.Groups.recover_solved
