import GoncharovSpecQuotient
import GoncharovFullAct

/-!
# Induction on specialization relations

Three elementary changes of parameter suffice for Lemma 7 of §2.3.
Coefficient automorphisms lift while fixing the two marked sections.
Reparametrization moves those sections to any distinct finite points.
Finally a generic specialization commutes with both sections when one
exchanges the two variables. With these inputs the proof is by induction
on weight over all infinite fields at once.
-/
noncomputable section
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 3500

def AutomorphismLift (F : Type*) [Field F] : Prop :=
  ∀ e : F ≃+* F, ∃ E : RatFunc F ≃+* RatFunc F,
    ∀ x : A (RatFunc F), atPoint (0:F) (act E x) = act e (atPoint (0:F) x) ∧
      atPoint (1:F) (act E x) = act e (atPoint (1:F) x)

def Reparameterize (F : Type*) [Field F] : Prop :=
  ∀ a b : F, a ≠ b → ∃ E : RatFunc F ≃+* RatFunc F,
    ∀ x : A (RatFunc F), atPoint (0:F) (act E x) = atPoint a x ∧
      atPoint (1:F) (act E x) = atPoint b x

def RegularSwap (F : Type*) [Field F] : Prop :=
  ∃ e : RatFunc (RatFunc F) ≃+* RatFunc (RatFunc F),
    ∀ x : A (RatFunc (RatFunc F)), ∃ a : F, ∀ b ∈ ({0,1} : Set F),
      atPoint a (atPoint (RatFunc.C b) x) = atPoint b (atPoint (RatFunc.C a) (act e x))

universe u
variable (hl : ∀ (F : Type u) [Field F], AutomorphismLift F)
  (hr : ∀ (F : Type u) [Field F], Reparameterize F)
  (hs : ∀ (F : Type u) [Field F] [Infinite F], RegularSwap F)
  {F : Type u} [Field F]

include hl in
theorem R_act (n : ℕ) (e : F ≃+* F) : R n F ≤ (R n F).comap (act e) := by
  induction n generalizing F with
  | zero => rw [R]; exact bot_le
  | succ n ih =>
    rw [R]
    refine sup_le ((ih e).trans (Submodule.comap_mono le_sup_left)) ?_
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨E,hE⟩ := hl F e
    have hp := prim_map _ _ (Full.d_act E) _ (act_weights E _) (ih E) hx
    have hh := diff_mem hp
    rw [(hE x).1,(hE x).2,← map_sub] at hh
    exact hh

include hl in
theorem prim_act (n : ℕ) (e : F ≃+* F) {x : A F} (hx : x ∈ prim (n+1) (R n F)) :
    act e x ∈ prim (n+1) (R n F) :=
  prim_map _ _ (Full.d_act e) _ (act_weights e _) (R_act hl n e) hx

include hl hr in
theorem difference_mem (a b : F) {n : ℕ} {x : A (RatFunc F)}
    (hx : x ∈ prim (n+1) (R n (RatFunc F))) :
    atPoint a x - atPoint b x ∈ R (n+1) F := by
  by_cases h : a = b
  · rw [h,sub_self]
    exact Submodule.zero_mem _
  obtain ⟨E,hE⟩ := hr F a b h
  have hh := diff_mem (prim_act hl n E hx)
  rw [(hE x).1,(hE x).2] at hh
  exact hh

variable [Infinite F]
include hl hr hs

/-- The generic point handles one specialization. Differences of any
two specializations of the intermediate primitive already lie in R. -/
theorem specializes_generator (n : ℕ)
    (ih : ∀ a : RatFunc F, R n (RatFunc (RatFunc F)) ≤ (R n (RatFunc F)).comap (atPoint a))
    (s : F) {x : A (RatFunc (RatFunc F))} (hx : x ∈ prim (n+1) (R n (RatFunc (RatFunc F)))) :
    atPoint s (difference (RatFunc F) x) ∈ R (n+1) F := by
  obtain ⟨e,he⟩ := hs F
  obtain ⟨a,ha⟩ := he x
  have hpa := prim_atPoint (RatFunc.C a) _ (ih _) (prim_act hl n e hx)
  have hgood := diff_mem hpa
  rw [← ha 0 (by simp),← ha 1 (by simp),map_zero,map_one] at hgood
  have h0 := difference_mem hl hr s a (prim_atPoint (0:RatFunc F) _ (ih _) hx)
  have h1 := difference_mem hl hr s a (prim_atPoint (1:RatFunc F) _ (ih _) hx)
  have hsum := (R (n+1) F).add_mem ((R (n+1) F).sub_mem h0 h1) hgood
  rw [difference,LinearMap.sub_apply,map_sub]
  convert hsum using 1
  abel

theorem specializes_of (F : Type u) [Field F] [Infinite F] : Specializes F := by
  intro n
  induction n generalizing F with
  | zero =>
    intro a
    rw [R]
    exact bot_le
  | succ n ih =>
    intro s
    rw [R]
    refine sup_le ((ih F s).trans (Submodule.comap_mono (R_mono F (Nat.le_succ n)))) ?_
    rintro _ ⟨x,hx,rfl⟩
    letI : Infinite (RatFunc F) := Infinite.of_injective (RatFunc.C : F →+* RatFunc F) (RatFunc.C : F →+* RatFunc F).injective
    exact specializes_generator hl hr hs n (ih (RatFunc F)) s hx

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms R_act
#print axioms prim_act
#print axioms difference_mem
#print axioms specializes_generator
#print axioms specializes_of


/-!
# The induced specialization on formal correlator quotients

The map on the higher weights is induced from the affine quotient. The
full map acts separately on logarithms. Its compatibility with the full
cut uses only stability of the source and target defining relations.
-/
open scoped TensorProduct
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 3000

variable {F : Type*} [Field F] (hs : Specializes F) (a : F)

include hs in
theorem allRel_specializes : allRel (RatFunc F) ≤ (allRel F).comap (atPoint a) := by
  apply iSup_le
  intro n
  exact (hs n a).trans (Submodule.comap_mono (R_le_all F n))

include hs in
theorem point_ker : W (RatFunc F) ≤ LinearMap.ker
    ((bar F).comp ((atPoint a).comp (Arel (RatFunc F)).mkQ)) := by
  intro x hx
  rw [LinearMap.mem_ker,LinearMap.comp_apply,LinearMap.comp_apply]
  apply LinearMap.mem_ker.mp
  rw [bar_ker]
  exact allRel_specializes hs a (show (Arel (RatFunc F)).mkQ x ∈ allRel (RatFunc F) from hx)

def point : Space (W (RatFunc F)) →ₗ[ℚ] Space (W F) :=
  (W (RatFunc F)).liftQ _ (point_ker hs a)

theorem point_bar (x : A (RatFunc F)) : point hs a (bar _ x) = bar _ (atPoint a x) := by
  obtain ⟨u,rfl⟩ := (Arel (RatFunc F)).mkQ_surjective x
  rfl

theorem point_cor (L : List (RatFunc F)) :
    point hs a (cor (W (RatFunc F)) L) = bar F (word (finiteResidue a) L) := by
  rw [← bar_cor,point_bar]
  exact congrArg (bar F) (sp_cor (finiteResidue a) L)

def fullPoint := (point hs a).prodMap (Full.logSpec a)

theorem fullPoint_bar :
    (fullPoint hs a).comp (barFull (RatFunc F)) =
      (barFull F).comp ((atPoint a).prodMap (Full.logSpec a)) := by
  apply LinearMap.ext
  rintro ⟨x,y⟩
  exact Prod.ext (point_bar hs a x) rfl

theorem full_descend_bar (x : A F) :
    Full.descend _ (full_compatible_W F hs) (bar F x) =
      TensorProduct.map (barFull F) (barFull F) (Full.d F x) := by
  obtain ⟨u,rfl⟩ := (Arel F).mkQ_surjective x
  rw [bar_mkQ,Full.descend,Submodule.mkQ_apply,Submodule.liftQ_apply]
  exact (LinearMap.congr_fun (bar_cut F) u).symm

theorem point_cut (hs' : Specializes (RatFunc F)) (x : Space (W (RatFunc F))) :
    Full.descend _ (full_compatible_W F hs) (point hs a x) =
    TensorProduct.map (fullPoint hs a) (fullPoint hs a)
      (Full.descend _ (full_compatible_W (RatFunc F) hs') x) := by
  obtain ⟨u,rfl⟩ := (W (RatFunc F)).mkQ_surjective x
  rw [← bar_mkQ,point_bar,full_descend_bar hs,full_descend_bar hs',atPoint_cut,
    TensorProduct.map_map,TensorProduct.map_map,fullPoint_bar]

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms allRel_specializes
#print axioms point_cor
#print axioms full_descend_bar
#print axioms point_cut
