import GoncharovTriLine
import GoncharovTriQuadCut
import GoncharovTriQuadBasic
import GoncharovTriAffine

/-! # Transporting a differential through the quadrilateral identity

An endpoint difference is certified by a continuous curve with the
specified derivative away from finitely many real points. A zero
cobracket then forces the endpoint difference to vanish. The proof
needs only the symbol rule and the compatibility of the four-point
formula with specialization.
-/
noncomputable section
open scoped Classical
open Filter GoncharovCut.Presentation GoncharovCut.Presentation.Spec
namespace GoncharovBW
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 410000
set_option synthInstance.maxSize 860
set_option maxRecDepth 4000

variable {V : Type} [AddCommGroup V] [Module ℚ V]
    {B : ℝ → V →ₗ[ℚ] ℝ} {u v : V} {r s : ℝ}

def Trace (B : ℝ → V →ₗ[ℚ] ℝ) (u : V) (r : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, Continuous f ∧ (∀ᶠ t in cofinite, HasDerivAt f (B t u) t) ∧ f 0 - f 1 = r

theorem Trace.zero : Trace B 0 0 :=
  ⟨fun _ => 0,continuous_const,Eventually.of_forall fun t => by
    rw [map_zero]; exact hasDerivAt_const _ _,sub_self _⟩

theorem Trace.vanish (h : Trace B u r) (hz : u = 0) : r = 0 := by
  obtain ⟨f,hf,hd,he⟩ := h
  subst u
  simp only [map_zero] at hd
  rw [← he,line_const hf hd 0 1,sub_self]

theorem Trace.add (h : Trace B u r) (k : Trace B v s) : Trace B (u+v) (r+s) := by
  obtain ⟨f,hf,hd,he⟩ := h
  obtain ⟨g,hg,gd,ge⟩ := k
  refine ⟨f+g,hf.add hg,?_,?_⟩
  · filter_upwards [hd,gd] with t ht gt
    rw [map_add]
    exact ht.add gt
  simp only [Pi.add_apply,← he,← ge]
  ring

theorem Trace.sub (h : Trace B u r) (k : Trace B v s) : Trace B (u-v) (r-s) := by
  obtain ⟨f,hf,hd,he⟩ := h
  obtain ⟨g,hg,gd,ge⟩ := k
  refine ⟨f-g,hf.sub hg,?_,?_⟩
  · filter_upwards [hd,gd] with t ht gt
    rw [map_sub]
    exact ht.sub gt
  simp only [Pi.sub_apply,← he,← ge]
  ring

theorem Trace.scale (h : Trace B u r) (c : ℚ) : Trace B (c • u) (c • r) := by
  obtain ⟨f,hf,hd,he⟩ := h
  refine ⟨c • f,hf.const_smul c,?_,?_⟩
  · filter_upwards [hd] with t ht
    rw [map_smul]
    exact ht.const_smul c
  simp only [Pi.smul_apply,← he,smul_sub]

theorem Trace.sum {I : Type} (S : Finset I) (U : I → V) (R' : I → ℝ)
    (h : ∀ i, Trace B (U i) (R' i)) :
    Trace B (∑ i ∈ S, U i) (∑ i ∈ S, R' i) := by
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Trace.zero (B := B))
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi]; exact (h i).add ih

variable {K : Type} [Field K] [Infinite K]
    (B : ℝ → Full.Square (W K) →ₗ[ℚ] ℝ) (p q : K → ℝ)
    (h1 : p 1 = q 1)
    (hs : ∀ x, Trace B (Full.descend (W K) (fullCompatible K) ((formal K).poly 3 x)) (p x-q x))

include h1 hs in
theorem quad_trace (a b c d : K) :
    Trace B (Full.descend (W K) (fullCompatible K) (cor (W K) [a,b,c,d]))
      (quad p a b c d - quad q a b c d) := by
  have e := flatten_cut_all K a b c d
  simp only [flatten3,correction3,map_add,map_sub,bar_cor,bar_poly_three] at e
  rw [quad,quad]
  split
  · obtain ⟨rfl,rfl,rfl⟩ := ‹a=b ∧ b=c ∧ c=d›
    simp only [sub_self,div_zero,mul_zero,formal_three_zero,map_zero,zero_add] at e
    simp only [add_zero] at e
    rw [e,sub_zero]
    exact Trace.zero
  · rw [eq_neg_of_add_eq_zero_left e,neg_sub]
    have ht := ((((hs ((c-b)/(a-b))).add (hs ((d-c)/(b-c)))).add
      (hs ((a-d)/(c-d)))).add (hs ((b-a)/(d-a)))).sub
      (hs (((d-a)*(c-b))/((b-a)*(c-d))))
    convert ht using 1
    rw [quadValue,quadValue,h1]
    ring

include h1 hs in
theorem weight_trace (U : A K →ₗ[ℚ] ℝ) (hU : ∀ a b c d : K,
    U (cor (Arel K) [a,b,c,d]) = quad p a b c d - quad q a b c d)
    (y : A K) (hy : y ∈ (affine K).weights 3) :
    Trace B (Full.descend (W K) (fullCompatible K) (bar K y)) (U y) := by
  obtain ⟨c,rfl⟩ := weight_three_sum K y hy
  simp only [map_sum,map_smul,bar_cor,hU]
  apply Trace.sum
  intro i
  exact (quad_trace B p q h1 hs _ _ _ _).scale _

end GoncharovBW
#print axioms GoncharovBW.Trace.vanish
#print axioms GoncharovBW.quad_trace
#print axioms GoncharovBW.weight_trace
