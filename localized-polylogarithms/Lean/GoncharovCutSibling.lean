import GoncharovCutGrading

/-!
# Detecting primitive components by inserting one bracket

On a weight-m correlator the two projected covectors need only see
weights from 2 to m. Their homogeneous components of total weight
different from m vanish. The proof uses the single cut on generators.
-/
noncomputable section
open Finset
open scoped TensorProduct
namespace GoncharovCut.Coalgebra
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 250000

variable {F V I : Type*} [Field F] [AddCommGroup V] [Module ℚ V]
  (B : Coalgebra F V) (hi : iSupIndep B.weights)

theorem test_support (r s : ℕ) (a b : Module.Dual ℚ V) (m : ℕ) (h : m ≠ r+s)
    {x : V} (hx : x ∈ B.weights m) :
    dualBracket B.d (a.comp (B.pi hi r)) (b.comp (B.pi hi s)) x = 0 := by
  let t : Tree ℕ (Module.Dual ℚ V) := .node (.leaf r a) (.leaf s b)
  have he : B.weights m ≤ LinearMap.ker (B.bracket (B.tests hi id) t) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,L,hL,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [B.bracket_cor id _ (B.tests_graded hi id)]
    by_contra hn
    have hz := (homogeneous id (B.eval (B.tests hi id) e) t L hn).1
    change L.length = r+s+1 at hz
    omega
  exact he hx

theorem project_test (r s : ℕ) (a b : Module.Dual ℚ V)
    {z : V} (hz : z ∈ ⨆ m, B.weights m) :
    dualBracket B.d (a.comp (B.pi hi r)) (b.comp (B.pi hi s)) (B.pi hi (r+s) z) =
      dualBracket B.d (a.comp (B.pi hi r)) (b.comp (B.pi hi s)) z := by
  let β := dualBracket B.d (a.comp (B.pi hi r)) (b.comp (B.pi hi s))
  have h : (⨆ m, B.weights m) ≤ LinearMap.ker (β.comp (B.pi hi (r+s)) - β) := by
    apply iSup_le
    intro m x hx
    rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.comp_apply,sub_eq_zero]
    by_cases he : m = r+s
    · subst m
      rw [B.pi_eq_self hi hx]
    · rw [B.pi_eq_zero hi he hx,map_zero]
      exact (B.test_support hi r s a b m he hx).symm
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (h hz))

def limited (m : ℕ) (a : Module.Dual ℚ V) :=
  ∑ r ∈ Icc 2 m, a.comp (B.pi hi r)

theorem limited_eq (m : ℕ) (a : Module.Dual ℚ V) {r : ℕ}
    (hr : r ∈ Icc 2 m) {x : V} (hx : x ∈ B.weights r) :
    B.limited hi m a x = a x := by
  rw [limited,LinearMap.sum_apply,sum_eq_single_of_mem r hr]
  · rw [LinearMap.comp_apply,B.pi_eq_self hi hx]
  · intro i _ h
    rw [LinearMap.comp_apply,B.pi_eq_zero hi (Ne.symm h) hx,map_zero]

theorem limited_pair (m : ℕ) (a b : Module.Dual ℚ V) {x : V} (hx : x ∈ B.weights m) :
    dualBracket B.d (B.limited hi m a) (B.limited hi m b) x = dualBracket B.d a b x := by
  have h : B.weights m ≤ LinearMap.ker
      (dualBracket B.d (B.limited hi m a) (B.limited hi m b) - dualBracket B.d a b) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,L,hL,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.sub_apply,sub_eq_zero,dualBracket,
      dualBracket,LinearMap.comp_apply,LinearMap.comp_apply,B.split,map_sum,map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_sum,map_sum]
    refine sum_congr rfl fun r hr => ?_
    have hi' := mem_Icc.mp hr
    have hlen : r+1 ≤ L.length := by omega
    have hl : B.cor (readList e (left L j r)) ∈ B.weights r :=
      B.cor_mem_weights (by rw [readList,List.length_map,left_length L j r hlen])
    have hu : B.cor (readList e (right L j r)) ∈ B.weights (m-r) :=
      B.cor_mem_weights (by rw [readList,List.length_map,right_length L j r hlen]; omega)
    have hp : r ∈ Icc 2 m := mem_Icc.mpr (by omega)
    have hq : m-r ∈ Icc 2 m := mem_Icc.mpr (by omega)
    simp only [map_sub,TensorProduct.dualDistrib_apply,B.limited_eq hi m a hp hl,
      B.limited_eq hi m b hp hl,B.limited_eq hi m a hq hu,B.limited_eq hi m b hq hu]
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (h hx))

theorem sibling (wt : I → ℕ) (cover : ∀ i r, 2 ≤ r → r ≤ wt i → ∃ p, wt p = r)
    (i : I) (z : V) (hz : z ∈ ⨆ m, B.weights m)
    (hh : ∀ p q, wt p + wt q = wt i → ∀ a b,
      dualBracket B.d (B.tests hi wt p a) (B.tests hi wt q b) z = 0) :
    B.d (B.pi hi (wt i) z) = 0 := by
  have hx : B.pi hi (wt i) z ∈ B.weights (wt i) := by
    rw [← B.pi_range hi]
    exact ⟨z,rfl⟩
  apply (primitive_iff B.d _).mpr
  intro a b
  rw [← B.limited_pair hi (wt i) a b hx]
  simp only [limited,dualBracket,LinearMap.comp_apply,TensorProduct.sum_tmul,
    TensorProduct.tmul_sum,map_sum,LinearMap.sum_apply]
  apply sum_eq_zero
  intro s hs
  apply sum_eq_zero
  intro r hr
  change dualBracket B.d (a.comp (B.pi hi r)) (b.comp (B.pi hi s)) (B.pi hi (wt i) z) = 0
  by_cases he : wt i = r+s
  · rw [he,B.project_test hi r s a b hz]
    obtain ⟨p,hp⟩ := cover i r (mem_Icc.mp hr).1 (mem_Icc.mp hr).2
    obtain ⟨q,hq⟩ := cover i s (mem_Icc.mp hs).1 (mem_Icc.mp hs).2
    subst r
    subst s
    exact hh p q he.symm a b
  · exact B.test_support hi r s a b (wt i) he hx

end GoncharovCut.Coalgebra
#print axioms GoncharovCut.Coalgebra.project_test
#print axioms GoncharovCut.Coalgebra.limited_pair
#print axioms GoncharovCut.Coalgebra.sibling
