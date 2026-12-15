import Mathlib

/-! # The first Koszul boundary at exterior degree two

The boundary sends (u ∧ v) ⊗ w to w ∧ u ∧ v. Alternation of a map
with two alternating arguments constructs the reverse transfer. -/

noncomputable section
open scoped TensorProduct
open TensorProduct
namespace GoncharovKoszul
attribute [local instance 1100] AddCommGroup.toAddCommMonoid
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 240000

variable {V Z : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup Z] [Module ℝ Z]

abbrev pair (u v : V) : ⋀[ℝ]^2 V := exteriorPower.ιMulti ℝ 2 ![u,v]
abbrev triple (u v w : V) : ⋀[ℝ]^3 V := exteriorPower.ιMulti ℝ 3 ![u,v,w]

def wedge (V : Type*) [AddCommGroup V] [Module ℝ V] :
    (⋀[ℝ]^2 V) ⊗[ℝ] V →ₗ[ℝ] ⋀[ℝ]^3 V :=
  TensorProduct.lift (LinearMap.flip
    (exteriorPower.alternatingMapLinearEquiv.toLinearMap.comp
      (exteriorPower.ιMulti ℝ 3 (M := V)).curryLeft))

theorem wedge_apply (u v w : V) :
    wedge V (pair u v ⊗ₜ[ℝ] w) = triple w u v := by
  simp [wedge, pair, triple]

/-- A transfer with a linear choice of the new slot. -/
def term (L : V →ₗ[ℝ] Z) :
    V →ₗ[ℝ] V [⋀^Fin 2]→ₗ[ℝ] ((⋀[ℝ]^2 V) ⊗[ℝ] Z) :=
  (exteriorPower.alternatingMapLinearEquiv (R := ℝ) (n := 2) (M := V)
    (N := ((⋀[ℝ]^2 V) ⊗[ℝ] Z))).symm.toLinearMap.comp
    ((TensorProduct.mk ℝ (⋀[ℝ]^2 V) Z).flip.comp L)

theorem term_apply (L : V →ₗ[ℝ] Z) (w : V) (v : Fin 2 → V) :
    term L w v = exteriorPower.ιMulti ℝ 2 v ⊗ₜ[ℝ] L w := by
  simp [term]

def transfer (L : V →ₗ[ℝ] Z) :
    (⋀[ℝ]^3 V) →ₗ[ℝ] ((⋀[ℝ]^2 V) ⊗[ℝ] Z) :=
  exteriorPower.alternatingMapLinearEquiv (R := ℝ) (n := 3) (M := V)
    (N := ((⋀[ℝ]^2 V) ⊗[ℝ] Z)) (AlternatingMap.alternatizeUncurryFin
    (R := ℝ) (M := V) (N := ((⋀[ℝ]^2 V) ⊗[ℝ] Z)) (n := 2) (term L))

theorem transfer_apply (L : V →ₗ[ℝ] Z) (w u v : V) :
    transfer L (triple w u v) =
      pair u v ⊗ₜ[ℝ] L w - pair w v ⊗ₜ[ℝ] L u + pair w u ⊗ₜ[ℝ] L v := by
  rw [transfer, triple, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_three]
  have e0 : (0 : Fin 3).removeNth ![w,u,v] = ![u,v] := by funext i; fin_cases i <;> rfl
  have e1 : (1 : Fin 3).removeNth ![w,u,v] = ![w,v] := by funext i; fin_cases i <;> rfl
  have e2 : (2 : Fin 3).removeNth ![w,u,v] = ![w,u] := by funext i; fin_cases i <;> rfl
  simp [e0, e1, e2, term_apply, pair, sub_eq_add_neg]

theorem pair_swap (u v : V) : pair u v = -pair v u := by
  have h := (exteriorPower.ιMulti ℝ 2 (M := V)).map_swap ![v,u] (show (0 : Fin 2) ≠ 1 by decide)
  have eq : ![v,u] ∘ Equiv.swap 0 1 = ![u,v] := by funext i; fin_cases i <;> simp
  rw [eq] at h
  exact h

theorem pair_add_right (u v w : V) : pair u (v+w) = pair u v + pair u w := by
  rw [pair_swap u, pair_swap u v, pair_swap u w]
  unfold pair
  rw [AlternatingMap.map_vecCons_add, neg_add]

theorem triple_repeat (p q : V) : triple p q p = 0 :=
  (exteriorPower.ιMulti ℝ 3).map_eq_zero_of_eq ![p,q,p]
    (show ![p,q,p] (0 : Fin 3) = ![p,q,p] (2 : Fin 3) by rfl) (by decide)

def span (V : Type*) [AddCommGroup V] [Module ℝ V] :
    Submodule ℝ ((⋀[ℝ]^2 V) ⊗[ℝ] V) :=
  Submodule.span ℝ (Set.range fun x : V × V => pair x.1 x.2 ⊗ₜ[ℝ] x.2)

theorem diagonal_zero (q p : V) : (span V).mkQ (pair q p ⊗ₜ[ℝ] p) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨(q,p), rfl⟩)

theorem swap_quot (u v w : V) : (span V).mkQ (pair u v ⊗ₜ[ℝ] w) =
    -(span V).mkQ (pair v u ⊗ₜ[ℝ] w) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← map_add, ← add_tmul, pair_swap u v, neg_add_cancel, zero_tmul, map_zero]

theorem polar (u v w : V) : (span V).mkQ (pair u w ⊗ₜ[ℝ] v) =
    -(span V).mkQ (pair u v ⊗ₜ[ℝ] w) := by
  have h := diagonal_zero u (v+w)
  rw [pair_add_right, add_tmul, tmul_add, tmul_add, map_add, map_add, map_add,
    diagonal_zero, diagonal_zero, zero_add, add_zero, add_comm] at h
  exact eq_neg_of_add_eq_zero_left h

theorem pair_ext {W : Type*} [AddCommGroup W] [Module ℝ W]
    {f g : (⋀[ℝ]^2 V) ⊗[ℝ] Z →ₗ[ℝ] W}
    (h : ∀ u v : V, ∀ z : Z, f (pair u v ⊗ₜ[ℝ] z) = g (pair u v ⊗ₜ[ℝ] z)) : f = g := by
  apply TensorProduct.ext
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  apply LinearMap.ext
  intro z
  change f (exteriorPower.ιMulti ℝ 2 v ⊗ₜ[ℝ] z) =
    g (exteriorPower.ιMulti ℝ 2 v ⊗ₜ[ℝ] z)
  rw [show v = ![v 0,v 1] by funext i; fin_cases i <;> rfl]
  exact h _ _ z

/-- The reverse transfer composed with the boundary acts by 3 modulo the span. -/
theorem homotopy (z : (⋀[ℝ]^2 V) ⊗[ℝ] V) :
    (span V).mkQ (transfer (LinearMap.id : V →ₗ[ℝ] V) (wedge V z)) =
      (3 : ℝ) • (span V).mkQ z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb, smul_add]
  | tmul a w =>
    have ha : a ∈ Submodule.span ℝ (Set.range (exteriorPower.ιMulti ℝ 2 (M := V))) := by
      rw [exteriorPower.ιMulti_span]
      exact Submodule.mem_top
    induction ha using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [add_tmul, map_add, map_add, map_add, map_add, ha, hb, smul_add]
    | smul c a _ ha =>
      rw [← smul_tmul', map_smul, map_smul, map_smul, map_smul, ha, smul_comm]
    | mem a ha =>
      obtain ⟨v,rfl⟩ := ha
      rw [show v = ![v 0,v 1] by funext i; fin_cases i <;> rfl]
      rw [wedge_apply, transfer_apply, LinearMap.id_apply, LinearMap.id_apply,
        LinearMap.id_apply, map_add, map_sub, swap_quot w (v 1), swap_quot w (v 0),
        polar (v 1) (v 0) w, polar (v 0) (v 1) w, swap_quot (v 1) (v 0)]
      unfold pair
      module

theorem ker_wedge (V : Type*) [AddCommGroup V] [Module ℝ V] :
    LinearMap.ker (wedge V) = span V := by
  apply le_antisymm
  · intro z hz
    have h := homotopy z
    rw [LinearMap.mem_ker.mp hz, map_zero, map_zero] at h
    exact (Submodule.Quotient.mk_eq_zero _).mp
      ((smul_eq_zero.mp h.symm).resolve_left (by norm_num))
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨q,p⟩,rfl⟩
    exact LinearMap.mem_ker.mpr ((wedge_apply q p p).trans (triple_repeat p q))

/-- Transfer depends linearly on the choice of the new slot. -/
def transferMap : (V →ₗ[ℝ] Z) →ₗ[ℝ] (⋀[ℝ]^3 V) →ₗ[ℝ] ((⋀[ℝ]^2 V) ⊗[ℝ] Z) where
  toFun := transfer
  map_add' f g := by
    apply exteriorPower.linearMap_ext (R := ℝ) (M := V) (n := 3) (N := ((⋀[ℝ]^2 V) ⊗[ℝ] Z))
    apply AlternatingMap.ext
    intro x
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.add_apply, transfer,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
      AlternatingMap.alternatizeUncurryFin_apply, term_apply, tmul_add, smul_add,
      Finset.sum_add_distrib]
  map_smul' c f := by
    apply exteriorPower.linearMap_ext (R := ℝ) (M := V) (n := 3) (N := ((⋀[ℝ]^2 V) ⊗[ℝ] Z))
    apply AlternatingMap.ext
    intro x
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.smul_apply, transfer,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
      AlternatingMap.alternatizeUncurryFin_apply, term_apply, RingHom.id_apply,
      TensorProduct.tmul_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

end GoncharovKoszul
#print axioms GoncharovKoszul.homotopy
#print axioms GoncharovKoszul.ker_wedge
