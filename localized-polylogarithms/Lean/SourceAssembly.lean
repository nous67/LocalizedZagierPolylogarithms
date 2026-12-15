import SourceAffineQuotient
import SourceAffineOne
import Mathlib.Algebra.DirectSum.Module

/-!
# A single realization of the graded source of CMRR §2

Take the algebraic direct sum of the exact-weight quotients and adjoin
the separate degree-one pair quotient. The higher-weight family is zero
in degrees zero and one. Each source word is defined in its own summand
before applying the equivalence. Its image has the same entries, in their
original order, even when two or more entries coincide.
-/
noncomputable section
open scoped DirectSum Classical
namespace GoncharovCut.Presentation.SourceAffine
open Spec
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 3200

variable (F : Type*) [Field F]

abbrev Part (n : ℕ) := ↥((affine F).weights n) ⧸ weightRelations F n

abbrev Native := (⨁ n, Part F n) × One.Q F

def inWeight (n : ℕ) : Part F n →ₗ[ℚ] Native F :=
  (DirectSum.lof ℚ ℕ (Part F) n).prod 0

def inOne : One.Q F →ₗ[ℚ] Native F := LinearMap.inr ℚ _ _

def tupleClass (n : ℕ) (L : List F) (hL : L.length = n+1) : Part F n :=
  Submodule.Quotient.mk
    (⟨affineEquiv F (cor (relations F) L),(affine F).cor_mem_weights hL⟩ :
      ↥((affine F).weights n))

def word : List F → Native F
  | [] => 0
  | [_] => 0
  | [x,y] => inOne F (One.sym x y)
  | x::y::z::L => inWeight F (L.length+2) (tupleClass F _ (x::y::z::L) rfl)

variable [Infinite F]

theorem internal : DirectSum.IsInternal (formal F).weights :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (independent F) (exhaustive F)

def assemble : (⨁ n, Part F n) ≃ₗ[ℚ] Space (W F) :=
  (DFinsupp.mapRange.linearEquiv (weightEquiv F)).trans
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap (formal F).weights) (internal F))

theorem assemble_lof (n : ℕ) (x : Part F n) :
    assemble F (DirectSum.lof ℚ ℕ (Part F) n x) = (weightEquiv F n x).val := by
  change DirectSum.coeLinearMap (formal F).weights
    (DirectSum.lmap (fun m => (weightEquiv F m).toLinearMap)
      (DirectSum.lof ℚ ℕ (Part F) n x)) = _
  rw [DirectSum.lmap_lof]
  exact DirectSum.coeLinearMap_of (formal F).weights n (weightEquiv F n x)

def toFull : Native F ≃ₗ[ℚ] Full.V (W F) :=
  (assemble F).prodCongr (One.equivalence F)

theorem toFull_inWeight (n : ℕ) (x : Part F n) :
    toFull F (inWeight F n x) = ((weightEquiv F n x).val,0) := by
  exact Prod.ext (assemble_lof F n x) (map_zero (One.equivalence F))

theorem toFull_inOne (x : One.Q F) :
    toFull F (inOne F x) = (0,One.equivalence F x) :=
  Prod.ext (map_zero (assemble F)) rfl

theorem toFull_tuple (n : ℕ) (L : List F) (hL : L.length = n+1) :
    toFull F (inWeight F n (tupleClass F n L hL)) = (cor (W F) L,0) := by
  rw [toFull_inWeight]
  exact Prod.ext (weightEquiv_cor F n L hL) rfl

theorem toFull_word (L : List F) :
    toFull F (word F L) = Full.fullCor (W F) L := by
  match L with
  | [] | [_] =>
    rw [word,map_zero,Full.fullCor_short _ (Arel_le_W F) _ (by simp)]
  | [x,y] =>
    rw [word,toFull_inOne,One.equivalence_sym,Full.fullCor_pair _ (Arel_le_W F)]
  | x::y::z::L =>
    rw [word,toFull_tuple,Full.fullCor,Full.line_ne _ (by simp)]

end GoncharovCut.Presentation.SourceAffine
open GoncharovCut.Presentation.SourceAffine
#print axioms internal
#print axioms assemble_lof
#print axioms toFull
#print axioms toFull_inWeight
#print axioms toFull_inOne
#print axioms toFull_tuple
#print axioms toFull_word
