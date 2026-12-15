import GoncharovHomology

/-!
# Rational bar cocycles on matrices

An inhomogeneous tuple function satisfying the alternating identity
induces a linear map on rational group homology. Its value on a class
is a finite sum over the representing chain. Under an inclusion the
representative changes by composing each tuple with the group map.
-/

noncomputable section
open scoped Classical
open CategoryTheory
namespace GoncharovHomology
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 780
set_option maxRecDepth 3400

variable (G : Type) [Group G] (k : ℕ)
abbrev Bar := (Fin k → G) →₀ ℚ
abbrev complex := groupHomology.inhomogeneousChains (Rep.trivial ℚ G ℚ)
abbrev Z := ↥((complex G).cycles k)

def down : Bar G k →ₗ[ℚ] Bar G (k-1) := ((complex G).d k (k-1)).hom
def boundary : Bar G (k+1) →ₗ[ℚ] Bar G k := ((complex G).d (k+1) k).hom
def chain : Z G k →ₗ[ℚ] Bar G k := ((complex G).iCycles k).hom
def cls : Z G k →ₗ[ℚ] H G k := ((complex G).homologyπ k).hom

theorem chain_closed (z : Z G k) : down G k (chain G k z) = 0 := by
  exact ConcreteCategory.congr_hom ((complex G).iCycles_d k (k-1)) z

theorem cls_surjective : Function.Surjective (cls G k) :=
  (ModuleCat.epi_iff_surjective ((complex G).homologyπ k)).mp inferInstance

theorem next_degree : (ComplexShape.down ℕ).next k = k-1 := by
  cases k with
  | zero => exact ChainComplex.next_nat_zero
  | succ k => exact ChainComplex.next_nat_succ k

def toCycle (c : Bar G k) (hc : down G k c = 0) : Z G k :=
  groupHomology.cyclesMk (A := Rep.trivial ℚ G ℚ) k (k-1)
    (next_degree k) c hc

theorem chain_toCycle (c : Bar G k) (hc : down G k c = 0) :
    chain G k (toCycle G k c hc) = c :=
  groupHomology.iCycles_mk (A := Rep.trivial ℚ G ℚ) (next_degree k) c hc

theorem chain_injective : Function.Injective (chain G k) :=
  (ModuleCat.mono_iff_injective ((complex G).iCycles k)).mp inferInstance

def boundaryZ : Bar G (k+1) →ₗ[ℚ] Z G k := ((complex G).toCycles (k+1) k).hom

theorem chain_boundaryZ (v : Bar G (k+1)) :
    chain G k (boundaryZ G k v) = boundary G k v :=
  ConcreteCategory.congr_hom ((complex G).toCycles_i (k+1) k) v

theorem cls_boundaryZ (v : Bar G (k+1)) : cls G k (boundaryZ G k v) = 0 :=
  ConcreteCategory.congr_hom ((complex G).toCycles_comp_homologyπ (k+1) k) v

variable {G k} {G' : Type} [Group G'] (f : G →* G')

def push (k : ℕ) : Bar G k →ₗ[ℚ] Bar G' k :=
  Finsupp.lmapDomain ℚ ℚ (fun g => f ∘ g)

abbrev barMorphism : complex G ⟶ complex G' :=
  groupHomology.chainsMap (A := Rep.trivial ℚ G ℚ) (B := Rep.trivial ℚ G' ℚ)
    f (𝟙 (Rep.trivial ℚ G ℚ))

def pushZ (k : ℕ) : Z G k →ₗ[ℚ] Z G' k :=
  (HomologicalComplex.cyclesMap (barMorphism f) k).hom

theorem push_eq (k : ℕ) : (barMorphism f |>.f k).hom = push f k := by
  apply Finsupp.lhom_ext
  intro g a
  exact (groupHomology.chainsMap_f_single
    (A := Rep.trivial ℚ G ℚ) (B := Rep.trivial ℚ G' ℚ)
    f (𝟙 (Rep.trivial ℚ G ℚ)) k g a).trans (by simp [push])

theorem chain_push (z : Z G k) :
    chain G' k (pushZ f k z) = push f k (chain G k z) := by
  rw [← push_eq]
  exact ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (barMorphism f) k) z

theorem cls_push (z : Z G k) :
    induced f k (cls G k z) = cls G' k (pushZ f k z) :=
  ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (barMorphism f) k) z

variable {D : Type} [AddCommGroup D] [Module ℚ D] (u : (Fin k → G) → D)

/-- The first face deletes the first entry. The last contracted face
deletes the last entry. All intervening faces multiply neighbors. -/
def Cocycle : Prop := ∀ g : Fin (k+1) → G,
  u (fun i => g i.succ) + ∑ j : Fin (k+1),
    (-1:ℚ) ^ (j.val+1) • u (Fin.contractNth j (· * ·) g) = 0

def evaluate : Bar G k →ₗ[ℚ] D := Finsupp.linearCombination ℚ u

theorem boundary_single (g : Fin (k+1) → G) (a : ℚ) :
    boundary G k (Finsupp.single g a) =
      Finsupp.single (fun i => g i.succ) a + ∑ j : Fin (k+1),
        (-1:ℚ) ^ (j.val+1) • Finsupp.single (Fin.contractNth j (· * ·) g) a := by
  unfold boundary complex
  rw [groupHomology.inhomogeneousChains.d_def]
  exact groupHomology.inhomogeneousChains.d_single (A := Rep.trivial ℚ G ℚ) k g a

theorem vanish (hu : Cocycle u) (c : Bar G (k+1)) : evaluate u (boundary G k c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb,zero_add]
  | single g a =>
    rw [← Finsupp.smul_single_one, map_smul, map_smul, boundary_single]
    simp only [evaluate,map_add,map_sum,map_smul,Finsupp.linearCombination_single,one_smul,
      hu g,smul_zero]

abbrev evaluation : (complex G).X k ⟶ ModuleCat.of ℚ D :=
  ModuleCat.ofHom (evaluate u)

theorem kills (hu : Cocycle u) : (complex G).d (k+1) k ≫ evaluation u = 0 := by
  apply ModuleCat.hom_ext
  exact LinearMap.ext (vanish u hu)

def period (hu : Cocycle u) : H G k →ₗ[ℚ] D :=
  ((complex G).homologyι k ≫ (complex G).descOpcycles (evaluation u) (k+1)
    (ChainComplex.prev ℕ k) (kills u hu)).hom

theorem period_cls (hu : Cocycle u) (z : Z G k) :
    period u hu (cls G k z) = evaluate u (chain G k z) := by
  have h : (complex G).homologyπ k ≫ (complex G).homologyι k ≫
      (complex G).descOpcycles (evaluation u) (k+1) (ChainComplex.prev ℕ k) (kills u hu) =
      (complex G).iCycles k ≫ evaluation u := by
    rw [HomologicalComplex.homology_π_ι_assoc,HomologicalComplex.p_descOpcycles]
  exact ConcreteCategory.congr_hom h z

theorem period_at (hu : Cocycle u) (c : Bar G k) (hc : down G k c = 0) :
    period u hu (cls G k (toCycle G k c hc)) = evaluate u c := by
  rw [period_cls,chain_toCycle]

theorem period_push (u' : (Fin k → G') → D) (hu : Cocycle u')
    (h : ∀ c : Bar G k, down G k c = 0 → evaluate u' (push f k c) = 0)
    (x : H G k) : period u' hu (induced f k x) = 0 := by
  obtain ⟨z,rfl⟩ := cls_surjective G k x
  rw [cls_push,period_cls,chain_push]
  exact h _ (chain_closed G k z)

end GoncharovHomology
open GoncharovHomology
#print axioms period_cls
#print axioms period_at
#print axioms period_push
