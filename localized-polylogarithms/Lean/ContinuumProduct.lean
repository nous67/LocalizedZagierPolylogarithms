import ContinuumFields

/-!
# Simultaneous cell representatives on a dependent product

The projection in one coordinate averages an arbitrary representative.
If the old representative is constant on earlier cells, the new one
retains that property. Iterating yields a function of finitely many cell
indices without any assertion of commutativity.
-/
noncomputable section
open MeasureTheory Finset Filter MarginalControl CellCoercivity
open scoped InnerProductSpace
namespace Continuum
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000

structure Cells {X : Type} [MeasurableSpace X] (μ : Measure X) where
  count : ℕ
  c : X → Fin count
  rep : Fin count → X
  mc : Measurable c
  pos : ∀ a, 0 < μ.real (c ⁻¹' {a})
  pick : ∀ a, c (rep a) = a

variable {n : ℕ} {X : Fin (n+1) → Type} [∀ i, MeasurableSpace (X i)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {I : Type*} [Fintype I]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]

abbrev Rest (X : Fin (n+1) → Type) (i : Fin (n+1)) := ∀ j, X (i.succAbove j)
abbrev others (μ : ∀ i, Measure (X i)) (i : Fin (n+1)) :=
  Measure.pi fun j => μ (i.succAbove j)

def insert (X : Fin (n+1) → Type) [∀ i, MeasurableSpace (X i)] (i : Fin (n+1)) :
    (Rest X i × X i) ≃ᵐ (∀ j, X j) :=
  MeasurableEquiv.prodComm.trans (MeasurableEquiv.piFinSuccAbove X i).symm

theorem insert_apply (i : Fin (n+1)) (v : Rest X i × X i) :
    insert X i v = i.insertNth v.2 v.1 := rfl

theorem insert_symm (i : Fin (n+1)) (z : ∀ j, X j) :
    (insert X i).symm z = (i.removeNth z,z i) := rfl

theorem preserving (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] (i : Fin (n+1)) :
    MeasurePreserving (insert X i) ((others μ i).prod (μ i)) (Measure.pi μ) :=
  (measurePreserving_piFinSuccAbove μ i).symm.comp Measure.measurePreserving_swap

variable (c : ∀ i, Cells (μ i)) (g : E → (∀ j, X j) → I → ℝ)

def Stable : Prop :=
  ∀ i x, ∃ y, IsAverage (μ i) (others μ i) (fun u v => g u (insert X i v)) (c i).c x y

def idx (k : ℕ) : Fin (n+1) := ⟨k % (n+1), Nat.mod_lt _ (by omega)⟩

abbrev spaces (k : ℕ) :=
  space (μ (idx k)) (others μ (idx k)) (fun u v => g u (insert X (idx k) v)) (c (idx k)).c

theorem projected [CompleteSpace E] (d : Realization (Measure.pi μ) g) (hc : Stable c g)
    (k : ℕ) (x : E) :
    IsAverage (μ (idx k)) (others μ (idx k)) (fun u v => g u (insert X (idx k) v))
      (c (idx k)).c x ((spaces c g k).starProjection x) :=
  projection (d.pull (preserving μ _)) (fun a => (c _).mc (measurableSet_singleton a))
    (c _).pos (hc _) x

def average (i : Fin (n+1)) (f : (∀ j, X j) → I → ℝ) (z : ∀ j, X j) (a : I) :=
  mean (μ i) (c i).c (fun r => f (i.insertNth r (i.removeNth z)) a) ((c i).c (z i))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I] in
theorem representative (i : Fin (n+1)) {x y : E}
    (hx : IsAverage (μ i) (others μ i) (fun u v => g u (insert X i v)) (c i).c x y)
    {f : (∀ j, X j) → I → ℝ} (hf : ∀ᵐ z ∂Measure.pi μ, g x z = f z) :
    ∀ᵐ z ∂Measure.pi μ, g y z = average c i f z := by
  have hh := (preserving μ i).quasiMeasurePreserving.ae hf
  have hslice := Measure.ae_ae_of_ae_prod hh
  have hz : ∀ᵐ z ∂(others μ i).prod (μ i), g y (insert X i z) = average c i f (insert X i z) := by
    filter_upwards [hx, (Measure.quasiMeasurePreserving_fst (μ := others μ i) (ν := μ i)).ae hslice]
      with z h1 h2
    funext a
    rw [h1 a, average, insert_apply, Fin.removeNth_insertNth, Fin.insertNth_apply_same]
    unfold mean
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae h2] with r hr
    exact congrFun hr a
  filter_upwards [(preserving μ i).symm.quasiMeasurePreserving.ae hz] with z hz'
  simpa only [MeasurableEquiv.apply_symm_apply] using hz'

def Invariant (k : ℕ) (f : (∀ j, X j) → I → ℝ) : Prop :=
  ∀ z w, (∀ i : Fin (n+1), i.val < k → (c i).c (z i) = (c i).c (w i)) →
    (∀ i : Fin (n+1), k ≤ i.val → z i = w i) → f z = f w

omit [Fintype I] [∀ i, IsProbabilityMeasure (μ i)] in
theorem preserve {k : ℕ} (hk : k < n+1) {f : (∀ j, X j) → I → ℝ}
    (hf : Invariant c k f) : Invariant c (k+1) (average c (idx k) f) := by
  intro z w h₁ h₂
  let i : Fin (n+1) := idx k
  have hi : i.val = k := Nat.mod_eq_of_lt hk
  have he : ∀ r : X i, f (i.insertNth r (i.removeNth z)) = f (i.insertNth r (i.removeNth w)) := by
    intro r
    apply hf
    · intro j
      induction j using i.succAboveCases with
      | x => simp
      | p l =>
        simp only [Fin.insertNth_apply_succAbove, Fin.removeNth]
        exact fun h => h₁ _ (by omega)
    · intro j
      induction j using i.succAboveCases with
      | x => simp
      | p l =>
        simp only [Fin.insertNth_apply_succAbove, Fin.removeNth]
        have ne := Fin.succAbove_ne i l
        have ht : (i.succAbove l).val ≠ k := by rw [← hi]; exact ne ∘ Fin.ext
        exact fun h => h₂ _ (by omega)
  funext a
  change mean (μ i) (c i).c _ ((c i).c (z i)) = mean (μ i) (c i).c _ ((c i).c (w i))
  rw [h₁ i (by omega)]
  exact congrArg (fun fn : X i → ℝ => mean (μ i) (c i).c fn ((c i).c (w i)))
    (funext fun r => congrFun (he r) a)

theorem iterate [CompleteSpace E] (d : Realization (Measure.pi μ) g) (hc : Stable c g)
    (k : ℕ) (hk : k ≤ n+1) (x : E) :
    ∃ f, Invariant c k f ∧ ∀ᵐ z ∂Measure.pi μ, g (Coercivity.chain (spaces c g) k x) z = f z := by
  induction k with
  | zero =>
    refine ⟨g x,?_,Eventually.of_forall fun _ => rfl⟩
    intro z w _ h
    rw [show z = w from funext fun i => h i (Nat.zero_le _)]
  | succ k ih =>
    obtain ⟨f,hf,he⟩ := ih (by omega)
    exact ⟨_,preserve c hk hf,representative c g (idx k) (projected c g d hc k _) he⟩

abbrev Code := ∀ i, Fin (c i).count
def code (z : ∀ i, X i) : Code c := fun i => (c i).c (z i)

theorem positive (b : Code c) : 0 < Measure.pi μ {z | code c z = b} := by
  have he : {z | code c z = b} = Set.univ.pi (fun i => (c i).c ⁻¹' {b i}) := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_univ_pi, Set.mem_preimage, Set.mem_singleton_iff,code,
      funext_iff]
  rw [he,Measure.pi_pi]
  apply pos_iff_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro i _ hi
  have hp := (c i).pos (b i)
  rw [Measure.real,hi,ENNReal.toReal_zero] at hp
  exact lt_irrefl _ hp

theorem joint [CompleteSpace E] (d : Realization (Measure.pi μ) g) (hc : Stable c g) (x : E) :
    ∃ v : Code c → I → ℝ, ∀ᵐ z ∂Measure.pi μ,
       g (Coercivity.chain (spaces c g) (n+1) x) z = v (code c z) := by
  obtain ⟨f,hf,he⟩ := iterate c g d hc _ le_rfl x
  refine ⟨fun b => f (fun i => (c i).rep (b i)),?_⟩
  filter_upwards [he] with z hz
  exact hz.trans (hf _ _ (fun i _ => ((c i).pick _).symm) (fun i h => by omega))

theorem finite [CompleteSpace E] (d : Realization (Measure.pi μ) g) (hc : Stable c g) :
    FiniteDimensional ℝ (LinearMap.range (Coercivity.chain (spaces c g) (n+1)).toLinearMap) :=
  CellCoercivity.finite_rank _ _ _ d.energy d.add d.smul (code c) (positive c) (joint c g d hc)

end Continuum
#print axioms Continuum.preserving
#print axioms Continuum.projected
#print axioms Continuum.representative
#print axioms Continuum.preserve
#print axioms Continuum.iterate
#print axioms Continuum.positive
#print axioms Continuum.joint
#print axioms Continuum.finite
