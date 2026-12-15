import SourceFullResults
import GoncharovSpecDegree
import GoncharovTriTrace
import GoncharovCircleHodge
import GoncharovUniversalDepth

/-!
# Scalar descent from one-word differential laws

This supplement works with the affine presentation over ℂ. No period on a
specialization quotient is assumed. In particular the input does not say
that a relation is killed. It asks for continuity of the one-word
functions and that their derivatives are computed by a common linear
functional on the tensor of the lower-weight functions and logarithms.
The evaluation on a classical word is a separate analytic hypothesis.

Run from the built Lean directory with
    lake env lean -s65536 ../HodgeDescent.lean
-/
noncomputable section
open scoped Classical TensorProduct
open Filter GoncharovCut GoncharovCut.Presentation GoncharovCut.Presentation.Spec
open GoncharovPeriod GoncharovPeriod.KRS

namespace NumberFieldAudit.Scalar
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 470000
set_option synthInstance.maxSize 940
set_option maxRecDepth 4500

abbrev K := RatFunc ℂ
abbrev Scalars := ℕ → A ℂ →ₗ[ℚ] ℝ

/-- Index n denotes weight n+1. The first affine slot is zero, since
weight one is kept separately by the full cut. -/
def row (P : Scalars) (n : ℕ) : A ℂ →ₗ[ℚ] ℝ :=
  (P n).comp (project (Arel ℂ) (homogeneous_Arel ℂ) (n+1))

/-- Keep *functions* of a complex parameter, not only values at a
particular point. This allows the use of transverse derivatives. -/
def lower (P : Scalars) (n : ℕ) : A K →ₗ[ℚ] (Fin n → ℂ → ℝ) :=
  LinearMap.pi fun i => LinearMap.pi fun z => (row P i.val).comp (atPoint z)

abbrev Factors (n : ℕ) := (Fin n → ℂ → ℝ) × Full.G K
abbrev Square (n : ℕ) := Factors n ⊗[ℚ] Factors n

def observed (P : Scalars) (n : ℕ) : A K →ₗ[ℚ] Square n :=
  let T := (lower P n).prodMap (LinearMap.id : Module.End ℚ (Full.G K))
  (TensorProduct.map T T).comp (Full.d K)

def along (P : Scalars) (n : ℕ) (x : A K) (t : ℝ) : ℝ :=
  P n (atPoint (t:ℂ) x)

/-- For each weight, use the same differential rule for all words.
The exceptional finite set is allowed to depend on the word. -/
def Differential (P : Scalars) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∃ B : ℝ → Square n →ₗ[ℚ] ℝ, ∀ L : List K, L.length = n+2 →
      Continuous (along P n (cor (Arel K) L)) ∧
      ∀ᶠ t in cofinite, HasDerivAt (along P n (cor (Arel K) L))
        (B t (observed P n (cor (Arel K) L))) t

variable {P : Scalars}

/-- Pass from individual words to the whole affine homogeneous space. -/
theorem trace_weight (hd : Differential P) (n : ℕ) (hn : 1 ≤ n) :
    ∃ B : ℝ → Square n →ₗ[ℚ] ℝ, ∀ x ∈ (affine K).weights (n+1),
      GoncharovBW.Trace B (observed P n x) (P n (difference ℂ x)) := by
  obtain ⟨B,hB⟩ := hd n hn
  refine ⟨B,fun x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨e,L,hL,rfl⟩ := hy
    obtain ⟨hc,ht⟩ := hB (readList e L) (by simpa only [readList,List.length_map] using hL)
    refine ⟨_,hc,ht,?_⟩
    simp only [along,Complex.ofReal_zero,Complex.ofReal_one,difference,
      LinearMap.sub_apply,map_sub]
    rfl
  | zero => simp only [map_zero]; exact GoncharovBW.Trace.zero
  | add x y _ _ hx hy => rw [map_add,map_add,map_add]; exact hx.add hy
  | smul c x _ hx => rw [map_smul,map_smul,map_smul]; exact hx.scale c

/-- If every lower row kills relations, then the tensor detected by
the differential vanishes on any admissible family of weight n+1. -/
theorem observed_zero (n : ℕ)
    (ih : ∀ i < n, allRel ℂ ≤ LinearMap.ker (row P i))
    {x : A K} (hx : x ∈ prim (n+1) (R n K)) : observed P n x = 0 := by
  apply cutMod_factor (LinearMap.id : Module.End ℚ (Full.G K)) (lower P n) _
    (LinearMap.mem_ker.mp hx.2)
  intro y hy
  apply LinearMap.mem_ker.mpr
  funext i z
  have h : atPoint z y ∈ R n ℂ := specializes ℂ n z hy
  exact LinearMap.mem_ker.mp (ih i i.isLt (R_le_all ℂ n h))

/-- Induction through rational function fields uses the archived
specialization theorem. No dimension or number-field input occurs. -/
theorem descent (hd : Differential P) (n : ℕ) : allRel ℂ ≤ LinearMap.ker (row P n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y hy
    have h : project (Arel ℂ) (homogeneous_Arel ℂ) (n+1) y ∈ degreeRel ℂ n :=
      project_degree ℂ n hy
    obtain ⟨x,hx,hxy⟩ := h
    rw [LinearMap.mem_ker,row,LinearMap.comp_apply,← hxy]
    by_cases hn : 1 ≤ n
    · obtain ⟨B,t⟩ := trace_weight hd n hn
      exact (t x hx.1).vanish (observed_zero n ih hx)
    have hz : x ∈ (affine K).weights (n+1) := hx.1
    rw [show n = 0 by omega,affine_low _ 1 le_rfl,Submodule.mem_bot] at hz
    rw [hz,map_zero,map_zero]

/-- A genuine functional on the complex specialization quotient. -/
def period (hd : Differential P) (n : ℕ) : Space (W ℂ) →ₗ[ℚ] ℝ :=
  (W ℂ).liftQ ((row P n).comp (Arel ℂ).mkQ) (by
    intro x hx
    exact descent hd n (show (Arel ℂ).mkQ x ∈ allRel ℂ from hx))

theorem period_word (hd : Differential P) (n : ℕ) (L : List ℂ) (h : L.length = n+2) :
    period hd n (cor (W ℂ) L) = P n (cor (Arel ℂ) L) := by
  change P n (project _ _ _ (cor (Arel ℂ) L)) = _
  rw [project_cor,if_pos h]

/-- The sign is for the positive correlator, before forming the
negative word defining the classical polylogarithm. -/
def ClassicalValue (P : Scalars) (a : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, 4 ≤ j+2 → a (j+2) ≠ 0 ∧ ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 →
    (P (j+1) (cor (Arel ℂ) (classicalWord j z)) : ℂ) = -literal (j+2) (a (j+2)) z

variable {a : ℕ → ℝ}
theorem open_formula (hd : Differential P) (hv : ClassicalValue P a) (i : ℕ) :
    ComplexOpenFormula i a (fun j => period hd (j+1)) := by
  intro j hj _
  obtain ⟨ha,he⟩ := hv j hj
  refine ⟨ha,fun z hz hlt => ?_⟩
  change (period hd (j+1) (-cor (W ℂ) (classicalWord j z)) : ℂ) = _
  rw [map_neg,period_word hd _ _ (classicalWord_length j z),Complex.ofReal_neg,he z hz hlt,
    neg_neg]

variable (F : Type) [Field F] [NumberField F]

theorem number_field_equations (hd : Differential P) (hv : ClassicalValue P a)
    (i : ℕ) (η : ℝ) : FunctionalEquation F i η :=
  functional_of_window i a _ F η (window_of_open i a _ (open_formula hd hv i))

/-- This form of the depth result uses only a separate full primitive
bound, in addition to the scalar differential and evaluation inputs. -/
theorem depth (hd : Differential P) (hv : ClassicalValue P a)
    (hb : ∀ i, PrimitiveBound F i) :
    Generation F ∧ FullClassicalSpan F ∧ DepthCriterion F ∧ Graded F ∧ AssembledGraded F := by
  have d (η : ℝ) (hη : 0 < η) : DepthAtAllWeights F η :=
    universal_depth F η hη (fun i => number_field_equations F hd hv i η) hb
  obtain ⟨c,dk,g⟩ := cmrr F (d 1 one_pos)
  exact ⟨fun η hη => (d η hη).1,full_classical F c,dk,g,assemble_graded F g⟩

section
variable {C : Type} [AddCommGroup C] [Module ℚ C]
/-- The target D in the joint theorem can be the formal space over ℂ.
Its embedding maps require only the given word formula over F.
No injectivity of the supplied map ρ is needed for this calculation. -/
def across (ρ : C →ₗ[ℚ] SourceAffine.Native F) (σ : F →+* ℂ) :
    C →ₗ[ℚ] Space (W ℂ) :=
  (embedFormal σ).comp ((LinearMap.fst ℚ (Space (W F)) (Full.G F)).comp
    ((SourceAffine.toFull F).toLinearMap.comp ρ))

theorem embedding_law (c : List F → C) (ρ : C →ₗ[ℚ] SourceAffine.Native F)
    (hw : ∀ L : List F, 2 ≤ L.length → ρ (c L) = SourceAffine.word F L)
    (σ : F →+* ℂ) (L : List F) (hL : 3 ≤ L.length) :
    across F ρ σ (c L) = cor (W ℂ) (L.map σ) := by
  change embedFormal σ (SourceAffine.toFull F (ρ (c L))).1 = _
  rw [hw L (by omega),SourceAffine.toFull_word,Full.fullCor]
  exact embedFormal_cor σ L

end

def realPeriod (hd : Differential P) (n : ℕ) : Space (W ℂ) →ₗ[ℚ] ℝ :=
  period hd (n-1)

theorem period_law (hd : Differential P) (hv : ClassicalValue P a) :
    ∀ j : ℕ, 4 ≤ j+2 → a (j+2) ≠ 0 ∧ ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 →
      (realPeriod hd (j+2) (-cor (W ℂ) (classicalWord j z)) : ℂ) =
        literal (j+2) (a (j+2)) z := by
  intro j hj
  exact open_formula hd hv j j hj le_rfl

/-- A fixed complex phase for the entire weight can be removed before
taking the real coordinate. No change to a relative coefficient is allowed. -/
def rephase {V : Type} [AddCommGroup V] [Module ℚ V]
    (c : ℂ) (h : V →ₗ[ℚ] ℂ) : V →ₗ[ℚ] ℝ :=
  (Complex.reLm.restrictScalars ℚ).comp ((LinearMap.mulLeft ℚ c⁻¹).comp h)

theorem rephase_value {V : Type} [AddCommGroup V] [Module ℚ V]
    (n : ℕ) (hn : 2 ≤ n) (z : ℂ) (c : ℂ) (hc : c ≠ 0)
    (h : V →ₗ[ℚ] ℂ) (x : V) (he : h x = c * (-literal n 1 z)) :
    (rephase c h x : ℂ) = -literal n 1 z := by
  change ((c⁻¹ * h x).re : ℂ) = _
  rw [he,inv_mul_cancel_left₀ hc,literal_eq hn,expansion_eq n hn,← lead_real hn]
  simp

/-- Direct alternative for a reader citing the complex formal period
as in CMRR Proposition 48 and Remark 49.  A fixed nonzero complex
factor per weight is enough. -/
def FormalValue (h : ℕ → Space (W ℂ) →ₗ[ℚ] ℂ) (c : ℕ → ℂ) : Prop :=
  ∀ j : ℕ, 4 ≤ j+2 → c (j+2) ≠ 0 ∧ ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 →
    h (j+2) (cor (W ℂ) (classicalWord j z)) = c (j+2) * (-literal (j+2) 1 z)

theorem direct_period {h : ℕ → Space (W ℂ) →ₗ[ℚ] ℂ} {c : ℕ → ℂ}
    (hv : FormalValue h c) (i : ℕ) :
    ComplexOpenFormula i (fun _ => 1) (fun j => rephase (c (j+2)) (h (j+2))) := by
  intro j hj _
  obtain ⟨hc,he⟩ := hv j hj
  refine ⟨one_ne_zero,fun z hz hlt => ?_⟩
  change (rephase (c (j+2)) (h (j+2)) (-cor (W ℂ) (classicalWord j z)) : ℂ) = _
  rw [map_neg,Complex.ofReal_neg,rephase_value (j+2) (by omega) z _ hc _ _ (he z hz hlt),
    neg_neg]

theorem direct_equations {h : ℕ → Space (W ℂ) →ₗ[ℚ] ℂ} {c : ℕ → ℂ}
    (hv : FormalValue h c) (i : ℕ) (η : ℝ) : FunctionalEquation F i η :=
  functional_of_window i _ _ F η (window_of_open i _ _ (direct_period hv i))

open NumberField PeriodCriterion BBDR.Published EdgeRealization
variable (A : ℕ → Type) [∀ n, AddCommGroup (A n)] (r : ∀ j, A (j+2) →+ target F j)
    (C : Type) [AddCommGroup C] [Module ℚ C] (c : List F → C)
    (δ : C →ₗ[ℚ] C ⊗[ℚ] C) (s : ℚ)
    (ρ : C →ₗ[ℚ] SourceAffine.Native F)

/-- The two separate embedding and period arguments of the archived theorem
are supplied by the scalar construction. All other inputs are explicit. -/
theorem joint (hdiff : Differential P) (hv : ClassicalValue P a)
    (hb : ∀ j, IntegralBorel F j (r j))
    (hc : ∀ j, ComparisonExists F standard j (rationalRegulator F j (r j)))
    (hg : SourceSpanning.generated c) (hd : SourceSpanning.decomposition c)
    (hs : s ≠ 0)
    (hcut : ∀ L : List F, 2 ≤ L.length → L.Nodup → δ (c L) = SourceCut.normalized s c L)
    (hword : ∀ L : List F, 2 ≤ L.length → ρ (c L) = SourceAffine.word F L)
    (hinj : Function.Injective ρ)
    (hk : ∀ n : ℕ, 2 ≤ n → Nonempty ((ℚ ⊗[ℤ] A n) ≃ₗ[ℚ]
      ↥(weight F c n ⊓ LinearMap.ker δ : Submodule ℚ C)))
    : Zagier F A r ∧ Generation F ∧ FullClassicalSpan F ∧ DepthCriterion F ∧
      Graded F ∧ AssembledGraded F :=
  full_results F A r C c δ s ρ (Space (W ℂ)) (cor (W ℂ)) (across F ρ)
    (realPeriod hdiff) a hb hc hg hd hs hcut hword hinj hk
    (embedding_law F c ρ hword) (period_law hdiff hv)

end NumberFieldAudit.Scalar
open NumberFieldAudit.Scalar
#print axioms trace_weight
#print axioms observed_zero
#print axioms descent
#print axioms period_word
#print axioms open_formula
#print axioms number_field_equations
#print axioms depth
#print axioms embedding_law
#print axioms period_law
#print axioms rephase_value
#print axioms direct_period
#print axioms direct_equations
#print axioms NumberFieldAudit.Scalar.joint
