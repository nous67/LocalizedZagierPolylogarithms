import GoncharovEdgeComparisonResults

/-!
# The two pointwise depth statements over number fields

We use the quotient by weight one from CMRR §4.3. In this quotient
weight one is zero. Depth is measured on field tuples as in Proposition
27. For the single letter, Definition 16 and (23) give the negative
correlator with arguments 1, n−1 zeros and the argument of the polylogarithm.
The other correlator has a single nonzero entry and vanishes.

The coLie component is represented by ordinary tensor words modulo
nonempty shuffle products, as in KRS I §3.2.2 and Definition 5.7.
Each homogeneous component uses only the letters of weights 2 through n.
The proofs use the concrete quotient and its faithful bracket tests.
-/
noncomputable section
open scoped Classical TensorProduct
open Module NumberField PeriodCriterion
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 470000
set_option synthInstance.maxSize 900
set_option maxRecDepth 4100

namespace NumberFieldReview
open GoncharovCut GoncharovCut.Presentation GoncharovCut.Presentation.Spec

variable (F : Type) [Field F] [NumberField F]

/-- Correlator form of the depth filtration in CMRR Proposition 27. -/
def tupleDepth (n k : ℕ) : Submodule ℚ ((formal F).weights n) :=
  Submodule.span ℚ {x | ∃ L : List F, L.length = n+1 ∧
    (L.filter (fun a => a ≠ 0)).length ≤ k+1 ∧ (formal F).cor L = x.val}

omit [NumberField F] in
theorem count_nonzero (e : ℕ → Fˣ) (L : List Vertex) :
    ((readList e L).filter (fun a => a ≠ 0)).length = nz L := by
  have he : (fun a : F => decide (a ≠ 0)) ∘ label e = Option.isSome := by
    funext v
    cases v <;> simp [label]
  rw [readList,List.filter_map,he,List.length_map]
  rfl

theorem tupleDepth_eq (n k : ℕ) : tupleDepth F n k = (formal F).D n k := by
  unfold tupleDepth Coalgebra.D Coalgebra.depth
  congr 1
  ext x
  constructor
  · rintro ⟨L,hL,hk,hx⟩
    obtain ⟨e,M,rfl⟩ := exists_readList L
    rw [count_nonzero] at hk
    exact ⟨e,M,by simpa only [readList,List.length_map] using hL,hk,hx⟩
  · rintro ⟨e,L,hL,hk,hx⟩
    exact ⟨readList e L,by simpa only [readList,List.length_map] using hL,
      by rwa [count_nonzero],hx⟩

theorem low_weights_zero (n : ℕ) (hn : n ≤ 1) (x : (formal F).weights n) : x = 0 := by
  have h : (formal F).weights n ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,L,hL,rfl⟩
    exact low (W F) (Arel_le_W F) _ (by rw [readList,List.length_map]; omega)
  exact Subtype.ext (h x.property)


/-- Projected I(0; L; a) of CMRR Definition 16. -/
def projectedIntegral (L : List F) (a : F) : Space (W F) :=
  (formal F).cor (L ++ [a]) - (formal F).cor (0 :: L)

/-- The span in CMRR Proposition 27, using nonzero endpoints. -/
def integralDepth (n k : ℕ) : Submodule ℚ (Space (W F)) :=
  Submodule.span ℚ {x | ∃ (L : List F) (a : Fˣ), L.length = n ∧
    (L.filter (fun y => y ≠ 0)).length ≤ k ∧ projectedIntegral F L a.val = x}

private theorem sparse_tuple (L : List F)
    (hs : (L.filter (fun a => a ≠ 0)).length < 2) : (formal F).cor L = 0 := by
  obtain ⟨e,M,rfl⟩ := exists_readList L
  rw [count_nonzero] at hs
  exact (formal F).sparse e M hs

theorem projected_single (n : ℕ) (a : Fˣ) :
    -projectedIntegral F (1 :: List.replicate (n-1) 0) a.val =
      (formal F).poly n a.val := by
  rw [projectedIntegral,sparse_tuple F (0 :: 1 :: List.replicate (n-1) 0)
    (by simp),sub_zero]
  rfl

private theorem tuple_in_integrals (n k : ℕ) (L : List F) (hl : L.length = n+1)
    (hc : (L.filter (fun a => a ≠ 0)).length ≤ k+1) :
    (formal F).cor L ∈ integralDepth F n k := by
  induction k generalizing L with
  | zero =>
    rw [sparse_tuple F L (by omega)]
    exact Submodule.zero_mem _
  | succ k ih =>
    by_cases hz : (L.filter (fun a => a ≠ 0)).length < 2
    · rw [sparse_tuple F L hz]
      exact Submodule.zero_mem _
    have hne : L.filter (fun a => a ≠ 0) ≠ [] := by
      intro h
      rw [h,List.length_nil] at hz
      omega
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨ham,haz⟩ := List.mem_filter.mp ha
    have h0 : a ≠ 0 := of_decide_eq_true haz
    obtain ⟨U,V,rfl⟩ := List.mem_iff_append.mp ham
    have he := (formal F).cyclic ((U ++ [a]) ++ V) (U ++ [a]).length
    rw [List.rotate_append_length_eq,List.append_assoc U,List.singleton_append,
      ← List.append_assoc V] at he
    rw [← he]
    have hlen : (V ++ U).length = n := by
      simp only [List.length_append,List.length_cons] at hl ⊢
      omega
    have hcount : ((V ++ U).filter (fun y => y ≠ 0)).length ≤ k+1 := by
      simp only [List.filter_append,List.filter_cons,haz,if_true,List.length_append,
        List.length_cons] at hc ⊢
      omega
    have hb := ih (0 :: (V ++ U)) (by simp [hlen]) (by simpa using hcount)
    have hi : projectedIntegral F (V ++ U) a ∈ integralDepth F n (k+1) :=
      Submodule.subset_span ⟨_,Units.mk0 a h0,hlen,hcount,rfl⟩
    have hle : integralDepth F n k ≤ integralDepth F n (k+1) := by
      apply Submodule.span_mono
      rintro _ ⟨A,b,hA,hB,rfl⟩
      exact ⟨A,b,hA,Nat.le_succ_of_le hB,rfl⟩
    have hu := Submodule.add_mem _ hi (hle hb)
    rw [projectedIntegral,sub_add_cancel] at hu
    exact hu

theorem integralDepth_eq (n k : ℕ) :
    integralDepth F n k = (tupleDepth F n k).map ((formal F).weights n).subtype := by
  rw [tupleDepth,Submodule.map_span]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨L,a,hlen,hcount,rfl⟩
    have hm (M : List F) (hl : M.length = n+1)
        (hc : (M.filter (fun y => y ≠ 0)).length ≤ k+1) :
        (formal F).cor M ∈ Submodule.span ℚ
          (((formal F).weights n).subtype '' {x | ∃ L : List F, L.length = n+1 ∧
            (L.filter (fun y => y ≠ 0)).length ≤ k+1 ∧ (formal F).cor L = x.val}) :=
      Submodule.subset_span ⟨⟨_,(formal F).cor_mem_weights hl⟩,⟨M,hl,hc,rfl⟩,rfl⟩
    exact Submodule.sub_mem _ (hm _ (by simp [hlen]) (by simpa using hcount))
      (hm _ (by simp [hlen]) (by simpa using Nat.le_succ_of_le hcount))
  apply Submodule.span_le.mpr
  rintro _ ⟨x,⟨L,hl,hc,hx⟩,rfl⟩
  change x.val ∈ integralDepth F n k
  rw [← hx]
  exact tuple_in_integrals F n k L hl hc


theorem projected_zero (L : List F) : projectedIntegral F L 0 = 0 := by
  have h := (formal F).cyclic (0 :: L) 1
  rw [List.rotate_cons_succ,List.rotate_zero] at h
  exact sub_eq_zero.mpr h

/-- Allow all endpoints, exactly as in the first clause of Proposition 27. -/
theorem integralDepth_unrestricted (n k : ℕ) :
    integralDepth F n k = Submodule.span ℚ {x | ∃ (L : List F) (a : F), L.length = n ∧
      (L.filter (fun y => y ≠ 0)).length ≤ k ∧ projectedIntegral F L a = x} := by
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨L,a,hl,hk,rfl⟩
    exact ⟨L,a.val,hl,hk,rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨L,a,hl,hk,rfl⟩
  by_cases ha : a = 0
  · rw [ha,projected_zero]
    exact Submodule.zero_mem _
  exact Submodule.subset_span ⟨L,Units.mk0 a ha,hl,hk,rfl⟩

variable {η : ℝ} (h : DepthAtAllWeights F η)
include h

theorem firstLayer_eq (n : ℕ) : (formal F).firstLayer n = (formal F).K n := by
  by_cases hn : 2 ≤ n
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact (formal F).first_eq i (asUnit (F:=F) (η:=η)) (h.1 i) (Fin.last i)
  refine le_antisymm ((formal F).first_le n) ?_
  intro x hx
  have hz : x = 0 := congrArg Subtype.val (low_weights_zero F n (by omega) ⟨x,hx.1⟩)
  rw [hz]
  exact Submodule.zero_mem _

/-- CMRR Conjecture 42 for the original truncated cobracket. -/
theorem cmrr42 (n : ℕ) (hn : 1 ≤ n) (x : (formal F).weights n) :
    x.val ∈ Submodule.span ℚ (Set.range (fun a : Fˣ => (formal F).poly n a.val)) ↔
      (formal F).d x.val = 0 := by
  by_cases hn' : 2 ≤ n
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' hn'
    constructor
    · intro hx
      have he : Submodule.span ℚ (Set.range (fun a : Fˣ => (formal F).poly (i+2) a.val))
          ≤ (formal F).K (i+2) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨a,rfl⟩
        exact (formal F).poly_mem _ (by omega) a
      exact (he hx).2
    intro hx
    have hmem : x.val ∈ (formal F).K (i+2) := ⟨x.property,hx⟩
    have hs : (formal F).K (i+2) = Submodule.span ℚ
        (Set.range (fun a : Goncharov.Points F η => (formal F).poly (i+2) a.val)) :=
      (formal F).primitive_span i (asUnit (F:=F) (η:=η)) (h.1 i) (Fin.last i)
    rw [hs] at hmem
    refine Submodule.span_mono ?_ hmem
    rintro _ ⟨a,rfl⟩
    exact ⟨asUnit a,rfl⟩
  have he : n = 1 := by omega
  subst n
  rw [low_weights_zero F 1 le_rfl x]
  simp

/-- CMRR Conjecture 44. The kth iterated truncated cobracket has
length k+1. The statement also covers k = 0. -/
theorem cmrr44 (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (x : (formal F).weights n) :
    x ∈ tupleDepth F n k ↔
      (formal F).lieCut (degree (n-2)) n k (independent F) (anti F) (jacobi F) x = 0 := by
  rw [tupleDepth_eq,← LinearMap.mem_ker]
  by_cases hn' : 2 ≤ n
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' hn'
    have ht := (formal F).depthResult_of_generation i (asUnit (F:=F) (η:=η))
      (h.1 i) (independent F) (anti F) (jacobi F) (Fin.last i)
    exact Iff.of_eq (congrArg (fun U => x ∈ U) (ht.2.2 k).2.1.1)
  have he : n = 1 := by omega
  subst n
  rw [low_weights_zero F 1 le_rfl x]
  simp

/- In weight one the source is zero and every nonempty word would
require mass at least two. -/
omit h in
private theorem low_graded (k : ℕ) :
    ∃ e : (formal F).gr 1 k ≃ₗ[ℚ] Shuffle.model (degree 0) 1 (k+1) (formal F).K,
      ∀ x : (formal F).D 1 (k+1),
        Shuffle.evaluate (degree 0) 1 (k+1) (formal F).K (Nat.succ_pos k)
          (e (Submodule.Quotient.mk x)) =
        Shuffle.evaluate (degree 0) 1 (k+1) (formal F).weights (Nat.succ_pos k)
          ((formal F).lieCut (degree 0) 1 k (independent F) (anti F) (jacobi F) x.val) := by
  have hs (x : (formal F).gr 1 k) : x = 0 := by
    refine Submodule.Quotient.induction_on _ x fun y => ?_
    have hy : y = 0 := Subtype.ext (low_weights_zero F 1 le_rfl y.val)
    rw [hy]
    rfl
  have ht (t : Tree (Fin (0+1)) (Module.Dual ℚ (Space (W F))))
      (hm : t.mass (degree 0) = 1) : False := by
    have hb := t.bound (degree 0) (lower 0)
    have hp := t.pos
    omega
  let Z : (formal F).gr 1 k →ₗ[ℚ] Shuffle.model (degree 0) 1 (k+1) (formal F).K := 0
  have hz : Function.Bijective Z := by
    constructor
    · exact fun x y _ => (hs x).trans (hs y).symm
    intro y
    refine ⟨0,Shuffle.faithful (degree 0) 1 (k+1) (formal F).K (Nat.succ_pos k) ?_⟩
    funext t
    exact (ht t.val t.property.2).elim
  refine ⟨LinearEquiv.ofBijective Z hz,fun _ => ?_⟩
  funext t
  exact (ht t.val t.property.2).elim

/-- The second part of CMRR Conjecture 44 in length k+1. Thus the
graded source is D_{k+1}/D_k and the map uses k cuts. In the target
the letters are the depth-one subspaces themselves. Agreement on
every bracket test uniquely specifies the induced isomorphism. -/
theorem cmrr44_graded (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    ∃! e : (formal F).gr n k ≃ₗ[ℚ]
        Shuffle.model (degree (n-2)) n (k+1) (formal F).firstLayer,
      ∀ x : (formal F).D n (k+1),
        Shuffle.evaluate (degree (n-2)) n (k+1) (formal F).firstLayer (Nat.succ_pos k)
          (e (Submodule.Quotient.mk x)) =
        Shuffle.evaluate (degree (n-2)) n (k+1) (formal F).weights (Nat.succ_pos k)
          ((formal F).lieCut (degree (n-2)) n k (independent F) (anti F) (jacobi F) x.val) := by
  rw [show (formal F).firstLayer = (formal F).K from funext (firstLayer_eq F h)]
  apply existsUnique_of_exists_of_unique
  · by_cases hn' : 2 ≤ n
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' hn'
      have ht := (formal F).depthResult_of_generation i (asUnit (F:=F) (η:=η))
        (h.1 i) (independent F) (anti F) (jacobi F) (Fin.last i)
      exact (ht.2.2 k).2.1.2
    have he : n = 1 := by omega
    subst n
    exact low_graded F k
  intro e f he hf
  apply LinearEquiv.ext
  intro x
  refine Submodule.Quotient.induction_on _ x fun y => ?_
  exact Shuffle.faithful (degree (n-2)) n (k+1) (formal F).K (Nat.succ_pos k)
    ((he y).trans (hf y).symm)

/-- The classical generator in the iterated-integral convention (23). -/
theorem cmrr42_integrals (n : ℕ) (hn : 1 ≤ n) (x : (formal F).weights n) :
    x.val ∈ Submodule.span ℚ (Set.range (fun a : Fˣ =>
      -projectedIntegral F (1 :: List.replicate (n-1) 0) a.val)) ↔
      (formal F).d x.val = 0 := by
  simp only [projected_single]
  exact cmrr42 F h n hn x

/-- The same criterion in the projected iterated-integral convention. -/
theorem cmrr44_integrals (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (x : (formal F).weights n) :
    x.val ∈ integralDepth F n k ↔
      (formal F).lieCut (degree (n-2)) n k (independent F) (anti F) (jacobi F) x = 0 := by
  rw [integralDepth_eq,← cmrr44 F h n hn k x]
  constructor
  · rintro ⟨y,hy,he⟩
    exact (show y = x from Subtype.ext he) ▸ hy
  exact fun hx => ⟨x,hx,rfl⟩

end NumberFieldReview
#print axioms NumberFieldReview.count_nonzero
#print axioms NumberFieldReview.tupleDepth_eq
#print axioms NumberFieldReview.low_weights_zero
#print axioms NumberFieldReview.firstLayer_eq
#print axioms NumberFieldReview.cmrr42
#print axioms NumberFieldReview.cmrr44
#print axioms NumberFieldReview.cmrr44_graded
#print axioms NumberFieldReview.projected_single
#print axioms NumberFieldReview.integralDepth_eq
#print axioms NumberFieldReview.cmrr42_integrals
#print axioms NumberFieldReview.cmrr44_integrals
#print axioms NumberFieldReview.projected_zero
#print axioms NumberFieldReview.integralDepth_unrestricted
