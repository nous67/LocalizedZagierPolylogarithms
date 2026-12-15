import GoncharovCutAffine

/-!
# The higher-weight affine presentation of CMRR §2.1

All lists of field elements are allowed, including repetitions. The source
relations below are (A1), (A2), (A4), (A5), (A6) on lists of length n+1
for n ≥ 2. Shorter lists represent zero in the higher-weight summand.
The distinct degree-one summand uses the rationalized multiplicative group.
-/

noncomputable section
namespace GoncharovCut.Presentation.SourceAffine
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 210000

variable {F : Type*} [Field F]

inductive Generator (F : Type*) [Field F] : Free F → Prop where
  | short (L : List F) (h : L.length ≤ 2) : Generator F (symbol L)
  | A1 (L : List F) (h : 3 ≤ L.length) : Generator F (symbol (L.rotate 1) - symbol L)
  | A2 (L : List F) (h : 3 ≤ L.length) (b : F) :
      Generator F (symbol (L.map (fun x => x+b)) - symbol L)
  | A4 (L : List F) (h : 3 ≤ L.length) (m : Fˣ) :
      Generator F (symbol (L.map (fun x => (m:F)*x)) - symbol L)
  | A5 (n : ℕ) (h : 2 ≤ n) : Generator F (symbol (List.replicate (n+1) 0))
  | A6 (n : ℕ) (h : 2 ≤ n) : Generator F (symbol (1 :: List.replicate n 0))

def relations (F : Type*) [Field F] : Submodule ℚ (Free F) :=
  Submodule.span ℚ {x | Generator F x}

theorem source_le (F : Type*) [Field F] : relations F ≤ Arel F := by
  apply Submodule.span_le.mpr
  intro x hx
  change Generator F x at hx
  change x ∈ Arel F
  rw [← Submodule.Quotient.mk_eq_zero]
  change (Arel F).mkQ x = 0
  cases hx with
  | short L h => exact low _ le_rfl L h
  | A1 L _ =>
    rw [map_sub,sub_eq_zero]
    exact cyclic _ (basic_le_Arel F) _ _
  | A2 L _ b =>
    rw [map_sub,sub_eq_zero]
    exact translate _ le_rfl b _
  | A4 L h m =>
    rw [map_sub,sub_eq_zero]
    exact scale _ (basic_le_Arel F) m _ h
  | A5 n _ =>
    simpa only [readList,List.map_replicate,label] using sparse _ (basic_le_Arel F)
      (fun _ => 1) (List.replicate (n+1) none) (by simp [nz])
  | A6 n _ =>
    simpa only [readList,List.map_cons,List.map_replicate,label,Units.val_one] using sparse _ (basic_le_Arel F)
      (fun _ => 1) (some 0 :: List.replicate n none) (by simp [nz])

theorem vanishes {x : Free F} (hx : Generator F x) : (relations F).mkQ x = 0 := by
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span hx

theorem short (L : List F) (h : L.length ≤ 2) : cor (relations F) L = 0 :=
  vanishes (.short L h)

theorem rotate_one (L : List F) : cor (relations F) (L.rotate 1) = cor (relations F) L := by
  by_cases h : 3 ≤ L.length
  · have he := vanishes (Generator.A1 L h)
    rw [map_sub,sub_eq_zero] at he
    exact he
  rw [short _ (by rw [List.length_rotate]; omega),short _ (by omega)]

theorem rotate_all (L : List F) (j : ℕ) :
    cor (relations F) (L.rotate j) = cor (relations F) L := by
  induction j with
  | zero => rw [List.rotate_zero]
  | succ j ih => rw [← List.rotate_rotate,rotate_one,ih]

theorem all_none {L : List Vertex} (h : nz L = 0) :
    L = List.replicate L.length none := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    cases x with
    | some _ => simp [nz] at h
    | none =>
      have he := ih (by simpa [nz] using h)
      rw [List.length_cons,List.replicate_succ]
      exact congrArg (none :: ·) he

/-- Counting positions retains multiplicities even when e is not injective. -/
theorem sparse_shape {L : List Vertex} (h : nz L < 2) :
    L = List.replicate L.length none ∨
      ∃ i a b, L = List.replicate a none ++ some i :: List.replicate b none := by
  induction L with
  | nil => exact .inl rfl
  | cons x L ih =>
    cases x with
    | some i =>
      have h₀ : nz L = 0 := by
        have hs : nz (some i :: L) = nz L + 1 := by simp [nz]
        omega
      exact .inr ⟨i,0,L.length,congrArg (some i :: ·) (all_none h₀)⟩
    | none =>
      rcases ih (by simpa [nz] using h) with he | ⟨i,a,b,he⟩
      · left
        rw [List.length_cons,List.replicate_succ]
        exact congrArg (none :: ·) he
      · exact .inr ⟨i,a+1,b,by rw [he,List.replicate_succ,List.cons_append]⟩

theorem sparse_zero (e : ℕ → Fˣ) (L : List Vertex) (h : nz L < 2) :
    cor (relations F) (readList e L) = 0 := by
  by_cases hl : L.length ≤ 2
  · exact short _ (by simpa [readList] using hl)
  rcases sparse_shape h with he | ⟨i,a,b,he⟩
  · have h₀ := vanishes (Generator.A5 (F:=F) (L.length-1) (by omega))
    rw [show L.length - 1 + 1 = L.length by omega] at h₀
    have hw : readList e L = List.replicate L.length 0 := by
      conv_lhs => rw [he]
      simp [readList,label]
    rw [hw]
    exact h₀
  subst L
  simp only [List.length_append,List.length_replicate,List.length_cons] at hl
  have hn : 2 ≤ b+a := by omega
  have hs := vanishes (Generator.A4 (1 :: List.replicate (b+a) 0)
    (by simp; omega) (e i))
  rw [map_sub,sub_eq_zero,vanishes (.A6 _ hn)] at hs
  rw [readList,List.map_append,← rotate_all _ (List.map (label e) (List.replicate a none)).length,
    List.rotate_append_length_eq]
  simpa only [List.map_cons,List.map_replicate,label,mul_zero,mul_one,List.cons_append,
    ← List.replicate_add,cor] using hs

theorem affine_le (F : Type*) [Field F] : Arel F ≤ relations F := by
  refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · intro x hx
    change Rel F x at hx
    change x ∈ relations F
    rw [← Submodule.Quotient.mk_eq_zero]
    change (relations F).mkQ x = 0
    cases hx with
    | cyclic L j =>
      rw [map_sub,sub_eq_zero]
      exact rotate_all L j
    | scale c L h => exact vanishes (.A4 L h c)
    | sparse e L h => exact sparse_zero e L h
  · intro x hx
    change AffineRel F x at hx
    change x ∈ relations F
    rw [← Submodule.Quotient.mk_eq_zero]
    change (relations F).mkQ x = 0
    cases hx with
    | low L h => exact short L h
    | shift t L =>
      by_cases h : 3 ≤ L.length
      · exact vanishes (.A2 L h t)
      rw [map_sub,sub_eq_zero]
      exact (short _ (by rw [List.length_map]; omega)).trans (short _ (by omega)).symm

theorem relations_eq (F : Type*) [Field F] : relations F = Arel F :=
  le_antisymm (source_le F) (affine_le F)

end GoncharovCut.Presentation.SourceAffine
open GoncharovCut.Presentation.SourceAffine
#print axioms source_le
#print axioms sparse_shape
#print axioms sparse_zero
#print axioms affine_le
#print axioms relations_eq
