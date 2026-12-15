import GoncharovCutCoalgebra

/-!
# A presentation of the truncated cyclic cut over the rationals

The relations for rotation, scaling in lengths at least three, and words
with fewer than two marked positions are compatible with the projected
cut. For a larger presentation it suffices to check the extra relations
in the tensor square of the final quotient. The construction only uses
the single cut map required by GoncharovCut.Coalgebra.
-/
noncomputable section
open Finset
open scoped TensorProduct Classical
namespace GoncharovCut.Presentation
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000

abbrev Free (F : Type*) := List F →₀ ℚ

variable {F : Type*} [Field F]

def symbol (L : List F) : Free F := Finsupp.single L 1

inductive Rel (F : Type*) [Field F] : Free F → Prop where
  | cyclic (L : List F) (j : ℕ) : Rel F (symbol (L.rotate j) - symbol L)
  | scale (c : Fˣ) (L : List F) (hL : 3 ≤ L.length) :
      Rel F (symbol (L.map (fun x => (c:F) * x)) - symbol L)
  | sparse (e : ℕ → Fˣ) (L : List Vertex) (h : nz L < 2) : Rel F (symbol (readList e L))

def basic (F : Type*) [Field F] : Submodule ℚ (Free F) :=
  Submodule.span ℚ {x | Rel F x}

variable (W : Submodule ℚ (Free F))

abbrev Space := Free F ⧸ W

def cor (L : List F) : Space W := W.mkQ (symbol L)

theorem rel_zero (hb : basic F ≤ W) {x : Free F} (h : Rel F x) :
    W.mkQ x = 0 := by
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact hb (Submodule.subset_span h)

theorem cyclic (hb : basic F ≤ W) (L : List F) (j : ℕ) : cor W (L.rotate j) = cor W L := by
  apply sub_eq_zero.mp
  rw [cor,cor,← map_sub]
  exact rel_zero W hb (.cyclic L j)

theorem scale (hb : basic F ≤ W) (c : Fˣ) (L : List F) (hL : 3 ≤ L.length) :
    cor W (L.map (fun x => (c:F) * x)) = cor W L := by
  apply sub_eq_zero.mp
  rw [cor,cor,← map_sub]
  exact rel_zero W hb (.scale c L hL)

theorem sparse (hb : basic F ≤ W) (e : ℕ → Fˣ) (L : List Vertex) (hL : nz L < 2) :
    cor W (readList e L) = 0 := rel_zero W hb (.sparse e L hL)

def first (L : List F) (j a : ℕ) := (L.rotate j).take (a+1)

def second (L : List F) (j a : ℕ) := (L.rotate j).take 1 ++ (L.rotate j).drop (a+1)

def term (L : List F) (j a : ℕ) : Space W ⊗[ℚ] Space W :=
  cor W (first L j a) ⊗ₜ[ℚ] cor W (second L j a) -
    cor W (second L j a) ⊗ₜ[ℚ] cor W (first L j a)

def cut (L : List F) : Space W ⊗[ℚ] Space W :=
  ∑ j ∈ range L.length, ∑ a ∈ Icc 2 (L.length-3), term W L j a

def cutLinear : Free F →ₗ[ℚ] Space W ⊗[ℚ] Space W :=
  Finsupp.linearCombination ℚ (cut W)

omit [Field F] in
@[simp] theorem cut_symbol (L : List F) : cutLinear W (symbol L) = cut W L := by
  rw [cutLinear,symbol,Finsupp.linearCombination_single,one_smul]

omit [Field F] in
theorem cut_rotate_one (L : List F) : cut W (L.rotate 1) = cut W L := by
  let h : ℕ → Space W ⊗[ℚ] Space W := fun j =>
    ∑ a ∈ Icc 2 (L.length-3), term W L j a
  have h0 : h L.length = h 0 := by
    simp only [h,term,first,second,List.rotate_length,List.rotate_zero]
  have he : (∑ j ∈ range L.length, h (j+1)) = ∑ j ∈ range L.length, h j := by
    refine add_right_cancel (b := h 0) ?_
    calc
      _ = ∑ j ∈ range (L.length+1), h j := (sum_range_succ' _ _).symm
      _ = _ := by rw [sum_range_succ,h0]
  simpa only [cut,h,term,first,second,List.length_rotate,List.rotate_rotate,Nat.add_comm 1] using he

omit [Field F] in
theorem cut_rotate (L : List F) (j : ℕ) : cut W (L.rotate j) = cut W L := by
  induction j with
  | zero => rw [List.rotate_zero]
  | succ j ih => rw [← List.rotate_rotate,cut_rotate_one,ih]

omit [Field F] in
theorem first_map {A : Type*} (f : A → F) (L : List A) (j a : ℕ) :
    first (L.map f) j a = ((L.rotate j).take (a+1)).map f := by
  rw [first,List.map_take,List.map_rotate]

omit [Field F] in
theorem second_map {A : Type*} (f : A → F) (L : List A) (j a : ℕ) :
    second (L.map f) j a = ((L.rotate j).take 1 ++ (L.rotate j).drop (a+1)).map f := by
  rw [second,List.map_append,List.map_take,List.map_drop,List.map_rotate]

/-- Both children of each retained cut have length at least three. -/
theorem cut_scale (hb : basic F ≤ W) (c : Fˣ) (L : List F) :
    cut W (L.map (fun x => (c:F) * x)) = cut W L := by
  rw [cut,cut,List.length_map]
  refine sum_congr rfl fun j _ => sum_congr rfl fun a ha => ?_
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp ha
  have hl : 3 ≤ ((L.rotate j).take (a+1)).length := by
    rw [List.length_take,List.length_rotate]
    omega
  have hr : 3 ≤ ((L.rotate j).take 1 ++ (L.rotate j).drop (a+1)).length := by
    rw [List.length_append,List.length_take,List.length_drop,List.length_rotate]
    omega
  rw [term,first_map,second_map,scale W hb c _ hl,scale W hb c _ hr]
  rfl

theorem cut_read (e : ℕ → Fˣ) (L : List Vertex) :
    cut W (readList e L) =
      ∑ j ∈ range L.length, ∑ a ∈ Icc 2 (L.length-3),
        (cor W (readList e (left L j a)) ⊗ₜ[ℚ] cor W (readList e (right L j a)) -
         cor W (readList e (right L j a)) ⊗ₜ[ℚ] cor W (readList e (left L j a))) := by
  simp only [cut,readList,List.length_map,term,first_map,second_map,left,right]

theorem cut_sparse (hb : basic F ≤ W) (e : ℕ → Fˣ) (L : List Vertex) (hL : nz L < 2) :
    cut W (readList e L) = 0 := by
  rw [cut_read]
  refine sum_eq_zero fun j _ => sum_eq_zero fun a _ => ?_
  have ht := nz_total L j a
  by_cases hl : nz (left L j a) < 2
  · rw [sparse W hb e _ hl,TensorProduct.zero_tmul,TensorProduct.tmul_zero,sub_self]
  · have hr : nz (right L j a) < 2 := by omega
    rw [sparse W hb e _ hr,TensorProduct.tmul_zero,TensorProduct.zero_tmul,sub_self]

theorem basic_le_ker (hb : basic F ≤ W) : basic F ≤ LinearMap.ker (cutLinear W) := by
  apply Submodule.span_le.mpr
  intro x hx
  change cutLinear W x = 0
  change Rel F x at hx
  cases hx with
  | cyclic L j => rw [map_sub,cut_symbol,cut_symbol,cut_rotate,sub_self]
  | scale c L hL => rw [map_sub,cut_symbol,cut_symbol,cut_scale W hb,sub_self]
  | sparse e L hL => rw [cut_symbol,cut_sparse W hb e L hL]

def Compatible := W ≤ LinearMap.ker (cutLinear W)

def descend (hc : Compatible W) : Space W →ₗ[ℚ] Space W ⊗[ℚ] Space W :=
  W.liftQ (cutLinear W) hc

omit [Field F] in
@[simp] theorem descend_cor (hc : Compatible W) (L : List F) :
    descend W hc (cor W L) = cut W L := by
  rw [descend,cor,Submodule.mkQ_apply,Submodule.liftQ_apply,cut_symbol]

def coalgebra (hb : basic F ≤ W) (hc : Compatible W) : Coalgebra F (Space W) where
  cor := cor W
  d := descend W hc
  cyclic := cyclic W hb
  scale := scale W hb
  sparse := sparse W hb
  split e L := (descend_cor W hc _).trans (cut_read W e L)

def basicCoalgebra (F : Type*) [Field F] : Coalgebra F (Space (basic F)) :=
  coalgebra (basic F) le_rfl (basic_le_ker (basic F) le_rfl)

/-- Adding relations only requires checking their projected cuts. -/
theorem compatible_extra (U : Submodule ℚ (Free F)) :
    Compatible (basic F ⊔ U) ↔ U ≤ LinearMap.ker (cutLinear (basic F ⊔ U)) :=
  ⟨fun h => le_sup_right.trans h,fun h => sup_le (basic_le_ker _ le_sup_left) h⟩

def ofExtra (U : Submodule ℚ (Free F))
    (h : U ≤ LinearMap.ker (cutLinear (basic F ⊔ U))) :
    Coalgebra F (Space (basic F ⊔ U)) :=
  coalgebra _ le_sup_left ((compatible_extra U).mpr h)

/-- A family of additional relations need only be checked one generator at a time. -/
theorem compatible_generators (S : Set (Free F)) :
    Compatible (basic F ⊔ Submodule.span ℚ S) ↔
      ∀ x ∈ S, cutLinear (basic F ⊔ Submodule.span ℚ S) x = 0 := by
  rw [compatible_extra,Submodule.span_le]
  rfl

def ofGenerators (S : Set (Free F))
    (h : ∀ x ∈ S, cutLinear (basic F ⊔ Submodule.span ℚ S) x = 0) :
    Coalgebra F (Space (basic F ⊔ Submodule.span ℚ S)) :=
  coalgebra _ le_sup_left ((compatible_generators S).mpr h)

theorem coalgebra_split (hb : basic F ≤ W) (hc : Compatible W) (L : List F) :
    (coalgebra W hb hc).d ((coalgebra W hb hc).cor L) = cut W L :=
  descend_cor W hc L

theorem coalgebra_poly (hb : basic F ≤ W) (hc : Compatible W) (n : ℕ) (x : F) :
    (coalgebra W hb hc).poly n x = -cor W (1 :: (List.replicate (n-1) 0 ++ [x])) := rfl

section Descent
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
omit [Field F]

theorem free_ext {A B : Free F →ₗ[ℚ] V} (h : ∀ L, A (symbol L) = B (symbol L)) : A = B := by
  apply Finsupp.lhom_ext
  intro L q
  have he : Finsupp.single L q = q • symbol L := by simp [symbol]
  rw [he,map_smul,map_smul,h]

theorem quotient_ext {A B : Space W →ₗ[ℚ] V} (h : ∀ L, A (cor W L) = B (cor W L)) : A = B := by
  have he : A.comp W.mkQ = B.comp W.mkQ := free_ext h
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := W.mkQ_surjective x
  exact LinearMap.congr_fun he y

/-- A raw list test descends precisely when it annihilates the relations. -/
theorem descends_iff (g : List F → V) :
    (∃! A : Space W →ₗ[ℚ] V, ∀ L, A (cor W L) = g L) ↔
      W ≤ LinearMap.ker (Finsupp.linearCombination ℚ g) := by
  have hg (L : List F) : Finsupp.linearCombination ℚ g (symbol L) = g L := by
    rw [symbol,Finsupp.linearCombination_single,one_smul]
  constructor
  · rintro ⟨A,hA,_⟩
    have he : Finsupp.linearCombination ℚ g = A.comp W.mkQ :=
      free_ext fun L => (hg L).trans (hA L).symm
    intro x hx
    have hx' : W.mkQ x = 0 := by
      rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      exact hx
    rw [LinearMap.mem_ker,he,LinearMap.comp_apply,hx',map_zero]
  · intro h
    let A := W.liftQ (Finsupp.linearCombination ℚ g) h
    have hA (L : List F) : A (cor W L) = g L := by
      rw [show A = W.liftQ (Finsupp.linearCombination ℚ g) h from rfl,
        cor,Submodule.mkQ_apply,Submodule.liftQ_apply,hg]
    exact ⟨A,hA,fun _ hB => quotient_ext W fun L => (hB L).trans (hA L).symm⟩

/-- Compatibility is both necessary and sufficient for a linear cut
with the stated formula on every word. -/
theorem compatible_iff_unique :
    Compatible W ↔
    ∃! d : Space W →ₗ[ℚ] Space W ⊗[ℚ] Space W, ∀ L, d (cor W L) = cut W L :=
  (descends_iff W (cut W)).symm

end Descent

end GoncharovCut.Presentation
#print axioms GoncharovCut.Presentation.cut_rotate
#print axioms GoncharovCut.Presentation.cut_scale
#print axioms GoncharovCut.Presentation.cut_sparse
#print axioms GoncharovCut.Presentation.basic_le_ker
#print axioms GoncharovCut.Presentation.descend_cor
#print axioms GoncharovCut.Presentation.basicCoalgebra
#print axioms GoncharovCut.Presentation.ofExtra

#print axioms GoncharovCut.Presentation.compatible_extra
#print axioms GoncharovCut.Presentation.ofGenerators
#print axioms GoncharovCut.Presentation.coalgebra_split
#print axioms GoncharovCut.Presentation.coalgebra_poly
#print axioms GoncharovCut.Presentation.descends_iff
#print axioms GoncharovCut.Presentation.compatible_iff_unique
