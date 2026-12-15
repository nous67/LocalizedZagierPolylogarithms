import SliceResidueGenerated

/-!
# The field of rational functions inside an ambient differential field

Generate the coefficient field inside the given ambient field and restrict
the ambient derivations. The only inputs about the coordinates are their
partial derivatives. No separate field presentation is needed.
-/

noncomputable section
namespace SliceResidue
set_option maxHeartbeats 440000
set_option synthInstance.maxHeartbeats 180000

variable (k : Type*) [Field k] {J L : Type*} [Field L] [Algebra k L] (w : J → L)

abbrev coefficients : IntermediateField k L := IntermediateField.adjoin k (Set.range w)

def coord (i : J) : coefficients k w :=
  ⟨w i,IntermediateField.subset_adjoin k _ (Set.mem_range_self i)⟩

@[simp] theorem coord_val (i : J) : (coord k w i : L) = w i := rfl

theorem coord_generate :
    IntermediateField.adjoin k (Set.range (coord k w)) = ⊤ := by
  let E := IntermediateField.adjoin k (Set.range (coord k w))
  apply top_le_iff.mp
  rintro ⟨x,hx⟩ _
  refine IntermediateField.adjoin_induction k (s := Set.range w)
    (p := fun y hy => (⟨y,hy⟩ : coefficients k w) ∈ E) ?_ ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i,rfl⟩
    exact IntermediateField.subset_adjoin k (Set.range (coord k w)) (Set.mem_range_self i)
  · intro c
    exact E.algebraMap_mem c
  · exact fun _ _ _ _ ha hb => E.add_mem ha hb
  · exact fun _ _ ha => E.inv_mem ha
  · exact fun _ _ _ _ ha hb => E.mul_mem ha hb

variable {k} (δ : Derivation k L L) (hδ : ∀ j, δ (w j) ∈ coefficients k w)

include hδ in
theorem stable {x : L} (hx : x ∈ coefficients k w) : δ x ∈ coefficients k w := by
  let E := coefficients k w
  refine IntermediateField.adjoin_induction k (s := Set.range w)
    (p := fun y _ => δ y ∈ E) ?_ ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i,rfl⟩
    exact hδ i
  · intro c
    rw [δ.map_algebraMap]
    exact E.zero_mem
  · intro a b _ _ ha hb
    rw [map_add]
    exact E.add_mem ha hb
  · intro a ha hda
    rw [δ.leibniz_inv,smul_eq_mul]
    exact E.mul_mem (E.neg_mem (pow_mem (E.inv_mem ha) 2)) hda
  · intro a b ha hb hda hdb
    rw [δ.leibniz,smul_eq_mul,smul_eq_mul]
    exact E.add_mem (E.mul_mem ha hdb) (E.mul_mem hb hda)

def restrict (hδ : ∀ j, δ (w j) ∈ coefficients k w) :
    Derivation k (coefficients k w) (coefficients k w) where
  toFun x := ⟨δ x,stable w δ hδ x.property⟩
  map_add' x y := Subtype.ext (map_add δ (x:L) (y:L))
  map_smul' c x := Subtype.ext (δ.map_smul c (x:L))
  map_one_eq_zero' := Subtype.ext δ.map_one_eq_zero
  leibniz' x y := Subtype.ext (δ.leibniz (x:L) (y:L))

@[simp] theorem restrict_apply (x : coefficients k w) :
    (restrict w δ hδ x : L) = δ (x : L) := rfl

theorem restrict_coord (i : J) {a : k} (h : δ (w i) = algebraMap k L a) :
    restrict w δ hδ (coord k w i) = algebraMap k (coefficients k w) a := Subtype.ext h

theorem partial_mem (j : J) (ho : ∀ i, i ≠ j → δ (w i) = 0) (hj : δ (w j) = 1) :
    ∀ i, δ (w i) ∈ coefficients k w := by
  intro i
  by_cases h : i = j
  · rw [h,hj]
    exact one_mem _
  · rw [ho i h]
    exact zero_mem _

theorem restricted_rule [CharZero L] (j : J)
    (ho : ∀ i, i ≠ j → δ (w i) = 0) (hj : δ (w j) = 1) :
    SliceTop.ResidueRule (restrict w δ hδ) (coord k w j) :=
  generated_rule _ _ (coord_generate k w) j
    (fun i hi => Subtype.ext (ho i hi)) (Subtype.ext hj)

end SliceResidue
#print axioms SliceResidue.coord_generate
#print axioms SliceResidue.stable
#print axioms SliceResidue.restrict
#print axioms SliceResidue.restricted_rule
