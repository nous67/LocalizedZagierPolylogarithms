import ZagierPublishedNormalization

/-!
# Independence of archimedean representatives for the regulator volume

A chart lists one embedding for each contributing infinite place, in
any order and with either choice in every nonreal pair. At even weight
all discarded real coordinates are forced to vanish. Changing the list
changes coordinates by signs and a permutation. Absolute determinants
and covolumes of the actual integral images therefore agree, including
when the list is empty.
-/
noncomputable section
open scoped Classical TensorProduct ComplexConjugate
open Module NumberField PeriodCriterion ZagierIntegral
namespace BBDR.Published
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 410000
set_option synthInstance.maxSize 950
set_option maxRecDepth 3900


variable (F : Type) [Field F] (i : ℕ) (ι : Type)

/-- A list of representatives indexed by any type in bijection with
the retained places. The map to embeddings is part of the data. -/
structure Chart where
  place : ι ≃ Place F (i+2)
  embedding : ι → F →+* ℂ
  represents : ∀ j, InfinitePlace.mk (embedding j) = (place j).val

namespace Chart
variable {F i ι}

def standard (F : Type) [Field F] (i : ℕ) : Chart F i (Place F (i+2)) where
  place := Equiv.refl _
  embedding j := j.val.embedding
  represents _ := InfinitePlace.mk_embedding _

variable (c : Chart F i ι)

/-- The sign converts Lean's chosen representative to the one in the list. -/
def sign (j : ι) : ℝ :=
  if (c.place j).val.embedding = c.embedding j then 1 else (-1:ℝ)^((i+2)+1)

theorem sign_abs (j : ι) : |c.sign j| = 1 := by
  unfold sign
  split <;> simp [abs_pow]

theorem sign_sq (j : ι) : c.sign j * c.sign j = 1 := by
  rw [← sq,← sq_abs,c.sign_abs,one_pow]

theorem sign_of_odd (h : Odd (i+2)) (j : ι) : c.sign j = 1 := by
  simp [sign,pow_succ,h.neg_one_pow]

theorem discarded_zero (x : target F i) (h : Even (i+2)) (σ : F →+* ℂ)
    (hs : ComplexEmbedding.IsReal σ) : x.val σ = 0 := by
  have he := decode_parity F i x σ
  rw [ComplexEmbedding.isReal_iff.mp hs,pow_succ,h.neg_one_pow] at he
  have hz : decode F i x.val σ = 0 := by linarith
  have h' := congrFun (encode_decode F i x) σ
  change writeAxis (i+2) (decode F i x.val σ) = x.val σ at h'
  rwa [hz,map_zero,eq_comm] at h'

theorem entry (x : target F i) (j : ι) :
    component (i+2) (x.val (c.embedding j)) =
      c.sign j * coordinates F i x (c.place j) := by
  rw [coordinates_apply,← readAxis_apply,← readAxis_apply]
  unfold sign
  split
  · rename_i h
    rw [h,one_mul]
  · rename_i h
    have he := InfinitePlace.embedding_mk_eq (c.embedding j)
    rw [c.represents] at he
    rw [he.resolve_left h,x.property.2,read_conj,← mul_assoc]
    have e : (-1:ℝ)^((i+2)+1) * (-1:ℝ)^((i+2)+1) = 1 := by
      rw [← sq,← sq_abs,abs_pow]
      simp
    rw [e,one_mul]

variable [NumberField F] [Fintype ι]

def changeChart : Reg F i ≃L[ℝ] (ι → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x j => c.sign j * x (c.place j)
    invFun := fun y j => c.sign (c.place.symm j) * y (c.place.symm j)
    left_inv := by
      intro x
      funext j
      simp only [← mul_assoc,c.sign_sq,one_mul,Equiv.apply_symm_apply]
    right_inv := by
      intro y
      funext j
      simp only [Equiv.symm_apply_apply,← mul_assoc,c.sign_sq,one_mul]
    map_add' := by intro x y; funext j; exact mul_add _ _ _
    map_smul' := by intro a x; funext j; exact mul_left_comm _ _ _ }

def chart : ↥(target F i) ≃ₗ[ℝ] (ι → ℝ) :=
  (coordinates F i).trans c.changeChart.toLinearEquiv

omit [Fintype ι] in
theorem chart_apply (x : target F i) (j : ι) :
    c.chart x j = component (i+2) (x.val (c.embedding j)) := by
  rw [chart,LinearEquiv.trans_apply,c.entry]
  rfl

omit [Fintype ι] in
theorem chart_symm (v : ι → ℝ) (j : ι) :
    component (i+2) ((c.chart.symm v).val (c.embedding j)) = v j := by
  rw [← c.chart_apply,LinearEquiv.apply_symm_apply]

theorem abs_det [DecidableEq ι] (x : Place F (i+2) → Reg F i) :
    |(Matrix.of fun j k => c.changeChart (x (c.place j)) k).det| =
      |(Matrix.of x).det| := by
  change |(Matrix.of fun j k =>
    c.sign k * ((Matrix.of x).submatrix c.place c.place) j k).det| = _
  rw [Matrix.det_mul_row,abs_mul,Finset.abs_prod,Matrix.det_submatrix_equiv_self]
  simp [sign_abs]

theorem abs_det_entries [DecidableEq ι] (x : Place F (i+2) → target F i) :
    |(Matrix.of fun j k => component (i+2) ((x (c.place j)).val (c.embedding k))).det| =
      |(basis F i).det (fun j => coordinates F i (x j))| := by
  simp_rw [← c.chart_apply]
  rw [Pi.basisFun_det_apply]
  exact c.abs_det (fun j => coordinates F i (x j))

/-- The image lattice if the regulator is read in this chart. -/
def move (L : Submodule ℤ (Reg F i)) : Submodule ℤ (ι → ℝ) :=
  ZLattice.comap ℝ L c.changeChart.symm.toLinearMap

theorem mem_move (L : Submodule ℤ (Reg F i)) (x : ι → ℝ) :
    x ∈ c.move L ↔ c.changeChart.symm x ∈ L := Iff.rfl

theorem recover (L : Submodule ℤ (Reg F i)) :
    ZLattice.comap ℝ (c.move L) c.changeChart.toLinearMap = L := by
  apply SetLike.ext
  intro x
  change c.changeChart.symm (c.changeChart x) ∈ L ↔ x ∈ L
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem move_volume (L : Submodule ℤ (Reg F i))
    [DiscreteTopology L] [IsZLattice ℝ L] :
    ZLattice.covolume (c.move L) = ZLattice.covolume L := by
  let b := IsZLattice.basis L
  letI : DiscreteTopology (c.move L) := by unfold move; infer_instance
  letI : IsZLattice ℝ (c.move L) := by unfold move; infer_instance
  let a : Basis ι ℤ (c.move L) := (b.reindex c.place.symm).ofZLatticeComap ℝ L c.changeChart.symm.toLinearEquiv
  rw [ZLattice.covolume_eq_det (c.move L) a,ZLattice.covolume_eq_det _ b]
  have he : ((↑) ∘ a : ι → ι → ℝ) = fun j => c.changeChart (b (c.place j)) := by
    funext j
    have ha := Basis.ofZLatticeComap_apply ℝ L c.changeChart.symm.toLinearEquiv
      (b.reindex c.place.symm) j
    rw [Basis.reindex_apply] at ha
    exact ha
  rw [he]
  exact c.abs_det (fun j => (b j).val)

variable {A : Type} [AddCommGroup A] (r : A →+ target F i)

def image : Submodule ℤ (ι → ℝ) :=
  LinearMap.range (c.chart.toAddMonoidHom.comp r).toIntLinearMap

theorem image_eq : c.image r = c.move (integralImage F i r) := by
  apply SetLike.ext
  intro x
  rw [mem_move]
  constructor
  · rintro ⟨a,rfl⟩
    refine ⟨a,?_⟩
    exact (c.changeChart.symm_apply_apply (coordinates F i (r a))).symm
  · rintro ⟨a,ha⟩
    refine ⟨a,?_⟩
    exact c.changeChart.eq_symm_apply.mp ha

theorem image_volume [DiscreteTopology (integralImage F i r)]
    [IsZLattice ℝ (integralImage F i r)] :
    ZLattice.covolume (c.image r) = ZLattice.covolume (integralImage F i r) := by
  rw [image_eq,c.move_volume]

theorem empty_volume [IsEmpty ι] [DiscreteTopology (c.image r)] [IsZLattice ℝ (c.image r)] :
    ZLattice.covolume (c.image r) = 1 := by
  rw [ZLattice.covolume_eq_det _ (IsZLattice.basis (c.image r)),Matrix.det_isEmpty,abs_one]

/-- A lattice in the coordinates of the chosen list is a lattice
in the coordinates used by IntegralBorel, and conversely. -/
theorem lattice_iff :
    (∃ _ : DiscreteTopology (c.image r), IsZLattice ℝ (c.image r)) ↔
    (∃ _ : DiscreteTopology (integralImage F i r), IsZLattice ℝ (integralImage F i r)) := by
  rw [image_eq]
  constructor
  · rintro ⟨hd,hL⟩
    letI := hd
    letI := hL
    rw [← c.recover (integralImage F i r)]
    exact ⟨inferInstance,inferInstance⟩
  · rintro ⟨hd,hL⟩
    letI := hd
    letI := hL
    unfold move
    exact ⟨inferInstance,inferInstance⟩

/-- Replacing the image by its coordinates in the given chart changes
neither the lattice hypothesis nor the value in equation (2.4). -/
theorem integralBorel_iff :
    IntegralBorel F i r ↔
      Module.rank ℚ (ℚ ⊗[ℤ] A) = ↑(Fintype.card ι) ∧
      ∃ _ : DiscreteTopology (c.image r), IsZLattice ℝ (c.image r) ∧
      ∃ q : ℚ, q ≠ 0 ∧
        dedekindZeta F (↑(i+2:ℕ)) * (Real.sqrt |(NumberField.discr F : ℝ)| : ℂ) =
          (((q:ℝ) * Real.pi ^ ((i+2) * (finrank ℚ F - Fintype.card ι)) *
            ZLattice.covolume (c.image r) : ℝ) : ℂ) := by
  have hc : Fintype.card ι = count F i := (Fintype.card_congr c.place).trans (count_eq F i).symm
  rw [hc,IntegralBorel]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨hd,hL,q,hq,he⟩
    letI := hd
    letI := hL
    obtain ⟨hd',hL'⟩ := (c.lattice_iff r).mpr ⟨hd,hL⟩
    exact ⟨hd',hL',q,hq,by rw [c.image_volume]; exact he⟩
  · rintro ⟨hd,hL,q,hq,he⟩
    obtain ⟨hd',hL'⟩ := (c.lattice_iff r).mp ⟨hd,hL⟩
    letI := hd'
    letI := hL'
    exact ⟨hd',hL',q,hq,by rw [c.image_volume] at he; exact he⟩

/-- Reorder the retained places arbitrarily and conjugate any subset
of the selected complex representatives. -/
def ofChoices (e : ι ≃ Place F (i+2)) (flip : ι → Prop) : Chart F i ι where
  place := e
  embedding j := if flip j then ComplexEmbedding.conjugate (e j).val.embedding
    else (e j).val.embedding
  represents j := by
    split <;> simp

omit [Fintype ι] in
theorem choices_entry (e : ι ≃ Place F (i+2)) (flip : ι → Prop)
    (x : target F i) (j : ι) :
    (ofChoices e flip).chart x j =
      (if flip j then (-1:ℝ)^((i+2)+1) else 1) * coordinates F i x (e j) := by
  rw [chart_apply,coordinates_apply,← readAxis_apply,← readAxis_apply]
  by_cases h : flip j
  · simp only [ofChoices,if_pos h,x.property.2,read_conj]
  · simp only [ofChoices,if_neg h,one_mul]

/-- The order of the classes can be chosen independently of the
order of the embeddings. Only the determinant sign can change. -/
theorem abs_det_reordered [DecidableEq ι] (order : ι ≃ Place F (i+2))
    (x : Place F (i+2) → target F i) :
    |(Matrix.of fun j k => component (i+2) ((x (order j)).val (c.embedding k))).det| =
      |(basis F i).det (fun j => coordinates F i (x j))| := by
  let M : Matrix ι ι ℝ := Matrix.of fun j k =>
    component (i+2) ((x (c.place j)).val (c.embedding k))
  have he : (Matrix.of fun j k => component (i+2) ((x (order j)).val (c.embedding k))) =
      M.submatrix (order.trans c.place.symm) (Equiv.refl ι) := by
    ext j k
    simp [M]
  rw [he,Matrix.abs_det_submatrix_equiv_equiv]
  exact c.abs_det_entries x

theorem image_volume_eq {κ : Type} [Fintype κ] (d : Chart F i κ)
    [hd : DiscreteTopology (c.image r)] [hL : IsZLattice ℝ (c.image r)] :
    ZLattice.covolume (c.image r) = ZLattice.covolume (d.image r) := by
  obtain ⟨hd',hL'⟩ := (c.lattice_iff r).mp ⟨hd,hL⟩
  letI := hd'
  letI := hL'
  rw [c.image_volume,d.image_volume]

end Chart
end BBDR.Published
#print axioms BBDR.Published.Chart.entry
#print axioms BBDR.Published.Chart.discarded_zero
#print axioms BBDR.Published.Chart.sign_of_odd
#print axioms BBDR.Published.Chart.chart_apply
#print axioms BBDR.Published.Chart.chart_symm
#print axioms BBDR.Published.Chart.abs_det_entries
#print axioms BBDR.Published.Chart.image_eq
#print axioms BBDR.Published.Chart.move_volume
#print axioms BBDR.Published.Chart.image_volume
#print axioms BBDR.Published.Chart.empty_volume
#print axioms BBDR.Published.Chart.lattice_iff
#print axioms BBDR.Published.Chart.integralBorel_iff
#print axioms BBDR.Published.Chart.choices_entry
#print axioms BBDR.Published.Chart.abs_det_reordered
#print axioms BBDR.Published.Chart.image_volume_eq
