import WindowPublished

/-!
A finite choice of test cycles works for all tuples. The set of
arguments is fixed before the tuple and its denominator are chosen.
-/
open NumberField Module PeriodCriterion ZagierIntegral BBDR.Published
open scoped Classical TensorProduct
noncomputable section
namespace ArithmeticLocalization.Local
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 430000
set_option synthInstance.maxSize 950
set_option maxRecDepth 4400

section FiniteSupport
variable {A S E : Type} [AddCommGroup S] [AddCommGroup E] [Module ℚ E] [Module.Finite ℚ E]

/-- Restrict to cycles supported in the union of the supports of
representatives of finitely many basis vectors, then clear denominators
*inside* that subgroup. -/
theorem finite_support (f : S →+ E) (u : S →+ (A →₀ ℤ))
    (surj : ∀ x, ∃ (q : ℚ) (z : S), q • f z = x) :
    ∃ B : Finset A, ∀ x, ∃ (q : ℚ) (z : S), 0 < q ∧ (u z).support ⊆ B ∧ q • f z = x := by
  let b := Module.finBasis ℚ E
  choose q z hz using fun j => surj (b j)
  let B := Finset.univ.biUnion fun j => (u (z j)).support
  let U := (Finsupp.supported ℤ ℤ (B : Set A)).toAddSubgroup.comap u
  let g := f.comp U.subtype
  let L := g.toIntLinearMap.liftBaseChange ℚ
  have hL : Function.Surjective L := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have hj : z j ∈ U := (Finsupp.mem_supported ℤ (u (z j))).mpr
      (Finset.subset_biUnion_of_mem (fun k => (u (z k)).support) (Finset.mem_univ j))
    exact ⟨(q j) ⊗ₜ[ℤ] (⟨z j,hj⟩ : U),hz j⟩
  refine ⟨B,fun x => ?_⟩
  obtain ⟨v,hv⟩ := hL x
  obtain ⟨n,y,hn,hy⟩ := ZagierLocalization.clear v
  have e := congrArg L hy
  rw [map_zsmul,hv] at e
  change n • x = (1:ℚ) • g y at e
  rw [one_smul] at e
  have e' : g (n • y) = (n^2) • x := by rw [map_zsmul,← e,pow_two,mul_smul]
  have hn' : (0:ℚ) < ((n^2:ℤ) : ℚ) := by exact_mod_cast sq_pos_of_ne_zero hn
  refine ⟨((n^2:ℤ):ℚ)⁻¹,(n • y).val,inv_pos.mpr hn',
    (Finsupp.mem_supported ℤ _).mp (n • y).property,?_⟩
  change _ • g (n • y) = x
  rw [e',← Int.cast_smul_eq_zsmul ℚ,inv_smul_smul₀ hn'.ne']

end FiniteSupport

variable {F : Type} [Field F] [NumberField F] {i : ℕ} {η : ℝ}
    (K : ℕ → Type) [∀ n, AddCommGroup (K n)] [∀ n, Module ℚ (K n)]
    (ρ : ∀ j, K (j+2) →ₗ[ℚ] target F j)
    (ψ : ∀ j, NativeQuot F standard j →+ K (j+2))
    (hb : ∀ j, BBDR.Published.Borel F j (ρ j))
    (hg : ∀ j, BBDR.Published.Diagram F standard j (ρ j) (ψ j))

def allImages (i : ℕ) (η : ℝ) : CommonZ F i η →+ (∀ j : Wt i, K (j.val+2)) where
  toFun z j := imageAt K ψ z j
  map_zero' := by funext j; simp [imageAt,nativeAt]
  map_add' u v := by funext j; simp [imageAt,nativeAt]

include hb hg in
theorem fixed_support (i : ℕ) (hη : 0 < η) :
    ∃ B : Finset (Args F), (∀ a ∈ B, region F η a.val) ∧
      ∀ x : ∀ j : Wt i, K (j.val+2), ∃ (q : ℚ) (z : CommonZ F i η),
        0 < q ∧ z.val.val.support ⊆ B ∧ ∀ j, q • imageAt K ψ z j = x j := by
  letI : ∀ j : Wt i, Module.Finite ℚ (K (j.val+2)) := fun j =>
    Module.Finite.of_basis (borelLaw F j.val (ρ j.val) (hb j.val)).choose
  let u : CommonZ F i η →+ FormalZ F :=
    (Window F η).toAddSubgroup.subtype.comp (Common F (globalValues F) i η).subtype
  have hs : ∀ x, ∃ (q : ℚ) (z : CommonZ F i η), q • allImages K ψ i η z = x := by
    intro x
    obtain ⟨q,z,_,_,e⟩ := representative K ρ ψ hb hg hη x
    exact ⟨q,z,funext e⟩
  obtain ⟨B,hB⟩ := finite_support _ u hs
  refine ⟨B.filter (fun a => region F η a.val),fun a ha => (Finset.mem_filter.mp ha).2,fun x => ?_⟩
  obtain ⟨q,z,hq,hz,e⟩ := hB x
  exact ⟨q,z,hq,fun a ha => Finset.mem_filter.mpr ⟨hz ha,support z a ha⟩,fun j => congrFun e j⟩

end ArithmeticLocalization.Local
#print axioms ArithmeticLocalization.Local.finite_support
#print axioms ArithmeticLocalization.Local.fixed_support
