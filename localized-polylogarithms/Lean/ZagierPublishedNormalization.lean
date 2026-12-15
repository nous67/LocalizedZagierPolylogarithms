import ZagierPublishedIntegral

/-!
# Borel and Beilinson normalizations

Dupont, arXiv:2109.01702v2, (7)–(8) and Theorem 1.4, uses the real
or imaginary component on ℂ/ℝ(n). BBDR use the complementary line
ℝ(n−1) and, on p. 380, identify Beilinson's regulator with half of
Borel's. We give the quotient chart explicitly and transfer the rank
and covolume input between the two regulators. No assertion relating
the two arithmetic regulators is proved here.
-/
noncomputable section
open scoped Classical TensorProduct ComplexConjugate
open Module NumberField PeriodCriterion ZagierIntegral
namespace BBDR.Published
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 410000
set_option synthInstance.maxSize 950
set_option maxRecDepth 3900


variable (n : ℕ)

/-- The subspace killed in the description by ℂ/ℝ(n). -/
def discarded : Submodule ℝ ℂ := LinearMap.ker (readAxis n)

theorem mem_discarded (hn : 1 ≤ n) (z : ℂ) :
    z ∈ discarded n ↔ ∃ x : ℝ, z = ((2:ℂ) * Real.pi * Complex.I)^n * x := by
  rw [← show OnLine (n+1) z ↔ ∃ x : ℝ, z = ((2:ℂ) * Real.pi * Complex.I)^n * x
        from onLine_iff_twist (n+1) z]
  rw [discarded,LinearMap.mem_ker]
  constructor
  · intro h
    have e := (projection_decomposition n hn z).2
    rwa [projection,LinearMap.comp_apply,h,map_zero,sub_zero] at e
  · intro h
    have he : projection n z = 0 :=
      projection_unique n hn z 0 (by simp [OnLine]) (by simpa using h)
    have he' := congrArg (readAxis n) he
    rwa [projection,LinearMap.comp_apply,read_write,map_zero] at he'

def quotientAxis : (ℂ ⧸ discarded n) ≃ₗ[ℝ] ℝ :=
  LinearMap.quotKerEquivOfSurjective (readAxis n) (fun y => ⟨writeAxis n y,read_write n y⟩)

theorem quotientAxis_mk (z : ℂ) :
    quotientAxis n (Submodule.Quotient.mk z) = readAxis n z := rfl

theorem quotientAxis_projection (z : ℂ) :
    writeAxis n (quotientAxis n (Submodule.Quotient.mk z)) = projection n z := rfl

theorem quotientAxis_conj (z : ℂ) :
    quotientAxis n (Submodule.Quotient.mk (conj z)) =
      (-1:ℝ)^(n+1) * quotientAxis n (Submodule.Quotient.mk z) := read_conj n z

variable (F : Type) [Field F] [NumberField F] (i : ℕ)
    {A : Type} [AddCommGroup A] (b r : A →+ target F i)

/-- If b is twice r, the image lattice of b consists of r-values on
doubled integral classes. The rational images therefore contain the
same full lattice, and no change of Haar measure is needed. -/
theorem borel_to_beilinson (hb : IntegralBorel F i b)
    (hr : ∀ x, b x = (2:ℕ) • r x) :
    Borel F i (rationalRegulator F i r) := by
  obtain ⟨h,h',L,hd,hL,hbL,q,hq⟩ := integral_borel F i b hb
  refine ⟨h,h',L,hd,hL,?_,q,hq⟩
  intro v
  obtain ⟨y,hy⟩ := hbL v
  refine ⟨(2:ℕ) • y,?_⟩
  rw [map_nsmul,← hy]
  change (2:ℕ) • coordinates F i (ZagierLocalization.period r y) =
    coordinates F i (ZagierLocalization.period b y)
  rw [← map_nsmul]
  apply congrArg (coordinates F i)
  clear hy
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,smul_zero]
  | tmul a x =>
    rw [ZagierLocalization.period_tmul,ZagierLocalization.period_tmul,hr,smul_comm]
  | add x y hx hy => rw [map_add,map_add,smul_add,hx,hy]

/-- On the same basis the exact change of determinant is 2 to the
number of retained places. This includes the empty determinant. -/
theorem determinant_double (v : Place F (i+2) → Reg F i) :
    (basis F i).det (fun j => (2:ℝ) • v j) = 2^(count F i) * (basis F i).det v := by
  rw [count_eq]
  simpa only [Finset.prod_const,Finset.card_univ,smul_eq_mul] using
    (basis F i).det.toMultilinearMap.map_smul_univ (fun _ => (2:ℝ)) v

variable (P : Family) (K : ℕ → Type) [∀ n, AddCommGroup (K n)]
    (β ρ : ∀ j, K (j+2) →+ target F j)

/-- Borel's formula on β and the cycle comparison on ρ suffice
when β is twice ρ, as in the normalization on p. 380 of BBDR. -/
theorem conjecture_via_borel
    (hb : ∀ j, IntegralBorel F j (β j))
    (hr : ∀ j x, β j x = (2:ℕ) • ρ j x)
    (hg : ∀ j, ComparisonExists F P j (rationalRegulator F j (ρ j))) :
    ∀ j, Conjecture F P j (rationalRegulator F j (ρ j)) :=
  conjecture_all_weights F P (fun n => ℚ ⊗[ℤ] K n)
    (fun j => rationalRegulator F j (ρ j))
    (fun j => borel_to_beilinson F j (β j) (ρ j) (hb j) (hr j)) hg

end BBDR.Published
#print axioms BBDR.Published.mem_discarded
#print axioms BBDR.Published.quotientAxis_mk
#print axioms BBDR.Published.quotientAxis_projection
#print axioms BBDR.Published.quotientAxis_conj
#print axioms BBDR.Published.borel_to_beilinson
#print axioms BBDR.Published.determinant_double
#print axioms BBDR.Published.conjecture_via_borel
