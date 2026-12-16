import WindowCycles
import SourceZagier

/-! Simultaneous version of the main project's one-weight localized
representatives. This is the midpoint-window consequence of Theorem
10.3. It makes no assertion about a moving prime or height cutoff. -/
open NumberField Module PeriodCriterion ZagierIntegral ZagierReference
open BBDR BBDR.Published
open scoped Classical TensorProduct
noncomputable section
namespace ArithmeticLocalization.Local
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 430000
set_option synthInstance.maxSize 950
set_option maxRecDepth 4400

variable (F : Type) [Field F] [NumberField F]

/-- Pass from the stated comparison on quotient classes to the original
integral cycles. All choices of basis stay in one weight. -/
def comparison (j : ℕ) {E : Type} [AddCommGroup E] [Module ℚ E] (r : E →ₗ[ℚ] Reg F j)
    (hr : BorelLaw F j r) (g : Quot F j →+ E) (hg : RegulatorFormula F j r g) :
    Comparison F (globalValues F) j where
  K := E
  k := hr.choose
  r := (Zagier.Diagram.extend F j ((citedInput F j r hr g hg).diagram F j)).choose
  ψ := g.comp (mk F j)
  reg z := by
    let T := (citedInput F j r hr g hg).diagram F j
    refine ((Zagier.Diagram.extend F j T).choose_spec (g (mk F j z))).trans ?_
    change project F j (extendPlaces F j (r (g (mk F j z)))) = _
    rw [project_extend,hg]

abbrev CommonZ (i : ℕ) (η : ℝ) := ↥(Common F (globalValues F) i η)

variable {F} {i : ℕ} {η : ℝ}

def nativeAt (z : CommonZ F i η) (j : Wt i) : NativeCycle F standard j.val :=
  cycleEquiv F standard j.val (atWeight j z)

theorem same_sum (z : CommonZ F i η) (j : Wt i) : (nativeAt z j).val = z.val.val := rfl

variable (K : ℕ → Type) [∀ n, AddCommGroup (K n)] [∀ n, Module ℚ (K n)]
    (ρ : ∀ j, K (j+2) →ₗ[ℚ] target F j)
    (ψ : ∀ j, NativeQuot F standard j →+ K (j+2))
    (hb : ∀ j, Published.Borel F j (ρ j))
    (hg : ∀ j, Published.Diagram F standard j (ρ j) (ψ j))

def imageAt (z : CommonZ F i η) (j : Wt i) : K (j.val+2) :=
  ψ j.val (nativeMk F standard j.val (nativeAt z j))

include hb hg in
/-- Every target tuple has one common integral representative after
multiplication by a single positive integer. -/
theorem integral_tuple (hη : 0 < η) (x : ∀ j : Wt i, K (j.val+2)) :
    ∃ (n : ℤ) (z : CommonZ F i η), 0 < n ∧
      (∀ a ∈ z.val.val.support, region F η a.val) ∧
      ∀ j, imageAt K ψ z j = n • x j := by
  let R : Comparisons F (globalValues F) i := fun j =>
    comparison F j.val (selected F j.val (ρ j.val)) (borelLaw F j.val (ρ j.val) (hb j.val))
      (transport F standard j.val (ψ j.val))
      ((diagram_iff F standard j.val (ρ j.val) (ψ j.val)).mp (hg j.val))
  obtain ⟨n,z,hn,h⟩ := common_multiple R hη (global_agrees F i η) x
  exact ⟨n,z,hn,support z,fun j => congrFun h j⟩

include hb hg in
/-- The common rational sum is q times the finitely supported integral
sum z. The same q and z serve for every weight j+2. -/
theorem representative (hη : 0 < η) (x : ∀ j : Wt i, K (j.val+2)) :
    ∃ (q : ℚ) (z : CommonZ F i η), 0 < q ∧
      (∀ a ∈ z.val.val.support, region F η a.val) ∧
      ∀ j, q • imageAt K ψ z j = x j := by
  obtain ⟨n,z,hn,hs,e⟩ := integral_tuple K ρ ψ hb hg hη x
  refine ⟨(n:ℚ)⁻¹,z,by positivity,hs,fun j => ?_⟩
  rw [e,← Int.cast_smul_eq_zsmul ℚ,inv_smul_smul₀ (by positivity : (n:ℚ) ≠ 0)]

end ArithmeticLocalization.Local
#print axioms ArithmeticLocalization.Local.same_sum
#print axioms ArithmeticLocalization.Local.integral_tuple
#print axioms ArithmeticLocalization.Local.representative
