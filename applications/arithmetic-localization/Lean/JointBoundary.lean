import JointSeparation

/-! Collect the individual boundary tests on the same input. -/
open NumberField Module PeriodCriterion DirectSymbol Goncharov ZagierIntegral
open scoped Classical
noncomputable section
namespace ArithmeticLocalization.Local
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 3600

variable {F : Type} [Field F] [NumberField F] {i : ℕ} {η : ℝ}
variable {V : Type} [AddCommGroup V] [Module ℝ V]

theorem Positive.mono {m n : ℕ} {f : Points F η → V} (h : Positive i m f)
    (hle : m ≤ n) : Positive i n f := by
  induction h with
  | zero => exact .zero
  | add _ _ ha hb => exact ha.add hb
  | term j r hr hd M hM => exact .term j r hr (hd.trans hle) M hM

abbrev Wt (i : ℕ) := Fin (i+1)
abbrev Boundaries (F : Type) [Field F] (v : Values F) (i : ℕ) :=
  ∀ j : Wt i, D F v j.val
abbrev Forms (F : Type) [Field F] (i : ℕ) :=
  ∀ j : Wt i, Dual ℝ (Reg F j.val)

def entries (L : Forms F i) : PeriodCriterion.Index F i → ℝ
  | .inl none => 0
  | .inl (some ⟨j,σ⟩) => L j.castSucc (Pi.basisFun ℝ _ σ)
  | .inr σ => L (Fin.last i) (Pi.basisFun ℝ _ σ)

theorem entries_zero (L : Forms F i) (h : entries L = 0) : L = 0 := by
  funext j
  refine Fin.lastCases ?_ (fun a => ?_) j
  · apply (Pi.basisFun ℝ _).ext
    intro σ
    exact congrFun h (.inr σ)
  · apply (Pi.basisFun ℝ _).ext
    intro σ
    exact congrFun h (.inl (some ⟨a,σ⟩))

theorem entries_sum (L : Forms F i) (x : F) :
    (∑ a, tests F i id x a * entries L a) =
      ∑ j, L j (periods F (j.val+2) x) := by
  rw [Fintype.sum_sum_type,Fintype.sum_option,Fintype.sum_sigma,Fin.sum_univ_castSucc]
  simp only [entries,mul_zero,zero_add]
  congr 1
  · apply Finset.sum_congr rfl; intro j _
    exact (dual_eval (L j.castSucc) _).symm
  · exact (dual_eval (L (Fin.last i)) _).symm

theorem joint_rows (v : Values F) (hv : Agrees F v i η)
    (hr : ∀ j, j < i → RationalPeriods F v j) (g : Boundaries F v i →+ ℝ) :
    Positive i (i+2) (fun x : Points F η => g (fun j => raw F v j.val x.val)) := by
  let E := fun j : Wt i => D F v j.val
  let l (j : Wt i) := g.comp (LinearMap.single ℤ E j).toAddMonoidHom
  have h (j : Wt i) : Positive i (i+2)
      (fun x : Points F η => l j (raw F v j.val x.val)) :=
    (boundary_rows v hv hr j.val (by omega) (l j)).mono (by omega)
  have hs := Positive.sum Finset.univ _ h
  convert hs using 1
  funext x
  let z : Boundaries F v i := fun j => raw F v j.val x.val
  change g z = ∑ j, g (Pi.single j (z j))
  rw [← map_sum,Finset.univ_sum_single]

/-- An arbitrary functional on the tuple of periods factoring through
the combined integral boundary must vanish in every weight. -/
theorem joint_separation (hη : 0 < η) (v : Values F) (hv : Agrees F v i η)
    (hr : ∀ j, j < i → RationalPeriods F v j)
    (L : Forms F i) (g : Boundaries F v i →+ ℝ)
    (e : ∀ x : Points F η, (∑ j, L j (v j.val x.val)) =
        g (fun j => raw F v j.val x.val)) : L = 0 := by
  apply entries_zero
  apply separate hη
  convert joint_rows v hv hr g using 1
  funext x
  rw [entries_sum,← e]
  exact Finset.sum_congr rfl fun j _ => by rw [hv j.val (by omega) x.val x.property]

end ArithmeticLocalization.Local
#print axioms ArithmeticLocalization.Local.joint_rows
#print axioms ArithmeticLocalization.Local.joint_separation
