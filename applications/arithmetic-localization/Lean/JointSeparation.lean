import JointRows
/-! Separate the whole vector of constant period rows from all the
positive-degree boundary terms at once, using the original project's
number-field block theorem. -/
open NumberField Module PeriodCriterion DirectSymbol Goncharov GoncharovSample ZagierIntegral
open scoped Classical TensorProduct
noncomputable section
namespace ArithmeticLocalization.Local
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 3400

variable {F : Type} [Field F] [NumberField F] {i : ℕ} {η : ℝ}

abbrev Table (F : Type) [Field F] [NumberField F] (i : ℕ) :=
  Rows (i+2) (PeriodCriterion.Index F i) (Pair F) ℝ

def Regular (H : Table F i) : Prop := ∀ j k, AffineFirst (H j k)

theorem regular_zero : Regular (0 : Table F i) :=
  fun _ _ _ => ⟨0,fun _ => (add_zero _).symm⟩

theorem Regular.add {H K : Table F i} (h : Regular H) (k : Regular K) : Regular (H+K) := by
  intro j r p
  obtain ⟨L,hL⟩ := h j r p
  obtain ⟨M,hM⟩ := k j r p
  refine ⟨L+M,fun q => ?_⟩
  simp only [Pi.add_apply,MultilinearMap.add_apply,LinearMap.add_apply,hL q,hM q]
  abel

theorem column_add (H K : Table F i) (x : F) :
    Goncharov.column F i (canonical F) (H+K) x =
    Goncharov.column F i (canonical F) H x + Goncharov.column F i (canonical F) K x := by
  simp only [Goncharov.column,eval,Pi.add_apply,MultilinearMap.add_apply,Finset.sum_add_distrib,smul_add]

theorem Positive.table {d : ℕ} {f : Points F η → ℝ} (h : Positive i d f) (hd : d ≤ i+2) :
    ∃ H : Table F i, Regular H ∧ (∀ j, H j 0 = 0) ∧
      ∀ x, f x = Goncharov.column F i (canonical F) H x.val := by
  induction h with
  | zero => exact ⟨0,regular_zero,fun _ => rfl,fun x => by simp [Goncharov.column,eval]⟩
  | add _ _ ha hb =>
    obtain ⟨H,hH,hz,he⟩ := ha
    obtain ⟨K,hK,kz,ke⟩ := hb
    exact ⟨H+K,hH.add hK,fun j => by simp [hz,kz],fun x => by simp only [he,ke,column_add]⟩
  | term j r hr hl M hM =>
    let u : Fin (i+2+1) := ⟨r,by omega⟩
    let H : Table F i := Pi.single j (Pi.single u M)
    have he : H j u = M := by simp [H]
    have ho (b : PeriodCriterion.Index F i) (k : Fin (i+2+1)) (h : b ≠ j ∨ k ≠ u) :
        H b k = 0 := by
      rcases h with h|h
      · simp [H,Pi.single_eq_of_ne h]
      by_cases e : b = j
      · subst b; simp [H,Pi.single_eq_of_ne h]
      simp [H,Pi.single_eq_of_ne e]
    refine ⟨H,?_,fun b => ho b 0 (.inr (by intro e; have := congrArg Fin.val e; simp [u] at this; omega)),?_⟩
    · intro b k
      by_cases hb : b = j ∧ k = u
      · obtain ⟨rfl,rfl⟩ := hb; rw [he]; exact hM
      rw [ho b k (by tauto)]
      exact regular_zero (F := F) (i := i) b k
    · intro x
      unfold Goncharov.column
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      · unfold eval
        rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
        · rw [he]; rfl
        · intro k _ hk; rw [ho j k (.inr hk)]; rfl
      · intro b _ hb; simp [eval,fun k => ho b k (.inl hb)]

def constants (c : PeriodCriterion.Index F i → ℝ) : Table F i :=
  fun j => Pi.single 0 (MultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => Pair F) (c j))

theorem constants_eval (c : PeriodCriterion.Index F i → ℝ) (j : PeriodCriterion.Index F i)
    (u : Fin 0 → Pair F) : constants c j 0 u = c j := by
  simp [constants]

theorem regular_constants (c : PeriodCriterion.Index F i → ℝ) : Regular (constants c) := by
  intro j r p
  refine ⟨0,fun q => ?_⟩
  by_cases e : r = 0
  · subst r; simp [constants]
  simp [constants,Pi.single_eq_of_ne e]

theorem column_constants (c : PeriodCriterion.Index F i → ℝ) (x : F) :
    Goncharov.column F i (canonical F) (constants c) x = ∑ j, tests F i id x j * c j := by
  apply Finset.sum_congr rfl
  intro j _
  unfold eval
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · rw [constants_eval,smul_eq_mul]
  · intro k _ hk; simp [constants,Pi.single_eq_of_ne hk]

/-- All the constant coefficients vanish, including those in lower
weights which also occur with logarithmic factors. -/
theorem separate (hη : 0 < η) (c : PeriodCriterion.Index F i → ℝ)
    (h : Positive i (i+2) (fun x : Points F η => ∑ j, tests F i id x.val j * c j)) :
    c = 0 := by
  obtain ⟨H,hH,hz,he⟩ := h.table le_rfl
  let K := H + constants (-c)
  have hk : Regular K := hH.add (regular_constants _)
  have hcol (x : F) (hx : region F η x) :
      Goncharov.column F i (canonical F) K x ∈ (⊥ : Submodule ℝ ℝ) := by
    unfold K
    rw [Submodule.mem_bot,column_add,column_constants,← he ⟨x,hx⟩]
    simp only [Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,add_neg_cancel]
  funext j
  have h₀ := number_field_blocks F i hη K hk (Goncharov.common F i hη) ⊥ hcol j 0 0
  simp only [Submodule.mem_bot,K,Pi.add_apply,hz,zero_add] at h₀
  simpa [constants] using h₀

end ArithmeticLocalization.Local
#print axioms ArithmeticLocalization.Local.separate
