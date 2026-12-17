import BoxTransfer

/-! An explicit equal spatial mesh on normalized coordinates. The
representative in each occupied cell is a candidate in the cell. -/
noncomputable section
open Finset Real NumberField
open scoped Classical
set_option maxHeartbeats 1600000
namespace ArithmeticLocalization.Assignment
variable {F : Type} [Field F] [NumberField F] {S : Finset (𝓞 F)}
    {I : Type} [Fintype I] {g : S → I → ℝ} {N : ℕ}

def bin (h : ∀ x i, g x i ∈ Set.Ico (0:ℝ) 1) (hn : 0 < N)
    (x : S) (i : I) : Fin N :=
  ⟨⌊g x i * N⌋₊, (Nat.floor_lt (mul_nonneg (h x i).1 (Nat.cast_nonneg _))).mpr
    (mul_lt_of_lt_one_left (by positivity) (h x i).2)⟩

omit [NumberField F] [Fintype I] in
theorem box_bins (h : ∀ x i, g x i ∈ Set.Ico (0:ℝ) 1) (hn : 0 < N) (k : I → Fin N) :
    IsBox g (piece (bin h hn) k) := by
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  funext i
  obtain ⟨u,hu,v,hv,h₁,h₂⟩ := hx i
  have h₃ : bin h hn u i ≤ bin h hn x i :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _))
  have h₄ : bin h hn x i ≤ bin h hn v i :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _))
  exact le_antisymm (h₄.trans_eq (congrFun (mem_filter.mp hv).2 i))
    ((congrFun (mem_filter.mp hu).2 i).symm.trans_le h₃)

omit [NumberField F] in
theorem close (h : ∀ x i, g x i ∈ Set.Ico (0:ℝ) 1) (hn : 0 < N)
    {x y : S} (he : bin h hn x = bin h hn y) : ‖g x - g y‖ ≤ 1/(N:ℝ) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 1/(N:ℝ))).mpr
  intro i
  have he' : ⌊g x i*N⌋₊ = ⌊g y i*N⌋₊ := congrArg Fin.val (congrFun he i)
  have hlo (z : S) := Nat.floor_le (mul_nonneg (h z i).1 (Nat.cast_nonneg N))
  have hhi (z : S) := Nat.lt_floor_add_one (g z i * N)
  rw [Pi.sub_apply,norm_eq_abs,le_div_iff₀ (by positivity : 0 < (N:ℝ)),
    ← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N),← abs_mul,abs_le]
  constructor <;> nlinarith [hlo x,hlo y,hhi x,hhi y,congrArg (Nat.cast : ℕ → ℝ) he']

omit [NumberField F] in
theorem mesh (h : ∀ x i, g x i ∈ Set.Ico (0:ℝ) 1) (hn : 0 < N)
    {f : S → ℂ} {R : ℝ} (hr : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hl : ∀ x y, ‖f x - f y‖ ≤ R * ‖g x - g y‖) :
    ∃ u : (I → Fin N) → ℂ, (∀ k, ‖u k‖ ≤ 1) ∧ ∀ x, ‖f x-u (bin h hn x)‖ ≤ R/N := by
  let u (k : I → Fin N) := if ht : ∃ y, bin h hn y = k then f ht.choose else 0
  refine ⟨u,fun k => ?_,fun x => ?_⟩
  · unfold u
    split
    · exact hf _
    · simp
  · have ht : ∃ y, bin h hn y = bin h hn x := ⟨x,rfl⟩
    simp only [u,dif_pos ht]
    exact (hl x _).trans ((mul_le_mul_of_nonneg_left
      (close h hn ht.choose_spec.symm) hr).trans_eq (by ring))

end ArithmeticLocalization.Assignment
#print axioms ArithmeticLocalization.Assignment.box_bins
#print axioms ArithmeticLocalization.Assignment.close
#print axioms ArithmeticLocalization.Assignment.mesh
