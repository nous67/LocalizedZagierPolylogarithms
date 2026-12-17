import TauCeti.RingTheory.BlochGroup.CrossRatio
import TauCeti.RingTheory.BlochGroup.InversionSymbol
import Mathlib.Tactic

/-!
# An integral alternating pre-Bloch cocycle

Multiply by six to kill the inversion and reflection defects. This gives
an alternating function on arbitrary quadruples, including repeated points.
The five-term identity then holds on *all* quintuples. The distinction
matters for bar chains, whose vertices need not be in general position.
-/
noncomputable section
namespace ZagierBridge.Bar
open TauCeti Projectivization Function
open scoped Classical LinearAlgebra.Projectivization Matrix
set_option maxHeartbeats 2500000

abbrev Point (F : Type) [Field F] := ℙ F (Fin 2 → F)

variable {F : Type} [Field F]

def six (x : F) := (6:ℕ) • preBlochSymbol x

@[simp] theorem six_zero : six (0:F) = 0 := by simp [six]
@[simp] theorem six_one : six (1:F) = 0 := by simp [six]

def tet (a b c d : Point F) : preBloch F := six (Projectivization.crossRatio a b c d)

theorem repeat_zero {a b c d : Point F}
    (h : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d) : tet a b c d = 0 := by
  have he : Projectivization.crossRatio a b c d = 0 ∨ Projectivization.crossRatio a b c d = 1 := by
    rw [Projectivization.crossRatio_def,inv_eq_zero,inv_eq_one,OnePoint.crossRatioSphere_eq_zero_iff,
      OnePoint.crossRatioSphere_eq_one_iff]
    simp only [ne_eq,EmbeddingLike.apply_eq_iff_eq]
    tauto
  rcases he with e|e <;> simp [tet,e]

@[simp] theorem same12 (a b c : Point F) : tet a a b c = 0 := repeat_zero (by tauto)
@[simp] theorem same13 (a b c : Point F) : tet a b a c = 0 := repeat_zero (by tauto)
@[simp] theorem same14 (a b c : Point F) : tet a b c a = 0 := repeat_zero (by tauto)
@[simp] theorem same23 (a b c : Point F) : tet a b b c = 0 := repeat_zero (by tauto)
@[simp] theorem same24 (a b c : Point F) : tet a b c b = 0 := repeat_zero (by tauto)
@[simp] theorem same34 (a b c : Point F) : tet a b c c = 0 := repeat_zero (by tauto)

theorem invariant (g : GL (Fin 2) F) (a b c d : Point F) :
    tet (g • a) (g • b) (g • c) (g • d) = tet a b c d := by
  rcases eq_or_ne a b with rfl|hab
  · simp
  rcases eq_or_ne c d with rfl|hcd
  · simp
  rw [tet,tet,crossRatio_smul g hab hcd]

variable [Infinite F]

omit [Field F] in
theorem enough : 4 ≤ ENat.card F := by rw [ENat.card_eq_top_of_infinite]; exact le_top

theorem six_inv (x : F) : six x⁻¹ = -six x := by
  have e := two_nsmul_preBlochInvSymbol (enough (F := F)) x
  rw [preBlochInvSymbol_eq_preBlochSymbol_add_preBlochSymbol_inv] at e
  apply eq_neg_of_add_eq_zero_right
  rw [six,six,← smul_add,show 6 = 3*2 by decide,mul_smul,e,smul_zero]

theorem six_sub (x : F) : six (1-x) = -six x := by
  rcases eq_or_ne x 0 with rfl|hx
  · simp
  rcases eq_or_ne x 1 with rfl|hx'
  · simp
  apply eq_neg_of_add_eq_zero_right
  rw [six,six,← smul_add,← blochC_eq hx hx']
  exact six_nsmul_blochC enough

theorem swap12 (a b c d : Point F) : tet b a c d = -tet a b c d := by
  rw [tet,tet,crossRatio_swap_first_second a b c d,six_inv]

theorem swap34 (a b c d : Point F) : tet a b d c = -tet a b c d := by
  rw [tet,tet,crossRatio_swap_third_fourth a b c d,six_inv]

theorem swap13 (a b c d : Point F) : tet c b a d = -tet a b c d := by
  rcases eq_or_ne a d with rfl|had
  · simp
  rcases eq_or_ne b c with rfl|hbc
  · simp
  rcases eq_or_ne a b with rfl|hab
  · simp
  rcases eq_or_ne a c with rfl|hac
  · simp
  rcases eq_or_ne b d with rfl|hbd
  · simp
  rcases eq_or_ne c d with rfl|hcd
  · simp
  let e := (OnePoint.equivProjectivization F).symm
  have hn : OnePoint.crossRatioSphere (e a) (e b) (e c) (e d) ≠ 0 := by
    rw [ne_eq,OnePoint.crossRatioSphere_eq_zero_iff]
    have h := e.injective
    exact fun h' => by
      rcases h' with u|u|u|u|⟨u,v⟩|⟨u,v⟩
      · exact hac (h u)
      · exact hbd (h u)
      · exact had (h u)
      · exact hbc (h u)
      · exact hab (h (u.trans v.symm))
      · exact hcd (h (u.trans v.symm))
  have h : Projectivization.crossRatio c b a d = 1 - Projectivization.crossRatio a b c d := by
    rw [Projectivization.crossRatio_def,Projectivization.crossRatio_def,
      OnePoint.crossRatioSphere_swap_first_third (e.injective.ne had) (e.injective.ne hbc),inv_div]
    apply (div_eq_iff hn).mpr
    dsimp [e] at hn ⊢
    rw [sub_mul,one_mul,inv_mul_cancel₀ hn]
  rw [tet,tet,h,six_sub]

theorem swap23 (a b c d : Point F) : tet a c b d = -tet a b c d := by
  rw [swap12 c a b d,swap13 b a c d,swap12 a b c d,neg_neg]

end ZagierBridge.Bar
#print axioms ZagierBridge.Bar.swap23
#print axioms ZagierBridge.Bar.invariant
