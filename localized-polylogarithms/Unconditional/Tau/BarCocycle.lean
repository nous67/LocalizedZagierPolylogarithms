import Tetrahedron

/-!
# The cross-ratio cocycle on inhomogeneous bar chains

The usual five faces, with no restriction on their vertices.
-/
noncomputable section
namespace ZagierBridge.Bar
open TauCeti Function
open scoped Classical LinearAlgebra.Projectivization Matrix
set_option maxHeartbeats 2600000

variable {F : Type} [Field F] [Infinite F]

theorem five (a b c d e : Point F) :
    tet b c d e - tet a c d e + tet a b d e - tet a b c e + tet a b c d = 0 := by
  by_cases hab : a = b
  · subst b; simp
  by_cases hac : a = c
  · subst c; simp [swap12 a b d e]
  by_cases had : a = d
  · subst d; simp [swap23 b a c e,swap12 a b c e]
  by_cases hae : a = e
  · subst e; simp [swap34 b c a d,swap23 b a c d,swap12 a b c d]
  by_cases hbc : b = c
  · subst c; simp
  by_cases hbd : b = d
  · subst d; simp [swap23 a b c e]
  by_cases hbe : b = e
  · subst e; simp [swap34 a c b d,swap23 a b c d]
  by_cases hcd : c = d
  · subst d; simp
  by_cases hce : c = e
  · subst e; simp [swap34 a b c d]
  by_cases hde : d = e
  · subst e; simp
  let s : Fin 5 → Point F := ![a,b,c,d,e]
  have hs : Injective s := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [s] <;> grind
  have h := congrArg (fun t => (6:ℕ) • t) (preBlochSymbol_crossRatio_fiveTerm hs)
  simpa only [tet,six,smul_sub,smul_add,smul_zero,s,Matrix.cons_val] using h

abbrev Group2 (F : Type) [Field F] := GL (Fin 2) F

omit [Infinite F] in
def value (v : Point F) (g h k : Group2 F) : preBloch F :=
  tet v (g • v) ((g*h) • v) ((g*h*k) • v)

theorem cocycle (v : Point F) (g h k l : Group2 F) :
    value v h k l - value v (g*h) k l + value v g (h*k) l -
      value v g h (k*l) + value v g h k = 0 := by
  have e := five v (g • v) ((g*h) • v) ((g*h*k) • v) ((g*h*k*l) • v)
  have h₁ := invariant g v (h • v) ((h*k) • v) ((h*k*l) • v)
  simp only [← mul_smul,← mul_assoc] at h₁
  rw [h₁] at e
  simpa only [value,← mul_assoc] using e

end ZagierBridge.Bar
#print axioms ZagierBridge.Bar.five
#print axioms ZagierBridge.Bar.cocycle
