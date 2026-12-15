import ZagierIntegral
import ZagierLabels
import ZagierSplit

/-!
# The integral boundary uses at most the weight many labels

The induction takes place directly in integral symbol groups. A test
on a tensor is additive separately in the class and in the unit. The
previous weight's primitive periods need only lie in a rational form of
the real period space. No rationality of their individual values is used.
-/
noncomputable section
open Finset NumberField Module PeriodCriterion
open scoped Classical TensorProduct
namespace ZagierIntegral
open ZagierLabels
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 3600

theorem pairing {I X J A : Type} {α : I → Type}
    [Fintype I] [∀ i, Fintype (α i)] [Fintype J] [AddCommGroup A]
    {pr : X → ∀ i, α i} {f : X → J → ℝ}
    (hconst : ∀ c, Rep pr f 0 (fun _ => c))
    (q p : X → A) (u w : ∀ i, α i → A) (cq cp : A)
    (hq : ∀ x, q x = cq + ∑ i, u i (pr x i))
    (hp : ∀ x, p x = cp + ∑ i, w i (pr x i))
    (b : A → A → ℝ) (hl : ∀ a x y, b (x+y) a = b x a + b y a)
    (hr : ∀ a x y, b a (x+y) = b a x + b a y) :
    Rep pr f 2 (fun x => b (q x) (p x)) := by
  have h (a : A) : Rep pr f 1 (fun x => b (q x) a) := by
    simp_rw [hq]
    exact Rep.affine (fun _ => AddMonoidHom.mk' (fun y => b y a) (hl a))
      (fun y => hconst _) cq u
  simp_rw [hp]
  exact Rep.affine (fun x => AddMonoidHom.mk' (b (q x)) (hr (q x))) h cp w

variable (F : Type) [Field F] [NumberField F] (v : Values F) (i : ℕ)

/-- The arithmetic restriction on periods of integral cycles only. -/
def RationalPeriods (j : ℕ) : Prop :=
  ∃ b : Basis (Place F (j+2)) ℝ (Reg F j),
    ZagierSplit.RationalOn (δ F v j) (π F v j) b

variable {I X : Type} [Fintype I] {α : I → Type} [∀ i, Fintype (α i)]
    (pr : X → ∀ l, α l) (a : X → F)
    (ha : ∀ x, a x ≠ 0 ∧ a x ≠ 1)
    (hv : ∀ j, j ≤ i → ∀ x, v j (a x) = periods F (j+2) (a x))
    (hq : ∃ (c : Additive Fˣ) (u : ∀ l, α l → Additive Fˣ),
      ∀ x, logZ F (1-a x) = c + ∑ l, u l (pr x l))
    (hp : ∃ (c : Additive Fˣ) (u : ∀ l, α l → Additive Fˣ),
      ∀ x, logZ F (a x) = c + ∑ l, u l (pr x l))

abbrev coeffs (x : X) (j : Lower F i) := coefficient F i j (a x)

theorem dual_eval {J : Type} [Fintype J] (L : Dual ℝ (J → ℝ)) (w : J → ℝ) :
    L w = ∑ σ, w σ * L (Pi.basisFun ℝ J σ) := by
  have h := congrArg L ((Pi.basisFun ℝ J).sum_repr w).symm
  simpa only [map_sum,map_smul,Pi.basisFun_repr,smul_eq_mul] using h

include hv in
omit [Fintype I] [∀ i, Fintype (α i)] in
theorem lower_period (j : ℕ) (hj : j < i) (L : Dual ℝ (Reg F j)) :
    Rep pr (coeffs F i a) (j+2) (fun x => L (v j (a x))) := by
  simp_rw [hv j hj.le, fun x => dual_eval L (periods F (j+2) (a x))]
  exact Rep.sum univ _ fun σ =>
    Rep.single (some ⟨⟨j,hj⟩,σ⟩ : Lower F i) (L (Pi.basisFun ℝ (Place F (j+2)) σ))

include hq hp in
theorem initial (L : (⋀[ℤ]^2 (Additive Fˣ)) →+ ℝ) :
    Rep pr (coeffs F i a) 2 (fun x => L (bot F (a x))) := by
  obtain ⟨c,u,hu⟩ := hq
  obtain ⟨d,w,hw⟩ := hp
  refine pairing (pr:=pr) (f:=coeffs F i a) ?_ _ _ u w c d hu hw
    (fun y z => L (exteriorPower.ιMulti ℤ 2 ![y,z])) ?_ ?_
  · intro r
    simpa only [coeffs,coefficient,one_mul] using
      (Rep.single (π:=pr) (f:=coeffs F i a) (n:=0) none r)
  · intro z x y
    have e (t : Additive Fˣ) : Function.update ![x,z] 0 t = ![t,z] := by
      funext j; fin_cases j <;> simp
    have ht := (exteriorPower.ιMulti ℤ 2).map_update_add ![x,z] 0 x y
    simp only [e] at ht
    simp only [ht,map_add]
  · intro z x y
    have e (t : Additive Fˣ) : Function.update ![z,x] 1 t = ![z,t] := by
      funext j; fin_cases j <;> simp
    have ht := (exteriorPower.ιMulti ℤ 2).map_update_add ![z,x] 1 x y
    simp only [e] at ht
    simp only [ht,map_add]

include ha hv hq hp in
theorem boundary_rep (hr : ∀ j, j < i → RationalPeriods F v j)
    (j : ℕ) (hj : j ≤ i) (L : D F v j →+ ℝ) :
    Rep pr (coeffs F i a) (j+2) (fun x => L (raw F v j (a x))) := by
  induction j with
  | zero => exact initial F i pr a hq hp L
  | succ j ih =>
    obtain ⟨b,hb⟩ := hr j hj
    obtain ⟨c,u,hu⟩ := hp
    let T : X → Additive Fˣ →+ ℝ := fun x =>
      AddMonoidHom.mk' (fun t => L (s F v j (a x) ⊗ₜ[ℤ] t))
        (fun y z => by simp only [TensorProduct.tmul_add,map_add])
    have ht (t : Additive Fˣ) : Rep pr (coeffs F i a) (j+2) (fun x => T x t) := by
      let R : B F v j →+ ℝ := AddMonoidHom.mk' (fun y => L (y ⊗ₜ[ℤ] t))
        (fun y z => by simp only [TensorProduct.add_tmul,map_add])
      obtain ⟨g,φ,e⟩ := ZagierSplit.split _ _ b (inj F v j) hb R
      change Rep _ _ _ (fun x => R (s F v j (a x)))
      simp_rw [e, fun x => δ_symbol F v j (a x) (ha x), fun x => π_symbol F v j (a x) (ha x)]
      exact (ih (Nat.le_of_lt hj) g).add (lower_period F v i pr a hv j hj φ)
    change Rep pr _ (j+2+1) (fun x => T x (logZ F (a x)))
    simp_rw [hu]
    exact Rep.affine T ht c u

end ZagierIntegral
#print axioms ZagierIntegral.initial
#print axioms ZagierIntegral.lower_period
#print axioms ZagierIntegral.boundary_rep
