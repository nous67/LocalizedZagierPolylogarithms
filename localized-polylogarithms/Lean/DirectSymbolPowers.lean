import DirectSymbol
import PeriodCriterion

/-!
# Exterior and tensor powers in the lower rows

The multilinear map has one copy of V × V at each input. First project
to either the q or the p coordinate. Then alternate two slots and take
the ordinary tensor product of the remaining slots. Pure diagonal tensors
already have symmetric tails. The final linear maps let the rows live in
the coordinates of a chosen regulator tower.
-/

noncomputable section
open NumberField PeriodCriterion Finset
open scoped Classical TensorProduct
namespace DirectSymbol
set_option maxHeartbeats 1700000

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

abbrev Bottom (V : Type*) [AddCommGroup V] [Module ℝ V] (i : ℕ) :=
  (⋀[ℝ]^2 V) ⊗[ℝ] TensorPower ℝ i V

def pure (i : ℕ) (p : V) : TensorPower ℝ i V :=
  PiTensorProduct.tprod ℝ (fun _ : Fin i => p)

def bottom (i : ℕ) (q p : V) : Bottom V i :=
  exteriorPower.ιMulti ℝ 2 ![q,p] ⊗ₜ[ℝ] pure i p

def tailForm (i : ℕ) :
    MultilinearMap ℝ (fun _ : Fin i => V × V) (TensorPower ℝ i V) :=
  (PiTensorProduct.tprod ℝ (s := fun _ : Fin i => V)).compLinearMap
    (fun _ => LinearMap.snd ℝ V V)

def wedgeForm :
    MultilinearMap ℝ (fun _ : Fin 2 => V × V) (⋀[ℝ]^2 V) :=
  (exteriorPower.ιMulti ℝ 2 (M := V)).toMultilinearMap.compLinearMap
    ![LinearMap.fst ℝ V V, LinearMap.snd ℝ V V]

def bottomForm (i : ℕ) :
    MultilinearMap ℝ (fun _ : Fin (i+2) => V × V) (Bottom V i) :=
  (wedgeForm.domCoprod (tailForm i)).domDomCongr
    ((Equiv.sumComm (Fin 2) (Fin i)).trans finSumFinEquiv)

theorem tailForm_diag (i : ℕ) (q p : V) :
    tailForm i (fun _ => (q,p)) = pure i p := rfl

theorem wedgeForm_diag (q p : V) :
    wedgeForm (fun _ => (q,p)) = exteriorPower.ιMulti ℝ 2 ![q,p] := by
  apply congrArg (exteriorPower.ιMulti ℝ 2 (M:=V))
  funext j
  fin_cases j <;> rfl

theorem bottomForm_diag (i : ℕ) (q p : V) :
    bottomForm i (fun _ => (q,p)) = bottom i q p := by
  rw [bottomForm,MultilinearMap.domDomCongr_apply,MultilinearMap.domCoprod_apply,
     wedgeForm_diag,tailForm_diag]
  rfl

variable {F : Type} [Field F] [NumberField F]
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (i : ℕ) (b : Bottom V i →ₗ[ℝ] Z)
    (e : ∀ m : Fin i, Place F (m.val+2) → TensorPower ℝ (i-m.val) V →ₗ[ℝ] Z)

def degree (F : Type) [Field F] [NumberField F] (i : ℕ) : Lower F i → ℕ
  | none => i+2
  | some ⟨m,_⟩ => i-m.val

theorem degree_le (j : Lower F i) : degree F i j ≤ i+2 := by
  rcases j with _|⟨m,σ⟩
  · exact le_rfl
  · change i-m.val ≤ i+2
    omega

def rowForm (j : Lower F i) :
    MultilinearMap ℝ (fun _ : Fin (degree F i j) => V × V) Z :=
  match j with
  | none => b.compMultilinearMap (bottomForm i)
  | some ⟨m,σ⟩ => (e m σ).compMultilinearMap (tailForm (i-m.val))

def column (x : F) (q p : V) : Z :=
  b (bottom i q p) +
    ∑ m : Fin i, ∑ σ : Place F (m.val+2),
      period F (m.val+2) σ x • e m σ (pure (i-m.val) p)

theorem column_eq (x : F) (q p : V) :
    column i b e x q p =
      ∑ j : Lower F i, coefficient F i j x • rowForm i b e j (fun _ => (q,p)) := by
  rw [Fintype.sum_option,Fintype.sum_sigma]
  simp only [coefficient,rowForm,LinearMap.compMultilinearMap_apply,one_smul]
  rfl

end DirectSymbol

namespace DirectLabels.Groups
open DirectSymbol
set_option maxHeartbeats 1800000
variable {C : Type} [Fintype C] {r : ℕ} (G : Groups C r)
    {F : Type} [Field F] [NumberField F] (S : C → Finset (𝓞 F))
    {V Z : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup Z] [Module ℝ Z]
    (ℓ : Additive Fˣ →+ V) (i : ℕ) (b : Bottom V i →ₗ[ℝ] Z)
    (e : ∀ m : Fin i, Place F (m.val+2) → TensorPower ℝ (i-m.val) V →ₗ[ℝ] Z)

theorem column_affine (u : Row S) (hu : ∀ j, (u j).val ≠ 0)
    (he : G.solves S (Midpoint.coeff F) u) :
    column i b e (G.argument S u) (logValue ℓ (1-G.argument S u)) (logValue ℓ (G.argument S u)) =
      ∑ j : Lower F i, coefficient F i j (G.argument S u) •
         rowForm i b e j (fun _ => offset ℓ + ∑ l, G.logContribution S ℓ l (u l)) := by
  rw [column_eq,G.log_affine S ℓ u hu he]

theorem linear_test_small (j : Lower F i) (c : C) (φ : Module.Dual ℝ Z) :
    (fun u : Row S => φ (rowForm i b e j
      (fun _ => offset ℓ + ∑ l, G.logContribution S ℓ l (u l)))) ∈
        SymbolRows.small (fun l => ↥(S l)) (i+2) :=
  SymbolRows.affine _ _ c (offset ℓ) (G.logContribution S ℓ) (degree_le i j) (rowForm i b e j) φ

end DirectLabels.Groups
#print axioms DirectSymbol.tailForm_diag
#print axioms DirectSymbol.wedgeForm_diag
#print axioms DirectSymbol.bottomForm_diag
#print axioms DirectSymbol.degree_le
#print axioms DirectSymbol.column_eq
#print axioms DirectLabels.Groups.column_affine
#print axioms DirectLabels.Groups.linear_test_small
