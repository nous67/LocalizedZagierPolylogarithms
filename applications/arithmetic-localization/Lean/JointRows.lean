import LocalSplit
import GoncharovSimultaneous
import ZagierRank

/-! An additive functional on any of the genuine integral boundaries
expands in period rows with at least one log slot. This strict positivity
is needed to separate *all* constant periods on a common support. -/
open NumberField Module PeriodCriterion DirectSymbol Goncharov GoncharovSample ZagierIntegral
open scoped Classical TensorProduct
noncomputable section
namespace ArithmeticLocalization.Local
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 3600

variable {F : Type} [Field F] [NumberField F] {i : ℕ} {η : ℝ}
  {V : Type} [AddCommGroup V] [Module ℝ V]
abbrev Pair (F : Type) [Field F] := RealLog F × RealLog F
abbrev Slot (F : Type) [Field F] (r : ℕ) (V : Type) [AddCommGroup V] [Module ℝ V] :=
  MultilinearMap ℝ (fun _ : Fin r => Pair F) V

def logs (x : F) : Pair F := (logValue (canonical F) (1-x),logValue (canonical F) x)

omit [NumberField F] in
theorem canonical_log (x : F) : canonical F (logZ F x) = logValue (canonical F) x := by
  by_cases hx : x = 0 <;> simp [logZ,logValue,hx]

inductive Positive (i d : ℕ) : (Points F η → V) → Prop
  | term (j : PeriodCriterion.Index F i) (r : ℕ) (hr : 0 < r) (hd : r ≤ d)
      (M : Slot F r V) (ha : AffineFirst M) :
      Positive i d (fun x => tests F i id x.val j • M (fun _ => logs x.val))
  | zero : Positive i d 0
  | add {f g : Points F η → V} (hf : Positive i d f) (hg : Positive i d g) :
      Positive i d (fun x => f x + g x)

variable {d : ℕ}

theorem Positive.sum {T : Type} (s : Finset T) (f : T → Points F η → V)
    (h : ∀ t, Positive i d (f t)) : Positive i d (fun x => ∑ t ∈ s, f t x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Positive.zero (F := F) (η := η) (V := V) (i := i) (d := d))
  | @insert t s ht ih => simp only [Finset.sum_insert ht]; exact .add (h t) ih

/-- Append the second logarithm, preserving affine dependence on the first. -/
def append (M : Slot F d (RealLog F →ₗ[ℝ] V)) : Slot F (d+1) V :=
  let L : (RealLog F →ₗ[ℝ] V) →ₗ[ℝ] (Pair F →ₗ[ℝ] V) :=
    { toFun := fun f => f.comp (LinearMap.snd ℝ _ _)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  MultilinearMap.uncurryRight (M := fun _ : Fin (d+1) => Pair F) (L.compMultilinearMap M)

omit [NumberField F] in
theorem append_eval (M : Slot F d (RealLog F →ₗ[ℝ] V)) (x : Pair F) :
    append M (fun _ => x) = M (fun _ => x) x.2 := rfl

omit [NumberField F] in
theorem append_affine (M : Slot F d (RealLog F →ₗ[ℝ] V)) (h : AffineFirst M) :
    AffineFirst (append M) := by
  intro p
  obtain ⟨L,hL⟩ := h p
  refine ⟨L.flip p,fun q => ?_⟩
  rw [append_eval,append_eval,hL]
  rfl

theorem Positive.append_log {f : Points F η → RealLog F →ₗ[ℝ] V} (h : Positive i d f) :
    Positive i (d+1) (fun x => f x ((logs x.val).2)) := by
  induction h with
  | zero => exact .zero
  | add _ _ h g => exact h.add g
  | term j r hr hd M ha =>
    exact .term j (r+1) (by omega) (by omega) (append M) (append_affine _ ha)

theorem one_slot (j : PeriodCriterion.Index F i) (L : RealLog F →ₗ[ℝ] V) (hd : 1 ≤ d) :
    Positive i d (fun x : Points F η => tests F i id x.val j • L (logs x.val).2) := by
  let M := MultilinearMap.ofSubsingleton ℝ (Pair F) V (0 : Fin 1)
    (L.comp (LinearMap.snd ℝ _ _))
  exact .term j 1 (by decide) hd M (fun _ => ⟨0,fun _ => (add_zero _).symm⟩)

omit [NumberField F] [Module ℝ V] in
theorem bilinear {A : Type} [AddCommGroup A] (L : (⋀[ℤ]^2 A) →+ V) :
    ∃ l : (A ⊗[ℤ] A) →+ V, ∀ a b, l (a ⊗ₜ[ℤ] b) = L (exteriorPower.ιMulti ℤ 2 ![a,b]) := by
  let b := fun a => AddMonoidHom.mk' (fun t => L (exteriorPower.ιMulti ℤ 2 ![a,t])) (by
    intro x y
    have e (t : A) : Function.update ![a,x] 1 t = ![a,t] := by
      funext j; fin_cases j <;> simp
    have ht := (exteriorPower.ιMulti ℤ 2).map_update_add ![a,x] 1 x y
    simp only [e] at ht
    simp only [ht,map_add])
  let m := AddMonoidHom.mk' (fun a => (b a).toIntLinearMap) (by
    intro x y
    apply LinearMap.ext
    intro z
    have e (t : A) : Function.update ![x,z] 0 t = ![t,z] := by
      funext j; fin_cases j <;> simp
    have ht := (exteriorPower.ιMulti ℤ 2).map_update_add ![x,z] 0 x y
    simp only [e] at ht
    change L (exteriorPower.ιMulti ℤ 2 ![x+y,z]) = _ + _
    rw [ht,map_add]; rfl)
  exact ⟨(TensorProduct.lift m.toIntLinearMap).toAddMonoidHom,fun _ _ => rfl⟩

theorem bottom_rows (L : (⋀[ℤ]^2 (Additive Fˣ)) →+ V) :
    Positive i 2 (fun x : Points F η => L (bot F x.val)) := by
  obtain ⟨l,hl⟩ := bilinear L
  let B := extend (curry l)
  let M := MultilinearMap.ofSubsingleton ℝ (Pair F) (RealLog F →ₗ[ℝ] V) (0 : Fin 1)
    (B.comp (LinearMap.fst ℝ _ _))
  have ha : AffineFirst M := by
    intro p
    refine ⟨B,fun q => ?_⟩
    change B q = B 0 + B q
    simp
  have h := Positive.term (η := η) (i := i) (d := 1) (.inl none) 1 (by decide)
    le_rfl M ha
  convert h.append_log using 1
  funext x
  change L (exteriorPower.ιMulti ℤ 2 ![logZ F (1-x.val),logZ F x.val]) =
    ((1:ℝ) • B (logValue (canonical F) (1-x.val))) (logValue (canonical F) x.val)
  rw [one_smul,← canonical_log,← canonical_log,← hl]
  simp only [B,extend_eval,curry_eval]

theorem period_rows {j : ℕ} (hj : j < i)
    (R : Reg F j →ₗ[ℝ] (RealLog F →ₗ[ℝ] V)) (hd : 1 ≤ d) :
    Positive i d (fun x : Points F η =>
      R (periods F (j+2) x.val) ((logs x.val).2)) := by
  let b := Pi.basisFun ℝ (Place F (j+2))
  have h := Positive.sum (i := i) (d := d) (η := η) Finset.univ
    (fun σ x => tests F i id x.val (.inl (some ⟨⟨j,hj⟩,σ⟩)) • R (b σ) (logs x.val).2)
    (fun σ => one_slot _ _ hd)
  convert h using 1
  funext x
  let w := periods F (j+2) x.val
  change R w ((logs x.val).2) = ∑ σ, w σ • R (b σ) ((logs x.val).2)
  have e := congrArg (fun y => R y (logs x.val).2) (b.sum_repr w)
  simpa only [b,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,Pi.basisFun_repr]
    using e.symm

/-- Simultaneous expansion on the full archimedean window. No finite
cutoff and no comparison for the top boundary are used. -/
theorem boundary_rows (v : Values F) (hv : Agrees F v i η)
    (hr : ∀ j, j < i → RationalPeriods F v j) (j : ℕ) (hj : j ≤ i)
    (L : D F v j →+ V) :
    Positive i (j+2) (fun x : Points F η => L (raw F v j x.val)) := by
  induction j generalizing V with
  | zero => exact bottom_rows L
  | succ j ih =>
    obtain ⟨b,hb⟩ := hr j hj
    obtain ⟨g,R,h⟩ := Local.split _ _ b (inj F v j) hb (curry (F := F) (A := B F v j) L)
    have h₁ := (ih (Nat.le_of_lt hj) g).append_log
    have h₂ := period_rows (η := η) (i := i) (d := j+2+1) hj R (by omega)
    convert h₁.add h₂ using 1
    funext x
    have ha := ZagierSpan.excludes F x.property
    change L (s F v j x.val ⊗ₜ[ℤ] logZ F x.val) = _
    have e := h (s F v j x.val)
    rw [δ_symbol F v j _ ha,π_symbol F v j _ ha,hv j (Nat.le_of_lt hj) _ x.property] at e
    refine (curry_eval (F := F) (A := B F v j) L (s F v j x.val) (logZ F x.val)).symm.trans ?_
    rw [canonical_log,e]
    rfl

end ArithmeticLocalization.Local
#print axioms ArithmeticLocalization.Local.Positive.append_log
#print axioms ArithmeticLocalization.Local.one_slot
#print axioms ArithmeticLocalization.Local.boundary_rows
