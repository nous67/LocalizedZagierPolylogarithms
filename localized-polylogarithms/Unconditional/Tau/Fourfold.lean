import IntegralSigns

/-!
# Four times any pre-Bloch class has a local representative

The factor is uniform over all number fields and all positive radii.
No rationalization, sign restriction or regulator input is used.
-/
noncomputable section
namespace ZagierBridge.Signs
open TauCeti GoncharovDilogr GoncharovArch NumberField Filter Bloch
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

section
variable {F V I : Type} [Field F] [AddCommGroup V] [Fintype I] {f : F → V}
    (hf : FiveRelation f) (h₀ : f 0 = 0) (h₁ : f 1 = 0)
    (hi : ∀ x, f x⁻¹ = -f x) (hr : ∀ x, f (1-x) = -f x)
    (ρ : I → F →+* ℝ) (hp : ∀ x : F, (∀ i, 0 < ρ i x) → f x = 0)
include hf h₀ h₁ hi hr hp

theorem twice_all (x : F) : (2:ℕ) • f x = 0 := by
  have hm : f (-1) = 0 := by
    have h2 := hp (1+1) (fun i => by simp)
    rw [show (-1:F) = 1-(1+1) by ring,hr,h2,neg_zero]
  have odd (y : F) : (2:ℕ) • f (-y) = -((2:ℕ) • f y) := by
    by_cases hy : y = 0
    · simp [hy,h₀]
    by_cases h1 : y = 1
    · simp [h1,hm,h₁]
    by_cases hn : y = -1
    · simp [hn,hm,h₁]
    have hs : y^2 ≠ 1 := fun e => (sq_eq_one_iff.mp e).elim h1 hn
    have hd : y^2 ≠ y := by
      rw [sq]
      exact fun e => h1 (mul_left_cancel₀ hy (e.trans (mul_one y).symm))
    have hu : y / y^2 = y⁻¹ := by field_simp
    have hv : (1-y^2)/(1-y) = 1-(-y) := by
      rw [div_eq_iff (sub_ne_zero.mpr (Ne.symm h1))]
      ring
    have hw : y⁻¹ * (1-(-y)) = 1-(-y)⁻¹ := by rw [inv_neg]; field_simp; ring
    have e := hf (y^2) y (pow_ne_zero _ hy) hs hy h1 hd
    have he := hp (y^2) (fun i => by rw [map_pow]; exact sq_pos_of_ne_zero ((map_ne_zero _).mpr hy))
    rw [he,hu,hv,hw,hi,hr,hi,hr] at e
    rw [two_smul,two_smul,← sub_eq_zero]
    calc
      _ = -(0 - f y + -f y - - -f (-y) + -f (-y)) := by abel
      _ = 0 := by rw [e,neg_zero]
  have shift (n : ℕ) : (2:ℕ) • f (x+n) = (2:ℕ) • f x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc,show x+n+1 = 1-(-(x+n)) by ring,hr,
        smul_neg,odd,neg_neg,ih]
  have ht : ∀ᶠ n : ℕ in atTop, ∀ i, -(ρ i x) < (n : ℝ) :=
    eventually_all.mpr fun i => tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨n,hn⟩ := ht.exists
  rw [← shift n,hp (x+n) (fun i => by rw [map_add,map_natCast]; linarith [hn i]),smul_zero]
end

variable (F : Type) [Field F] [NumberField F] {η : ℝ}

theorem four_symbol (hη : 0 < η) (x : F) :
    (4:ℕ) • preBlochSymbol x ∈ windowClasses F η := by
  let S := windowClasses F η
  let f : F → preBloch F ⧸ S := fun a => S.mkQ (preBlochSymbol a)
  let g : F → preBloch F ⧸ S := fun a => (2:ℕ) • f a
  let I := {v : InfinitePlace F // v.IsReal}
  let ρ : I → F →+* ℝ := fun v => InfinitePlace.embedding_of_isReal v.property
  have hF : 4 ≤ ENat.card F := by rw [ENat.card_eq_top_of_infinite]; exact le_top
  have h₀ : f 0 = 0 := by simp [f]
  have h₁ : f 1 = 0 := by simp [f]
  have hf : FiveRelation f := by
    intro a b ha ha' hb hb' hab
    simpa only [f,map_sub,map_add,map_zero] using
      congrArg S.mkQ (symbol_five F a b ha ha' hb hb' hab)
  have hu (a : F) (ha : ∀ i, 0 < ρ i a ∧ ρ i a < 1) : f a = 0 := by
    by_cases he : a = 0
    · exact he.symm ▸ h₀
    by_cases he' : a = 1
    · exact he'.symm ▸ h₁
    apply (Submodule.Quotient.mk_eq_zero S).mpr
    apply symbol_local F hη
    apply omega_mem F a he he'
    intro v hv
    rw [← InfinitePlace.embedding_of_isReal_apply hv,Complex.ofReal_re]
    exact ha ⟨v,hv⟩
  have add (r s : F) (hr : r ≠ 0) (hs : s ≠ 0) :
      f (r*s) + f (r*s)⁻¹ = (f r + f r⁻¹) + (f s + f s⁻¹) := by
    simpa only [f,preBlochInvSymbol_eq_preBlochSymbol_add_preBlochSymbol_inv,map_add] using
      congrArg S.mkQ (preBlochInvSymbol_mul hF hr hs)
  have pos (a : F) (ha : ∀ i, 0 < ρ i a) : g a = 0 := by
    by_cases h : a = 1
    · simp [g,h,h₁]
    by_cases hI : Nonempty I
    · exact twice_positive hf add ρ hu a ha h
    · simp [g,hu a (fun i => (hI ⟨i⟩).elim)]
  have hi (a : F) : g a⁻¹ = -g a := by
    apply eq_neg_of_add_eq_zero_right
    simpa only [g,f,preBlochInvSymbol_eq_preBlochSymbol_add_preBlochSymbol_inv,map_nsmul,
      map_add,smul_add,map_zero] using congrArg S.mkQ (two_nsmul_preBlochInvSymbol hF a)
  have hr (a : F) : g (1-a) = -g a := by
    by_cases ha : a = 0
    · simp [g,ha,h₀,h₁]
    by_cases ha' : a = 1
    · simp [g,ha',h₀,h₁]
    have mid : f (1/2) = 0 := hu _ (fun i => by rw [map_div₀,map_one,map_ofNat]; norm_num)
    have e := (blochC_eq ha ha').symm.trans
      (blochC_eq (by norm_num : (1/2 : F) ≠ 0) (by norm_num))
    rw [show (1:F)-1/2 = 1/2 by ring] at e
    have h : f a + f (1-a) = f (1/2) + f (1/2) := by simpa only [f,map_add] using congrArg S.mkQ e
    rw [mid,add_zero] at h
    unfold g
    rw [eq_neg_of_add_eq_zero_right h,smul_neg]
  have hg : FiveRelation g := by
    intro a b ha ha' hb hb' hab
    simpa only [g,smul_sub,smul_add,smul_zero] using
      congrArg (fun y => (2:ℕ) • y) (hf a b ha ha' hb hb' hab)
  have e := twice_all hg (by simp [g,h₀]) (by simp [g,h₁]) hi hr ρ pos x
  apply (Submodule.Quotient.mk_eq_zero S).mp
  change S.mkQ ((4:ℕ) • preBlochSymbol x) = 0
  rw [map_nsmul,show 4 = 2*2 by decide,mul_smul]
  exact e

theorem four_class (hη : 0 < η) (c : preBloch F) :
    ∃ w : FormalZ F, (∀ a ∈ w.support, region F η a.val) ∧ classOf F w = (4:ℕ) • c := by
  let H := (windowClasses F η).toAddSubgroup.comap (nsmulAddMonoidHom (α := preBloch F) 4)
  have htop : H = ⊤ :=
    eq_top_of_forall_preBlochSymbol_mem (fun x _ => four_symbol F hη x)
  have h : (4:ℕ) • c ∈ windowClasses F η := show c ∈ H by rw [htop]; trivial
  obtain ⟨w,hw,he⟩ := h
  exact ⟨w,fun _ ha => (Finsupp.mem_supported ℤ w).mp hw ha,he⟩

end ZagierBridge.Signs
#print axioms ZagierBridge.Signs.four_symbol
#print axioms ZagierBridge.Signs.four_class
