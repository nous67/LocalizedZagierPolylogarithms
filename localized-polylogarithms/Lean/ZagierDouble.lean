import ZagierGlobalValues

/-!
# Doubling under a change of the weight-two boundary

The map on the joint image doubles the period projection and uses the
given homomorphism on the boundary projection. In each higher weight the
boundary map is the preceding map tensored with the identity. This keeps
the factor equal to two in every weight.
-/
noncomputable section
open ZagierIntegral
open scoped TensorProduct Classical
namespace BBDR
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 4100

variable (F : Type) [Field F] {W : Type} [AddCommGroup W] (b : F → W)

def altData : ∀ j, Packet F j
  | 0 => build b (globalValues F 0)
  | j+1 => build (fun a => (altData j).s a ⊗ₜ[ℤ] logZ F a) (globalValues F (j+1))

theorem double_build {Y Z : Type} [AddCommGroup Y] [AddCommGroup Z] {j : ℕ}
    (y : F → Y) (z : F → Z) (p : F → Reg F j) (d : Y →+ Z)
    (hd : ∀ a, a ≠ 0 ∧ a ≠ 1 → d (y a) = (2:ℤ) • z a) :
    ∃ f : (build y p).B →+ (build z p).B,
      (∀ a, a ≠ 0 ∧ a ≠ 1 → f ((build y p).s a) = (2:ℤ) • (build z p).s a) ∧
      (∀ x, (build y p).δ x = 0 → (build z p).δ (f x) = 0) ∧
      ∀ x, (build z p).π (f x) = (2:ℤ) • (build y p).π x := by
  let L : (Y × Reg F j) →ₗ[ℤ] (Z × Reg F j) :=
    (d.toIntLinearMap.comp (LinearMap.fst ℤ Y (Reg F j))).prod
      ((2:ℤ) • LinearMap.snd ℤ Y (Reg F j))
  have hL : L.comp (joint y p) = (2:ℤ) • joint z p := by
    apply Finsupp.lhom_ext
    intro a m
    simp only [LinearMap.comp_apply,joint,Finsupp.linearCombination_single,LinearMap.smul_apply]
    rw [map_smul,smul_comm (2:ℤ) m]
    exact congrArg (m • ·) (Prod.ext (hd a.val a.property) rfl)
  have hm : ∀ x : LinearMap.range (joint y p),
      L.domRestrict (LinearMap.range (joint y p)) x ∈ LinearMap.range (joint z p) := by
    rintro ⟨x,u,rfl⟩
    refine ⟨(2:ℤ) • u,?_⟩
    rw [map_smul]
    exact (LinearMap.congr_fun hL u).symm
  let f : (build y p).B →+ (build z p).B :=
    ((L.domRestrict (LinearMap.range (joint y p))).codRestrict
      (LinearMap.range (joint z p)) hm).toAddMonoidHom
  have hδ (x) : (build z p).δ (f x) = d ((build y p).δ x) := rfl
  have hπ (x) : (build z p).π (f x) = (2:ℤ) • (build y p).π x := rfl
  refine ⟨f,?_,fun x hx => by rw [hδ,hx,map_zero],hπ⟩
  intro a ha
  apply sub_eq_zero.mp
  apply (build z p).inj
  · rw [map_sub,hδ,map_zsmul,build_δ _ _ a ha,build_δ _ _ a ha,hd a ha,sub_self]
  · rw [map_sub,hπ,map_zsmul,build_π _ _ a ha,build_π _ _ a ha,sub_self]

theorem double (d : (⋀[ℤ]^2 (Additive Fˣ)) →+ W)
    (hd : ∀ a, d (bot F a) = (2:ℤ) • b a) (i : ℕ) :
    ∃ f : B F (globalValues F) i →+ (altData F b i).B,
      (∀ a, a ≠ 0 ∧ a ≠ 1 → f (s F (globalValues F) i a) = (2:ℤ) • (altData F b i).s a) ∧
      (∀ x, δ F (globalValues F) i x = 0 → (altData F b i).δ (f x) = 0) ∧
      ∀ x, (altData F b i).π (f x) = (2:ℤ) • π F (globalValues F) i x := by
  induction i with
  | zero => exact double_build F (bot F) b (globalValues F 0) d (fun a _ => hd a)
  | succ i ih =>
    obtain ⟨f,hf,_,_⟩ := ih
    let D := (TensorProduct.map f.toIntLinearMap
      (LinearMap.id : Additive Fˣ →ₗ[ℤ] Additive Fˣ)).toAddMonoidHom
    apply double_build F (fun a => s F (globalValues F) i a ⊗ₜ[ℤ] logZ F a)
      (fun a => (altData F b i).s a ⊗ₜ[ℤ] logZ F a) (globalValues F (i+1)) D
    intro a ha
    change f (s F (globalValues F) i a) ⊗ₜ[ℤ] logZ F a = _
    rw [hf a ha,TensorProduct.smul_tmul']

end BBDR
#print axioms BBDR.altData
#print axioms BBDR.double_build
#print axioms BBDR.double
