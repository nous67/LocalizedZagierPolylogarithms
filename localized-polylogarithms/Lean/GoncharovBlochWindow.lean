import GoncharovBlochFree
import GoncharovArchFinal
import ZagierLocalData

/-!
# Local generators for the rational five-term quotient

Rigidity applies to the symbol map modulo the span of the window.
Clearing denominators then gives integral representatives of positive
multiples, with every argument remaining inside the original window.
-/
noncomputable section
open Goncharov GoncharovDilogr PeriodCriterion ZagierIntegral
open scoped Classical
namespace GoncharovBloch
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 3600
variable (F : Type) [Field F] [NumberField F]

theorem window_span (η : ℝ) (hη : 0 < η) :
    Submodule.span ℚ (Set.range (fun x : Points F η => symbol F x.val)) = ⊤ := by
  let S := Submodule.span ℚ (Set.range (fun x : Points F η => symbol F x.val))
  let f : F → Pre F ⧸ S := fun x => S.mkQ (symbol F x)
  have hf : FiveRelation f := by
    intro x y hx hx' hy hy' hxy
    simpa only [f,map_sub,map_add,map_zero] using
      congrArg S.mkQ (symbol_five F x y hx hx' hy hy' hxy)
  have hz (x : F) (hx : region F η x) : f x = 0 := by
    change S.mkQ (symbol F x) = 0
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    apply Submodule.subset_span
    exact ⟨⟨x,hx⟩,rfl⟩
  have hall : f = 0 := GoncharovArch.rigidity F f η hη hf hz
    (by unfold f; rw [symbol_zero,map_zero]) (by unfold f; rw [symbol_one,map_zero])
  apply top_unique
  rw [← symbol_span F]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  exact (Submodule.Quotient.mk_eq_zero S).mp
    (show S.mkQ (symbol F x) = 0 from congrFun hall x)

def toPre : FormalZ F →+ Pre F :=
  (Finsupp.linearCombination ℤ (fun a : Args F => symbol F a.val)).toAddMonoidHom

omit [NumberField F] in
theorem toPre_single (a : Args F) :
    toPre F (Finsupp.single a 1) = symbol F a.val := by
  change Finsupp.linearCombination ℤ (fun a : Args F => symbol F a.val)
    (Finsupp.single a 1) = _
  rw [Finsupp.linearCombination_single,one_smul]

theorem clear_window (η : ℝ) (hη : 0 < η) (y : Pre F) :
    ∃ (z : FormalZ F) (n : ℕ), 0 < n ∧ Supported F η z ∧ toPre F z = (n:ℚ) • y := by
  have hy : y ∈ Submodule.span ℚ (Set.range (fun x : Points F η => symbol F x.val)) := by
    rw [window_span F η hη]
    exact Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x,rfl⟩ := hy
    let a : Args F := ⟨x.val,ZagierSpan.excludes F x.property⟩
    refine ⟨Finsupp.single a 1,1,one_pos,supported_single F η a x.property,?_⟩
    rw [toPre_single,Nat.cast_one,one_smul]
  | zero =>
    exact ⟨0,1,one_pos,(supportGroup F η).zero_mem,by rw [map_zero,smul_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨z,m,hm,hz,he⟩ := hx
    obtain ⟨w,n,hn,hw,hf⟩ := hy
    let z' : supportGroup F η := ⟨z,hz⟩
    let w' : supportGroup F η := ⟨w,hw⟩
    refine ⟨n • z + m • w,m*n,Nat.mul_pos hm hn,(n • z' + m • w').property,?_⟩
    rw [map_add,map_nsmul,map_nsmul,he,hf,← Nat.cast_smul_eq_nsmul ℚ,
      ← Nat.cast_smul_eq_nsmul ℚ,smul_smul,smul_smul,Nat.cast_mul,smul_add,mul_comm (n:ℚ)]
  | smul r x _ hx =>
    obtain ⟨z,n,hn,hz,he⟩ := hx
    let z' : supportGroup F η := ⟨z,hz⟩
    refine ⟨r.num • z,n*r.den,Nat.mul_pos hn r.den_pos,(r.num • z').property,?_⟩
    have hr : (r.num : ℚ) = r * (r.den : ℚ) :=
      (div_eq_iff (Nat.cast_ne_zero.mpr r.den_ne_zero)).mp r.num_div_den
    rw [map_zsmul,he,← Int.cast_smul_eq_zsmul ℚ,smul_smul,Nat.cast_mul,smul_smul,hr]
    congr 1
    ring

end GoncharovBloch
#print axioms GoncharovBloch.window_span
#print axioms GoncharovBloch.toPre_single
#print axioms GoncharovBloch.clear_window
