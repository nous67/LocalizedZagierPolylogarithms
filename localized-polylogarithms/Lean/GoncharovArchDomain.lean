import GoncharovArchOmega

/-!
# Connectedness of the archimedean domain

At a real place take the open real interval from zero to one inside
the complex line. At a complex place remove the two points zero and
one from the plane. The product is preconnected and stable under
reflection about one half.
-/
noncomputable section
open NumberField
open scoped Classical
namespace GoncharovArch

variable (F : Type) [Field F]

theorem omega_real (p : Ambient F) (hp : p ∈ Ω F) (σ : InfinitePlace F)
    (hσ : σ.IsReal) : (p σ).im = 0 ∧ 0 < (p σ).re ∧ (p σ).re < 1 :=
  by simpa only [if_pos hσ] using hp σ

theorem omega_im (p : Ambient F) (hp : p ∈ Ω F) (σ : InfinitePlace F)
    (hσ : σ.IsReal) : (p σ).im = 0 :=
  (omega_real F p hp σ hσ).1

theorem omega_ne (p : Ambient F) (hp : p ∈ Ω F) (σ : InfinitePlace F) :
    p σ ≠ 0 ∧ p σ ≠ 1 := by
  by_cases hσ : σ.IsReal
  · obtain ⟨_,hl,hr⟩ := omega_real F p hp σ hσ
    constructor
    · intro h
      simp [h] at hl
    · intro h
      simp [h] at hr
  · simpa only [if_neg hσ] using hp σ

theorem omega_flip (p : Ambient F) (hp : p ∈ Ω F) : (fun σ => 1-p σ) ∈ Ω F := by
  intro σ
  by_cases hσ : σ.IsReal
  · obtain ⟨hi,hl,hr⟩ := omega_real F p hp σ hσ
    rw [if_pos hσ,Complex.sub_im,Complex.one_im,hi,sub_zero,Complex.sub_re,Complex.one_re]
    exact ⟨rfl,sub_pos.mpr hr,sub_lt_self _ hl⟩
  · obtain ⟨hl,hr⟩ := omega_ne F p hp σ
    rw [if_neg hσ]
    exact ⟨sub_ne_zero.mpr hr.symm,by simpa using hl⟩

theorem omega_mem (x : F) (h0 : x ≠ 0) (h1 : x ≠ 1)
    (h : ∀ σ : InfinitePlace F, σ.IsReal →
      0 < (σ.embedding x).re ∧ (σ.embedding x).re < 1) : emb F x ∈ Ω F := by
  intro σ
  by_cases hσ : σ.IsReal
  · rw [if_pos hσ]
    refine ⟨?_,h σ hσ⟩
    change (σ.embedding x).im = 0
    rw [← InfinitePlace.embedding_of_isReal_apply hσ,Complex.ofReal_im]
  · rw [if_neg hσ]
    exact ⟨(map_ne_zero σ.embedding).mpr h0,
      fun he => h1 (σ.embedding.injective (he.trans (map_one σ.embedding).symm))⟩

theorem omega_mid [NumberField F] : emb F (1/2) ∈ Ω F := by
  apply omega_mem F _ (by norm_num) (by norm_num)
  intro σ _
  rw [map_div₀,map_one,map_ofNat]
  norm_num [div_eq_mul_inv,Complex.inv_re,Complex.normSq_apply]

private theorem real_interval_connected :
    IsPreconnected {z : ℂ | z.im = 0 ∧ 0 < z.re ∧ z.re < 1} := by
  have he : {z : ℂ | z.im = 0 ∧ 0 < z.re ∧ z.re < 1} =
      Complex.ofReal '' Set.Ioo (0:ℝ) 1 := by
    ext z
    constructor
    · rintro ⟨hi,h⟩
      exact ⟨z.re,h,by apply Complex.ext <;> simp [hi]⟩
    · rintro ⟨r,hr,rfl⟩
      exact ⟨Complex.ofReal_im _,hr⟩
  rw [he]
  exact isPreconnected_Ioo.image _ Complex.continuous_ofReal.continuousOn

private theorem punctured_connected : IsPreconnected {z : ℂ | z ≠ 0 ∧ z ≠ 1} := by
  have hr : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat
  have hf : ({0,1} : Set ℂ).Finite := (Set.finite_singleton _).insert _
  have hc := (hf.countable.isConnected_compl_of_one_lt_rank hr).isPreconnected
  have he : {z : ℂ | z ≠ 0 ∧ z ≠ 1} = ({0,1} : Set ℂ)ᶜ := by ext; simp
  rwa [he]

theorem omega_connected : IsPreconnected (Ω F) := by
  let U : InfinitePlace F → Set ℂ := fun σ =>
    {z | if σ.IsReal then z.im = 0 ∧ 0 < z.re ∧ z.re < 1 else z ≠ 0 ∧ z ≠ 1}
  have he : Ω F = Set.univ.pi U := by ext p; simp [Ω,Set.mem_pi,U]
  rw [he]
  apply isPreconnected_univ_pi
  intro σ
  by_cases hσ : σ.IsReal
  · simpa only [U,if_pos hσ] using real_interval_connected
  · simpa only [U,if_neg hσ] using punctured_connected

end GoncharovArch
open GoncharovArch
#print axioms omega_real
#print axioms omega_im
#print axioms omega_ne
#print axioms omega_flip
#print axioms omega_mem
#print axioms omega_mid
#print axioms omega_connected
