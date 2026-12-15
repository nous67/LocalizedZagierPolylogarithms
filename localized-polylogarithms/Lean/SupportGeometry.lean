import SliceMollifyCenter
import SliceTopComparison

/-!
# A linear family with prescribed labels and prescribed totals

Choose one reserve outside the prescribed labels in each block. Changing
those reserves gives a continuous linear right inverse for the three
totals. After subtracting this correction from the displacement of an
arbitrary target, the remaining displacement has zero totals.
-/

noncomputable section
open DirectLabels SliceTop Finset Filter
open scoped Classical Topology

deriving instance Fintype for SliceTop.Face

namespace SupportGeometry
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 170000

variable {C E : Type} [Fintype C] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N m : ℕ}

/-- The three sums in face order. -/
def H (G : Groups C m) : (C → E) →ₗ[ℝ] (Face → E) where
  toFun z
    | .a => ∑ j ∈ G.a, z j
    | .b => ∑ j ∈ G.b, z j
    | .c => ∑ j ∈ G.c, z j
  map_add' z w := by funext i; cases i <;> simp [sum_add_distrib]
  map_smul' s z := by funext i; cases i <;> simp [smul_sum]

@[simp] theorem H_a (G : Groups C m) (z : C → E) :
    H G z .a = ∑ i ∈ G.a, z i := rfl
@[simp] theorem H_b (G : Groups C m) (z : C → E) :
    H G z .b = ∑ i ∈ G.b, z i := rfl
@[simp] theorem H_c (G : Groups C m) (z : C → E) :
    H G z .c = ∑ i ∈ G.c, z i := rfl

/-- Change only the three reserved labels. -/
def fill (a b c : C) : (Face → E) →ₗ[ℝ] (C → E) where
  toFun h i := if i = a then h .a else if i = b then h .b else if i = c then h .c else 0
  map_add' h k := by funext i; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' s h := by funext i; simp only [Pi.smul_apply,RingHom.id_apply]; split_ifs <;> simp

omit [Fintype C] in
theorem fill_continuous (a b c : C) : Continuous (fill (E:=E) a b c) := by
  apply continuous_pi
  intro i
  change Continuous (fun h : Face → E =>
    if i = a then h .a else if i = b then h .b else if i = c then h .c else 0)
  split_ifs <;> fun_prop

theorem fill_norm (a b c : C) (h : Face → E) : ‖fill a b c h‖ ≤ ‖h‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  change ‖if i = a then h .a else if i = b then h .b else if i = c then h .c else 0‖ ≤ ‖h‖
  split_ifs <;> first | exact norm_le_pi_norm h _ | simp

variable (G : Groups C (4*N+2)) (T : Finset C)

theorem fill_sums {a b c : C} (ha : a ∈ G.a) (hb : b ∈ G.b) (hc : c ∈ G.c)
    (h : Face → E) : H G (fill a b c h) = h := by
  have he : fill a b c h = SliceMollify.repair G a b c 0 (h .a) (h .b) (h .c) := by
    funext i
    simp [fill,SliceMollify.repair]
  rw [he]
  obtain ⟨h₁,h₂,h₃⟩ := SliceMollify.repair_sums G ha hb hc 0 (h .a) (h .b) (h .c)
  funext j
  cases j
  · exact h₁
  · exact h₂
  · exact h₃

theorem right_inverse (hT : T.card ≤ N) :
    ∃ L : (Face → E) →ₗ[ℝ] (C → E), Continuous L ∧
      (∀ h, ‖L h‖ ≤ ‖h‖) ∧ (∀ h, ∀ i ∈ T, L h i = 0) ∧ ∀ h, H G (L h) = h := by
  obtain ⟨⟨a,ha,ha'⟩,⟨b,hb,hb'⟩,⟨c,hc,hc'⟩⟩ := SliceMollify.reserves G T hT
  refine ⟨fill a b c,fill_continuous a b c,fill_norm a b c,?_,fill_sums G ha hb hc⟩
  intro h i hi
  have h₁ : i ≠ a := fun e => ha' (e ▸ hi)
  have h₂ : i ≠ b := fun e => hb' (e ▸ hi)
  have h₃ : i ≠ c := fun e => hc' (e ▸ hi)
  simp [fill,h₁,h₂,h₃]

theorem decompose (hT : T.card ≤ N)
    (u : C → E) (hu : ∀ i ∈ T, ‖u i‖ ≤ 1) (z : C → E) (hz : ∀ i ∈ T, z i = u i) :
    ∃ (c v : C → E) (L : (Face → E) →ₗ[ℝ] (C → E)),
      (∀ i ∈ T, c i = u i) ∧ (∀ i ∉ T, ‖c i‖ < 1/3) ∧ H G c = 0 ∧
      Continuous L ∧ (∀ h, ‖L h‖ ≤ ‖h‖) ∧ (∀ h, ∀ i ∈ T, L h i = 0) ∧ (∀ h, H G (L h) = h) ∧
      v = z - c - L (H G z) ∧ (∀ i ∈ T, v i = 0) ∧ H G v = 0 := by
  obtain ⟨c,hc,hb,ha₁,hb₁,hc₁⟩ := SliceMollify.center_third G T hT u hu
  obtain ⟨L,hL,hn,hzero,hs⟩ := right_inverse (E:=E) G T hT
  have hsum : H G c = 0 := by
    funext j
    cases j
    · exact ha₁
    · exact hb₁
    · exact hc₁
  refine ⟨c,z-c-L (H G z),L,hc,hb,hsum,hL,hn,hzero,hs,rfl,?_,?_⟩
  · intro i hi
    simp only [Pi.sub_apply,hz i hi,hc i hi,hzero _ i hi,sub_self]
  · rw [map_sub,map_sub,hsum,hs,sub_zero,sub_self]

/-- A chart interpolating from an interior center to an arbitrary target
while the three sums vary independently. -/
theorem realize (hT : T.card ≤ N)
    (u : C → E) (hu : ∀ i ∈ T, ‖u i‖ ≤ 1) (z : C → E) (hz : ∀ i ∈ T, z i = u i) :
    ∃ (c v : C → E) (L : (Face → E) →ₗ[ℝ] (C → E)),
      (∀ (s : ℝ) (h : Face → E), ∀ i ∈ T, (c + s • v + L h) i = u i) ∧
      (∀ (s : ℝ) (h : Face → E), H G (c + s • v + L h) = h) ∧
      (∀ᶠ p : ℝ × (Face → E) in 𝓝 0, ∀ i ∉ T, ‖(c + p.1 • v + L p.2) i‖ < 1/2) ∧
      c + (1:ℝ) • v + L (H G z) = z := by
  obtain ⟨c,v,L,hc,hb,hsum,hL,_,hzero,hs,he,hv,hvsum⟩ := decompose G T hT u hu z hz
  refine ⟨c,v,L,?_,?_,?_,?_⟩
  · intro s h i hi
    simp [hc i hi,hv i hi,hzero h i hi]
  · intro s h
    rw [map_add,map_add,map_smul,hsum,hvsum,hs,smul_zero,zero_add,zero_add]
  · apply eventually_all.mpr
    intro i
    by_cases hi : i ∈ T
    · simp [hi]
    have hcont : Continuous (fun p : ℝ × (Face → E) => ‖(c + p.1 • v + L p.2) i‖) := by
      fun_prop
    have hh : ‖c i‖ < 1/2 := (hb i hi).trans (by norm_num)
    have hsmall := hcont.continuousAt (x:=0) |>.eventually_lt
      (continuousAt_const (y:=(1:ℝ)/2)) (by simpa using hh)
    exact hsmall.mono (fun _ h _ => h)
  · rw [one_smul,he]
    abel

end SupportGeometry
#print axioms SupportGeometry.right_inverse
#print axioms SupportGeometry.decompose
#print axioms SupportGeometry.realize
