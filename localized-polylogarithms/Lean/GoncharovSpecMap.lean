import GoncharovSpecNormalize

/-! # Specialization on the affine quotient in weights at least two -/
noncomputable section
open scoped Classical
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 1800000
variable {K k : Type*} [Field K] [Field k]
  {O : ValuationSubring K} (r : O →+* k)

theorem word_map (L : List K) (c t : K) (hc : c ≠ 0) :
    word r (L.map (fun x => c*x+t)) = word r L := by
  obtain ⟨m,u,h⟩ := exists_normal r (L.map (fun x => c*x+t))
  have he (x : K) : m*(c*x+t)+u = (m*c)*x+(m*t+u) := by ring
  have h' : Normal r L (m*c) (m*t+u) := by
    refine ⟨mul_ne_zero h.unit hc,fun x hx => ?_,fun hf => ?_⟩
    · rw [← he]
      exact h.integral _ (List.mem_map_of_mem hx)
    · have h₀ : Flat (L.map (fun x => c*x+t)) (fun x => res r (m*x+u)) := by
        intro x hx y hy
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
        simpa only [he] using hf a ha b hb
      intro x hx y hy
      exact mul_left_cancel₀ hc (add_right_cancel (show c*x+t = c*y+t from
        h.separates h₀ _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem hy)))
  rw [word_normal r h,word_normal r h']
  simp only [reduced,List.map_map,Function.comp_def,he]

theorem word_rotate (L : List K) (j : ℕ) : word r (L.rotate j) = word r L := by
  obtain ⟨m,t,h⟩ := exists_normal r L
  have h' : Normal r (L.rotate j) m t := by
    refine ⟨h.unit,?_,?_⟩
    · simpa using h.integral
    · simpa [Flat] using h.separates
  rw [word_normal r h',word_normal r h,reduced,reduced,List.map_rotate,cyclic _ (basic_le_Arel k)]

theorem word_low (L : List K) (hl : L.length ≤ 2) : word r L = 0 := by
  obtain ⟨m,t,h⟩ := exists_normal r L
  rw [word_normal r h,reduced,low _ le_rfl _ (by simpa using hl)]

theorem cor_const {X : Type*} (L : List X) (a : k) :
    cor (Arel k) (L.map (fun _ => a)) = 0 := by
  have h : cor (Arel k) (L.map (fun _ => (0:k))) = 0 := by
    have he : readList (fun _ => (1:kˣ)) (L.map (fun _ => (none : Vertex))) =
        L.map (fun _ => (0:k)) := by rw [readList,List.map_map]; rfl
    rw [← he]
    apply sparse _ (basic_le_Arel k)
    simp [nz]
  simpa only [List.map_map,Function.comp_def,zero_add,h] using
    (translate _ (le_refl (Arel k)) a (L.map (fun _ => (0:k))))

theorem sparse_map (f : K → k) (e : ℕ → Kˣ) (L : List Vertex) (hl : nz L < 2) :
    cor (Arel k) ((readList e L).map f) = 0 := by
  let d : ℕ → k := fun j => f (e j) - f 0
  let e' : ℕ → kˣ := fun j => if h : d j = 0 then 1 else Units.mk0 _ h
  let g : Vertex → Vertex := fun v => v.bind fun j => if d j = 0 then none else some j
  have he : (fun x => f x - f 0) ∘ label e = label e' ∘ g := by
    funext v
    cases v with
    | none => simp [label,g]
    | some j =>
      change d j = label e' (if d j = 0 then none else some j)
      by_cases h : d j = 0 <;> simp [h,label,e']
  have hn (M : List Vertex) : nz (M.map g) ≤ nz M := by
    induction M with
    | nil => simp [nz]
    | cons v M ih =>
      cases v with
      | none => simpa [nz,g] using ih
      | some j =>
        change (M.map g |>.filter Option.isSome).length ≤ (M.filter Option.isSome).length at ih
        by_cases h : d j = 0 <;> simp [nz,g,h] at * <;> omega
  rw [← translate _ (le_refl (Arel k)) (-f 0),List.map_map]
  rw [show ((fun x => x + -f 0) ∘ f) = (fun x => f x - f 0) by funext x; simp [sub_eq_add_neg]]
  rw [readList,List.map_map,he,← List.map_map]
  exact sparse _ (basic_le_Arel k) e' _ (lt_of_le_of_lt (hn L) hl)

theorem word_sparse (e : ℕ → Kˣ) (L : List Vertex) (hl : nz L < 2) :
    word r (readList e L) = 0 := by
  obtain ⟨m,t,h⟩ := exists_normal r (readList e L)
  rw [word_normal r h]
  exact sparse_map _ e L hl

theorem word_ker : Arel K ≤ LinearMap.ker (Finsupp.linearCombination ℚ (word r)) := by
  have h (L : List K) : Finsupp.linearCombination ℚ (word r) (symbol L) = word r L := by
    rw [symbol,Finsupp.linearCombination_single,one_smul]
  refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · intro x hx
    change Finsupp.linearCombination ℚ (word r) x = 0
    change Rel K x at hx
    cases hx with
    | cyclic L j => rw [map_sub,h,h,word_rotate,sub_self]
    | scale c L hl =>
      have he := word_map r L c 0 c.ne_zero
      rw [map_sub,h,h,sub_eq_zero]
      simpa using he
    | sparse e L hl => rw [h,word_sparse r e L hl]
  · intro x hx
    change Finsupp.linearCombination ℚ (word r) x = 0
    change AffineRel K x at hx
    cases hx with
    | low L hl => rw [h,word_low r L hl]
    | shift t L =>
      rw [map_sub,h,h,sub_eq_zero]
      simpa using word_map r L 1 t one_ne_zero

def sp : Space (Arel K) →ₗ[ℚ] Space (Arel k) :=
  (Arel K).liftQ (Finsupp.linearCombination ℚ (word r)) (word_ker r)

@[simp] theorem sp_cor (L : List K) : sp r (cor (Arel K) L) = word r L := by
  rw [sp,cor,Submodule.mkQ_apply,Submodule.liftQ_apply,symbol,
    Finsupp.linearCombination_single,one_smul]

theorem sp_weights (n : ℕ) :
    (affine K).weights n ≤ ((affine k).weights n).comap (sp r) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨e,L,hL,rfl⟩
  change sp r (cor (Arel K) (readList e L)) ∈ (affine k).weights n
  obtain ⟨m,t,h⟩ := exists_normal r (readList e L)
  rw [sp_cor,word_normal r h,reduced]
  exact (affine k).cor_mem_weights (by simpa only [readList,List.length_map] using hL)

end GoncharovCut.Presentation.Spec
#print axioms GoncharovCut.Presentation.Spec.word_map
#print axioms GoncharovCut.Presentation.Spec.word_rotate
#print axioms GoncharovCut.Presentation.Spec.word_ker
#print axioms GoncharovCut.Presentation.Spec.sp_cor
#print axioms GoncharovCut.Presentation.Spec.sp_weights
