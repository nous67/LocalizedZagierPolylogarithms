import LocalizationBoxes

/-!
Prime powers in the three coefficients give the directions (1,0),
(0,1) and (-1,-1). A coordinate outside s is a free unit direction.
The enlarged set J may include all primes of norm two. It is enough
to have one common base point per prescribed set of primes.
-/
noncomputable section
open scoped Classical
namespace ArithmeticLocalization
variable {ι A K R : Type} {n : ℕ}
set_option maxHeartbeats 800000

inductive Branch
  | first
  | second
  | denominator

def along : Branch → ℝ → ℝ × ℝ
  | .first, r => (r,0)
  | .second, r => (0,r)
  | .denominator, r => (-r,-r)

def coords (s J : Finset ι) (b : ι → Branch) (u : Point ι) (i : ι) : ℝ × ℝ :=
  if i ∈ s then
    if i ∈ J then along (b i) (u (.inl i)) else 0
  else (u (.inl i),u (.inr i))

/-- Only the first parameter at a prime is used. A unit index needs
both parameters. -/
def directions (s J : Finset ι) (b : ι → Branch) : Point ι →ₗ[ℝ] Point ι where
  toFun u := flatten (coords s J b u)
  map_add' u v := by
    funext i
    cases i with
    | inl i | inr i =>
      by_cases h : i ∈ s <;> by_cases e : i ∈ J <;> cases hb : b i <;>
        simp [flatten,coords,h,e,hb,along,add_comm]
  map_smul' c u := by
    funext i
    cases i with
    | inl i | inr i =>
      by_cases h : i ∈ s <;> by_cases e : i ∈ J <;> cases hb : b i <;>
        simp [flatten,coords,h,e,hb,along]

theorem direction_at (s J : Finset ι) (i : ι) (x y : ℝ × ℝ)
    (hx : allowed s i x) (hy : i ∈ J → y = 0)
    (he : i ∈ s → i ∉ J → x = y) :
    ∃ (b : Branch) (u v : ℝ),
      x = y + (if i ∈ s then if i ∈ J then along b u else 0 else (u,v)) := by
  by_cases h : i ∈ s
  · by_cases e : i ∈ J
    · simp only [if_pos h,if_pos e,hy e,zero_add]
      rcases hx h with h₁|h₂|h₃
      · exact ⟨.second,x.2,0,Prod.ext h₁ rfl⟩
      · exact ⟨.first,x.1,0,Prod.ext rfl h₂⟩
      · exact ⟨.denominator,-x.2,0,by ext <;> simp [along,h₃]⟩
    · exact ⟨.first,0,0,by simp [h,e,he h e]⟩
  · exact ⟨.first,x.1-y.1,x.2-y.2,by ext <;> simp [h]⟩

/-- The union over choices of prime directions contains the whole
allowed face anchored at y, even when J is larger than t ∩ s. -/
theorem direction_face {s J t : Finset ι} (ht : t ∩ s ⊆ J) {y : ι → ℝ × ℝ}
    (hy : ∀ i ∈ J, y i = 0) {x : ι → ℝ × ℝ} (hx : ∀ i, allowed s i (x i))
    (he : ∀ i ∉ t, x i = y i) :
    ∃ (b : ι → Branch) (u : Point ι),
      flatten x = flatten y + directions s J b u := by
  choose b u v hv using fun i => direction_at s J i (x i) (y i) (hx i) (hy i)
    (fun hs hj => he i (fun hi => hj (ht (Finset.mem_inter.mpr ⟨hi,hs⟩))))
  refine ⟨b,Sum.elim u v,?_⟩
  funext k
  cases k with
  | inl i => exact congrArg Prod.fst (hv i)
  | inr i => exact congrArg Prod.snd (hv i)

def PaddedGrids (D : Samples ι A K R) (s : Finset ι) (n : ℕ) : Prop :=
  ∀ t : Finset ι, t ⊆ s → t.card ≤ n →
    ∃ (J : Finset ι) (y : ι → ℝ × ℝ), t ⊆ J ∧ J ⊆ s ∧
      (∀ i, allowed s i (y i)) ∧ (∀ i ∈ J, y i = 0) ∧
      ∀ b : ι → Branch, Padded n (seeds D n) (flatten y) (directions s J b)

theorem PaddedGrids.covers [Fintype ι] {D : Samples ι A K R} {s : Finset ι}
    (h : PaddedGrids D s n) : Covers D s n := by
  intro t ht
  obtain ⟨J,y,hJ,_,hy,hzero,hp⟩ := h (t ∩ s) Finset.inter_subset_right
    ((Finset.card_le_card Finset.inter_subset_left).trans ht)
  refine ⟨y,hy,fun x hx he => ?_⟩
  obtain ⟨b,u,e⟩ := direction_face hJ hzero hx he
  rw [e]
  exact (hp b).reach u

theorem exact_of_padded [Fintype ι] {D : Samples ι A K R} {s : Finset ι}
    (hz : ∀ a, locus s (D.z a)) (h : PaddedGrids D s n) : Exact D s n :=
  exact_of_grids hz h.covers

end ArithmeticLocalization
#print axioms ArithmeticLocalization.direction_face
#print axioms ArithmeticLocalization.PaddedGrids.covers
#print axioms ArithmeticLocalization.exact_of_padded
