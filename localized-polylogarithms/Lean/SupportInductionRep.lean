import SupportTensorExternal
import SupportTensorVanish

/-!
# Grouping representations by support

A column is a function equal on the cube to a sum indexed by all
permitted supports. The separate column lemma allows the original
summation index to depend on the output coordinate, and permits repeated
supports. The grouped functions are defined on the whole ambient space.
-/
noncomputable section
open Finset Metric Filter SupportTensor SupportDifference
open scoped Topology Classical
namespace SupportInduction
set_option maxHeartbeats 1600000

def supports (I : Type) [Fintype I] (m : ℕ) : Finset (Finset I) :=
  univ.filter fun T => T.card ≤ m

variable {I D J : Type} [Fintype I] [Fintype D] {r : ℝ} {n : ℕ}

@[simp] theorem mem_supports {T : Finset I} : T ∈ supports I n ↔ T.card ≤ n := by
  simp [supports]

@[simp] theorem supports_zero : supports I 0 = {∅} := by
  ext T
  simp

def Column (r : ℝ) (n : ℕ) (g : Space I D → ℝ) : Prop :=
  ∃ f : Finset I → Space I D → ℝ, (∀ T, Piece T r (f T)) ∧
    ∀ x ∈ ball 0 r, g x = ∑ T ∈ supports I n, f T x

def Rep (r : ℝ) (n : ℕ) (g : J → Space I D → ℝ) : Prop :=
  ∃ f : Finset I → J → Space I D → ℝ, (∀ T j, Piece T r (f T j)) ∧
    ∀ x ∈ ball 0 r, ∀ j, g j x = ∑ T ∈ supports I n, f T j x

theorem Column.piece {T : Finset I} {f : Space I D → ℝ}
    (hf : Piece T r f) (hT : T.card ≤ n) : Column r n f := by
  refine ⟨fun U => if U = T then f else 0,?_,?_⟩
  · intro U
    change Piece U r (if U = T then f else 0)
    split
    · subst U; exact hf
    · exact Piece.zero
  · intro x _
    rw [sum_eq_single_of_mem T (mem_supports.mpr hT)]
    · simp
    · intro U _ hu
      simp [hu]

theorem Column.sum {α : Type*} (s : Finset α) (f : α → Space I D → ℝ)
    (hf : ∀ a ∈ s, Column r n (f a)) :
    Column r n (∑ a ∈ s, f a) := by
  choose g hg he using fun a : ↥s => hf a a.property
  refine ⟨fun T => ∑ a : ↥s, g a T,fun T => Piece.sum _ _ (fun a _ => hg a T),?_⟩
  intro x hx
  simp only [Finset.sum_apply]
  rw [← Finset.sum_coe_sort s (fun a => f a x),sum_comm (s:=supports I n)]
  exact sum_congr rfl fun a _ => he a x hx

theorem Column.congr {f g : Space I D → ℝ} (hf : Column r n f)
    (he : ∀ x ∈ ball 0 r, g x = f x) : Column r n g := by
  obtain ⟨p,hp,hf⟩ := hf
  exact ⟨p,hp,fun x hx => (he x hx).trans (hf x hx)⟩

theorem Column.of_sum {α : Type*} (s : Finset α) (T : α → Finset I) (f : α → Space I D → ℝ)
    (hT : ∀ a ∈ s, (T a).card ≤ n) (hf : ∀ a ∈ s, Piece (T a) r (f a))
    {g : Space I D → ℝ} (he : ∀ x ∈ ball 0 r, g x = ∑ a ∈ s, f a x) :
    Column r n g :=
  (Column.sum s f (fun a ha => Column.piece (hf a ha) (hT a ha))).congr
    (fun x hx => (he x hx).trans (Finset.sum_apply _ _ _).symm)

theorem Rep.of_columns {g : J → Space I D → ℝ} (h : ∀ j, Column r n (g j)) : Rep r n g := by
  choose f hf he using h
  exact ⟨fun T j => f j T,fun T j => hf j T,fun x hx j => he j x hx⟩

theorem Rep.column {g : J → Space I D → ℝ} (h : Rep r n g) (j : J) : Column r n (g j) := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨fun T => f T j,fun T => hf T j,fun x hx => he x hx j⟩

theorem Rep.of_sum {α : Type*} (s : Finset α) (T : α → Finset I)
    (f : α → J → Space I D → ℝ) (hT : ∀ a ∈ s, (T a).card ≤ n)
    (hf : ∀ a ∈ s, ∀ j, Piece (T a) r (f a j))
    {g : J → Space I D → ℝ} (he : ∀ x ∈ ball 0 r, ∀ j, g j x = ∑ a ∈ s, f a j x) :
    Rep r n g :=
  Rep.of_columns fun j => Column.of_sum s T (fun a => f a j) hT
    (fun a ha => hf a ha j) (fun x hx => he x hx j)

theorem Rep.sum {α : Type*} (s : Finset α) (f : α → J → Space I D → ℝ)
    (hf : ∀ a ∈ s, Rep r n (f a)) : Rep r n (∑ a ∈ s, f a) := by
  apply Rep.of_columns
  intro j
  rw [Finset.sum_apply]
  exact Column.sum s _ fun a ha => (hf a ha).column j

variable [Fintype J]

/-- A single bound applies to every summand, including when either index
is empty. The next induction level may choose a different bound. -/
theorem external (f : Finset I → J → Space I D → ℝ) (hf : ∀ T j, Piece T r (f T j)) :
    ∃ d : ℕ, ∀ T j, External T d (f T j) := by
  choose e he using fun T j => (hf T j).external
  let d := (univ : Finset (Finset I × J)).sup fun p => e p.1 p.2
  exact ⟨d,fun T j => he T j d (le_sup (f:=fun p : Finset I × J => e p.1 p.2)
    (mem_univ (T,j)))⟩

variable [DecidableEq I]

def Base (w : Space I D → J → ℝ) (ok : Space I D → Prop) (r : ℝ) : Prop :=
  ∀ g : J → Space I D → ℝ, (∀ j, Piece ∅ r (g j)) →
    (∀ x ∈ ball 0 r, ok x → ∑ j, w x j * g j x = 0) →
    ∀ x ∈ ball 0 r, ∀ j, g j x = 0

def Elim (w : Space I D → J → ℝ) (ok : Space I D → Prop) (r : ℝ) (n : ℕ) : Prop :=
  ∀ T : Finset I, 0 < T.card → T.card ≤ n →
    ∀ f : Finset I → J → Space I D → ℝ, (∀ U j, Piece U r (f U j)) →
    (∀ x ∈ ball 0 r, ok x → ∑ j, w x j * (∑ U ∈ supports I T.card, f U j x) = 0) →
    ∀ j, ∃ M : ℕ, ∀ x ∈ ball 0 r, ∀ᶠ p : Space I D × Space I D in 𝓝 (x,0),
      product (pureMoves T p.2 (M+1)) (f T j) p.1 = 0

end SupportInduction
#print axioms SupportInduction.Column.of_sum
#print axioms SupportInduction.Rep.of_sum
#print axioms SupportInduction.Rep.sum
#print axioms SupportInduction.external
