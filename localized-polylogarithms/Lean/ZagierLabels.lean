import SymbolRows
import PeriodCriterion

/-!
# Lower coefficients, including integral additive evaluations

A map additive in the value of a product label is evaluated by first
holding that argument fixed and then choosing its value by indicators.
The cost is one more coordinate. This needs no real vector structure on
the group being evaluated.
-/
noncomputable section
open Finset Module
open scoped Classical
namespace ZagierLabels
set_option maxHeartbeats 1900000
variable {I X J : Type} {α : I → Type} [Fintype J]
    {π : X → ∀ i, α i} {f : X → J → ℝ} {n : ℕ}

def Rep (π : X → ∀ i, α i) (f : X → J → ℝ) (n : ℕ) (g : X → ℝ) : Prop :=
  ∃ H : J → (∀ i, α i) → ℝ, (∀ j, H j ∈ SymbolRows.small α n) ∧
    ∀ x, g x = ∑ j, f x j * H j (π x)

theorem Rep.zero : Rep π f n (fun _ => 0) :=
  ⟨fun _ _ => 0,fun _ => SymbolRows.constant _ _ _,fun _ => by simp⟩

theorem Rep.single (j : J) (a : ℝ) : Rep π f n (fun x => f x j * a) := by
  refine ⟨fun k _ => if k = j then a else 0,fun _ => SymbolRows.constant _ _ _,?_⟩
  intro x
  simp [mul_ite]

theorem Rep.add {g h : X → ℝ} (u : Rep π f n g) (v : Rep π f n h) :
    Rep π f n (fun x => g x + h x) := by
  obtain ⟨G,hG,eG⟩ := u
  obtain ⟨H,hH,eH⟩ := v
  refine ⟨fun j => G j + H j,fun j => Submodule.add_mem _ (hG j) (hH j),?_⟩
  intro x
  simp only [Pi.add_apply,mul_add,sum_add_distrib,eG,eH]

theorem Rep.sum {β : Type} (s : Finset β) (g : β → X → ℝ)
    (h : ∀ b, Rep π f n (g b)) : Rep π f n (fun x => ∑ b ∈ s, g b x) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Rep.zero
  | insert b s hb ih => simp only [sum_insert hb]; exact (h b).add ih

theorem mono_small {g : (∀ i, α i) → ℝ} (hg : g ∈ SymbolRows.small α n) :
    g ∈ SymbolRows.small α (n+1) := by
  refine Submodule.span_mono (R:=ℝ) (s:=_) (t:=_) ?_ hg
  rintro h ⟨s,hs,hh⟩
  exact ⟨s,by omega,hh⟩

theorem Rep.step {g : X → ℝ} (u : Rep π f n g) : Rep π f (n+1) g := by
  obtain ⟨G,hG,eG⟩ := u
  exact ⟨G,fun j => mono_small (hG j),eG⟩

theorem mask_small (i : I) (a : α i) {g : (∀ i, α i) → ℝ} (hg : g ∈ SymbolRows.small α n) :
    (fun z => if z i = a then g z else 0) ∈ SymbolRows.small α (n+1) := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨s,hs,hg⟩ := hg
    refine Submodule.subset_span ⟨insert i s,(card_insert_le _ _).trans (by omega),?_⟩
    intro z w he
    dsimp only
    rw [he i (mem_insert_self _ _),hg z w (fun j hj => he j (mem_insert_of_mem hj))]
  | zero => simp; exact SymbolRows.constant _ _ _
  | add x y _ _ hx hy =>
    convert Submodule.add_mem _ hx hy using 1
    ext z
    by_cases hz : z i = a <;> simp [hz]
  | smul r x _ hx =>
    convert Submodule.smul_mem _ r hx using 1
    ext z
    simp

theorem Rep.choose_label (i : I) [Fintype (α i)] (g : α i → X → ℝ)
    (h : ∀ a, Rep π f n (g a)) :
    Rep π f (n+1) (fun x => g (π x i) x) := by
  have hm (a : α i) : Rep π f (n+1) (fun x => if π x i = a then g a x else 0) := by
    obtain ⟨G,hG,eG⟩ := h a
    refine ⟨fun j z => if z i = a then G j z else 0,fun j => mask_small i a (hG j),?_⟩
    intro x
    by_cases hx : π x i = a <;> simp [hx,eG]
  simpa using Rep.sum univ _ hm

theorem Rep.affine [Fintype I] [∀ i, Fintype (α i)] {A : Type} [AddCommGroup A]
    (L : X → A →+ ℝ) (h : ∀ a, Rep π f n (fun x => L x a))
    (c : A) (u : ∀ i, α i → A) :
    Rep π f (n+1) (fun x => L x (c + ∑ i, u i (π x i))) := by
  simp only [map_add,map_sum]
  exact (h c).step.add (Rep.sum univ (fun i x => L x (u i (π x i))) fun i =>
    Rep.choose_label i (fun a x => L x (u i a)) (fun a => h _))

end ZagierLabels
#print axioms ZagierLabels.Rep.affine
#print axioms ZagierLabels.Rep.choose_label
#print axioms ZagierLabels.mask_small
