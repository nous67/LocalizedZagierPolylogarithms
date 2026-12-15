import GoncharovQuadDescent
import GoncharovLieCut

/-!
# Reduction of a depth bound to the full cut over F(t)

An affine representative at depth k specializes to a representative at
depth at most k. This holds even when the specialization requires
renormalization and some of the marked vertices coalesce.
-/
noncomputable section
open scoped Classical Polynomial
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 380000
set_option maxRecDepth 3300

def shallow (F : Type*) [Field F] (n k : ℕ) : Submodule ℚ (A F) :=
  Submodule.span ℚ {x | ∃ (e : ℕ → Fˣ) (L : List Vertex),
    L.length = n+1 ∧ nz L ≤ k+1 ∧ cor (Arel F) (readList e L) = x}

theorem shallow_le (F : Type*) [Field F] (n k : ℕ) :
    shallow F n k ≤ (affine F).weights n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨e,L,hL,_,rfl⟩
  exact Submodule.subset_span ⟨e,L,hL,rfl⟩

section
variable {K F : Type*} [Field K] [Field F] {O : ValuationSubring K} (r : O →+* F)

theorem shallow_map (n k : ℕ) (f : K → F) (e : ℕ → Kˣ) (L : List Vertex)
    (hL : L.length = n+1) (hk : nz L ≤ k+1) :
    cor (Arel F) ((readList e L).map f) ∈ shallow F n k := by
  let d : ℕ → F := fun j => f (e j) - f 0
  let e' : ℕ → Fˣ := fun j => if h : d j = 0 then 1 else Units.mk0 _ h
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
  rw [← translate _ (le_refl (Arel F)) (-f 0),List.map_map]
  rw [show ((fun x => x + -f 0) ∘ f) = (fun x => f x - f 0) by funext x; simp [sub_eq_add_neg]]
  rw [readList,List.map_map,he,← List.map_map]
  exact Submodule.subset_span ⟨e',L.map g,by simpa using hL,(hn L).trans hk,rfl⟩

theorem sp_shallow (n k : ℕ) :
    shallow K n k ≤ (shallow F n k).comap (sp r) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨e,L,hL,hk,rfl⟩
  obtain ⟨m,t,h⟩ := exists_normal r (readList e L)
  change sp r (cor (Arel K) (readList e L)) ∈ shallow F n k
  rw [sp_cor,word_normal r h,reduced]
  exact shallow_map n k _ e L hL hk

end

variable (F : Type*) [Field F] [Infinite F]

theorem shallow_image (n k : ℕ) :
    (shallow F n k).map (bar F) = ((formal F).D n k).map ((formal F).weights n).subtype := by
  rw [shallow,Coalgebra.D,Coalgebra.depth,Submodule.map_span,Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨e,L,hl,hn,rfl⟩,rfl⟩
    rw [bar_cor]
    exact ⟨⟨_,Submodule.subset_span ⟨e,L,hl,rfl⟩⟩,⟨e,L,hl,hn,rfl⟩,rfl⟩
  · rintro ⟨y,⟨e,L,hl,hn,he⟩,rfl⟩
    exact ⟨_,⟨e,L,hl,hn,rfl⟩,(bar_cor F _).trans he⟩

theorem shallow_top_iff (n k : ℕ) :
    (formal F).D n k = ⊤ ↔ (formal F).weights n ≤ (shallow F n k).map (bar F) := by
  rw [shallow_image]
  constructor
  · intro h x hx
    exact ⟨⟨x,hx⟩,by rw [h]; trivial,rfl⟩
  · intro h
    apply top_unique
    intro x _
    obtain ⟨y,hy,he⟩ := h x.property
    exact (show y = x from Subtype.ext he) ▸ hy

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms sp_shallow
#print axioms shallow_top_iff
