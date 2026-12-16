import ArtinPresentation
import ArtinCycles

/-! Proposition 4.7 on the actual free vector space of symbols away
from zero and one. Only the single-weight laws and spanning assumptions
of the three symbol presentations are required. -/
open Module
open scoped Classical
noncomputable section
namespace ArtinRegulators.Three
set_option maxHeartbeats 1700000
variable {F U V W : Type} [Field F] [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

abbrev Arg (F : Type) [Field F] := {a : F // a ≠ 0 ∧ a ≠ 1}
abbrev Sums (F : Type) [Field F] := Arg F →₀ ℚ

def atom (a : F) : Sums F :=
  if h : a ≠ 0 ∧ a ≠ 1 then Finsupp.single ⟨a,h⟩ 1 else 0
def linear (z : F → V) : Sums F →ₗ[ℚ] V :=
  Finsupp.linearCombination ℚ fun a : Arg F => z a.val
def invert : Sums F →ₗ[ℚ] Sums F :=
  Finsupp.linearCombination ℚ fun a : Arg F => atom a.val⁻¹

theorem on_atom {z : F → V} (hz : z 0 = 0) (ho : z 1 = 0) (a : F) :
    linear z (atom a) = z a := by
  by_cases h : a ≠ 0 ∧ a ≠ 1
  · simp [atom,h,linear,Finsupp.linearCombination_single]
  push Not at h
  by_cases e : a = 0
  · simp [e,atom,hz]
  · simp [h e,atom,ho]

theorem inverse {z : F → V} (hz : z 0 = 0) (ho : z 1 = 0) (c : ℚ)
    (h : ∀ a, z a⁻¹ = c • z a) (x : Sums F) : linear z (invert x) = c • linear z x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,smul_add]
  | single a q =>
    rw [invert,Finsupp.linearCombination_single,map_smul,on_atom hz ho,h,linear,
      Finsupp.linearCombination_single,smul_comm]

theorem onto {z : F → V} (hz : z 0 = 0) (ho : z 1 = 0)
    (hs : Submodule.span ℚ (Set.range z) = ⊤) : Function.Surjective (linear z) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← hs]
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  exact ⟨atom a,on_atom hz ho a⟩

variable [NumberField F]

structure Laws (z₂ : F → U) (z₃ : F → V) (z₄ : F → W) : Prop where
  two : Squares.FiveTerm z₂
  zero₃ : z₃ 0 = 0
  one₃ : z₃ 1 = 0
  zero₄ : z₄ 0 = 0
  one₄ : z₄ 1 = 0
  inv₃ : ∀ a, z₃ a⁻¹ = z₃ a
  inv₄ : ∀ a, z₄ a⁻¹ = -z₄ a
  dup₄ : ∀ a, z₄ (a^2) = (8:ℚ) • (z₄ a + z₄ (-a))
  span₂ : Submodule.span ℚ (Set.range z₂) = ⊤
  span₃ : Submodule.span ℚ (Set.range z₃) = ⊤
  span₄ : Submodule.span ℚ (Set.range z₄) = ⊤

variable {z₂ : F → U} {z₃ : F → V} {z₄ : F → W} (h : Laws z₂ z₃ z₄)
include h

def system (h : Laws z₂ z₃ z₄) : Symbols (Sums F) U V W where
  J := invert
  two := linear z₂
  three := linear z₃
  four := linear z₄
  inv₂ x := by simpa using inverse h.two.zero h.two.one (-1) (by intro a; simp [h.two.rules.inv]) x
  inv₃ x := by simpa using inverse h.zero₃ h.one₃ 1 (by intro a; simp [h.inv₃]) x
  inv₄ x := by simpa using inverse h.zero₄ h.one₄ (-1) (by intro a; simp [h.inv₄]) x
  onto₃ := onto h.zero₃ h.one₃ h.span₃
  onto₄ := onto h.zero₄ h.one₄ h.span₄
  squares := by
    have e : (fun a => linear z₂ (atom a)) = z₂ := funext (on_atom h.two.zero h.two.one)
    apply squares_of_returns atom (linear z₂) (linear z₄)
    · rw [e]; exact h.two.rules
    · rw [e]; exact h.span₂
    · intro a
      simp only [on_atom h.zero₄ h.one₄,h.dup₄]
    · exact fun a _ ha => Squares.returns a ha

theorem simultaneous (u : U) (v : V) (w : W) :
    ∃ x : Sums F, linear z₂ x = u ∧ linear z₃ x = v ∧ linear z₄ x = w :=
  (system h).simultaneous u v w

theorem orbits {G : Type} [Group G] [Fintype G]
    (a : Weight G U 2) (b : Weight G V 3) (c : Weight G W 4) :
    ∃ x : Sums F, a.Good (linear z₂ x) ∧ b.Good (linear z₃ x) ∧ c.Good (linear z₄ x) :=
  three_weights (system h) a b c

end ArtinRegulators.Three
#print axioms ArtinRegulators.Three.simultaneous
#print axioms ArtinRegulators.Three.orbits
