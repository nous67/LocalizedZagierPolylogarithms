import ArtinRegulators
import ArtinSquares
/-!
The interpolation in Proposition 4.7 only uses the two duplication
relations on lifts of squares. The three maps share their source.
-/
open scoped Classical
noncomputable section
namespace ArtinRegulators
section ThreeWeights

variable {S U V W : Type} [AddCommGroup S] [Module ℚ S] [AddCommGroup U] [Module ℚ U]
  [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- Supply the square-spanning field of Symbols from a returning
sequence for each argument and the duplication laws in both weights. -/
theorem squares_of_returns {F : Type} [Field F] [CharZero F] (z : F → S)
    (two : S →ₗ[ℚ] U) (four : S →ₗ[ℚ] W)
    (h : Squares.Rules (fun a => two (z a)))
    (hs : Submodule.span ℚ (Set.range fun a => two (z a)) = ⊤)
    (h₄ : ∀ a, four (z (a^2)) = (8:ℚ) • (four (z a) + four (z (-a))))
    (ret : ∀ a : F, a ≠ 0 → a ≠ 1 → Squares.Returns a) :
    Submodule.span ℚ {u | ∃ s t : S, two t = u ∧
      two t = (2:ℚ) • two s ∧ four t = (8:ℚ) • four s} = ⊤ := by
  apply top_unique
  rw [← Squares.square_span h hs ret]
  apply Submodule.span_mono
  rintro _ ⟨a,rfl⟩
  exact ⟨z a + z (-a), z (a^2), rfl, by rw [map_add]; exact h.dup a,
    by rw [map_add]; exact h₄ a⟩

/-- J acts by inversion, s is the sum of the two signs and t is
the symbol of the square. The separate square spanning lemma is needed
only after passing to weight two. -/
structure Symbols (S U V W : Type) [AddCommGroup S] [Module ℚ S]
    [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] where
  J : S →ₗ[ℚ] S
  two : S →ₗ[ℚ] U
  three : S →ₗ[ℚ] V
  four : S →ₗ[ℚ] W
  inv₂ : ∀ x, two (J x) = -two x
  inv₃ : ∀ x, three (J x) = three x
  inv₄ : ∀ x, four (J x) = -four x
  onto₃ : Function.Surjective three
  onto₄ : Function.Surjective four
  squares : Submodule.span ℚ {u | ∃ s t : S, two t = u ∧
    two t = (2:ℚ) • two s ∧ four t = (8:ℚ) • four s} = ⊤

namespace Symbols
variable (L : Symbols S U V W)

def evenPart (x : S) := (1/2 : ℚ) • (x - L.J x)
def oddPart (x : S) := (1/2 : ℚ) • (x + L.J x)

theorem even_values (x : S) :
    L.two (L.evenPart x) = L.two x ∧ L.three (L.evenPart x) = 0 ∧
      L.four (L.evenPart x) = L.four x := by
  simp only [evenPart,map_smul,map_sub,L.inv₂,L.inv₃,L.inv₄]
  exact ⟨by module, by module, by module⟩

theorem odd_values (x : S) :
    L.two (L.oddPart x) = 0 ∧ L.three (L.oddPart x) = L.three x ∧
      L.four (L.oddPart x) = 0 := by
  simp only [oddPart,map_smul,map_add,L.inv₂,L.inv₃,L.inv₄]
  exact ⟨by module, by module, by module⟩

theorem correction (u : U) : ∃ x, L.two x = u ∧ L.three x = 0 ∧ L.four x = 0 := by
  have hu : u ∈ Submodule.span ℚ {u | ∃ s t : S, L.two t = u ∧
      L.two t = (2:ℚ) • L.two s ∧ L.four t = (8:ℚ) • L.four s} := by
    rw [L.squares]; trivial
  induction hu using Submodule.span_induction with
  | mem u h =>
    obtain ⟨s,t,rfl,h₂,h₄⟩ := h
    let x := (1/3 : ℚ) • ((8:ℚ) • s - t)
    obtain ⟨a,b,c⟩ := L.even_values x
    refine ⟨L.evenPart x,a.trans ?_,b,c.trans ?_⟩
    · simp only [x,map_smul,map_sub,h₂]; module
    · simp only [x,map_smul,map_sub,h₄]; module
  | zero => exact ⟨0,by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨x,rfl,hx,hx'⟩ := ha
    obtain ⟨y,rfl,hy,hy'⟩ := hb
    exact ⟨x+y,by simp [hx,hx',hy,hy']⟩
  | smul c a _ ha =>
    obtain ⟨x,rfl,hx,hx'⟩ := ha
    exact ⟨c • x,by simp [hx,hx']⟩

/-- One common input, with arbitrary targets in weights two, three, four. -/
theorem simultaneous (u : U) (v : V) (w : W) :
    ∃ x, L.two x = u ∧ L.three x = v ∧ L.four x = w := by
  obtain ⟨y,hy⟩ := L.onto₃ v
  obtain ⟨z,hz⟩ := L.onto₄ w
  obtain ⟨a,b,c⟩ := L.odd_values y
  obtain ⟨d,e,f⟩ := L.even_values z
  obtain ⟨x,h₁,h₂,h₃⟩ := L.correction (u - L.two z)
  exact ⟨x+L.oddPart y+L.evenPart z,by simp [a,b,c,d,e,f,h₁,h₂,h₃,hy,hz]⟩

end Symbols
end ThreeWeights

section Orbit
variable {G : Type} [Group G] [Fintype G]

/-- A target one-orbit operator and its matrix coefficients. I may be
empty. The coefficient functions have the parity of the weight. -/
structure Orbit (G : Type) [Group G] where
  c : G
  s : ℂ
  hc : c⁻¹ = c
  hs : s*s = 1
  A : (G → ℂ) →ₗ[ℂ] (G → ℂ)
  equiv : ∀ g, A (shift g (delta c s)) 1 = A (delta c s) g

def Orbit.period (o : Orbit G) : G → ℂ := o.A (delta o.c o.s)

def Realizes (o : Orbit G) (p : G → ℂ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (U : I → I → G → ℂ),
    (∀ i j g, U i j (o.c*g) = o.s * U i j g) →
    (block U p).det = (multiplicity U o.A).det

theorem Orbit.realizes (o : Orbit G) : Realizes o o.period := by
  intro I _ _ U h
  rw [one_orbit o.c o.hc o.s o.hs U h o.A o.equiv]
  rfl

/-- Apply one simultaneous representative to all the chosen operators.
The cycle domain X can include any common support conditions.
The comparison is in the factorial-scaled coordinates of §3. -/
theorem common_orbit {J X : Type} {V : J → Type} [∀ j, AddCommGroup (V j)]
    [∀ j, Module ℚ (V j)] (o : J → Orbit G) (ψ : X → ∀ j, V j)
    (onto : Function.Surjective ψ) (r : ∀ j, V j →ₗ[ℚ] (G → ℂ))
    (t : ∀ j, V j) (ht : ∀ j, r j (t j) = (o j).period)
    (weight : J → ℕ) (P : J → X → G → ℂ)
    (compare : ∀ j x, r j (ψ x j) = ((weight j).factorial : ℚ) • P j x) :
    ∃ x, ∀ j, Realizes (o j) (P j x) := by
  obtain ⟨x,hx⟩ := onto (fun j => ((weight j).factorial : ℚ) • t j)
  refine ⟨x,fun j => ?_⟩
  have e := compare j x
  rw [hx,map_smul,ht] at e
  have hne : ((weight j).factorial : ℚ) ≠ 0 := by positivity
  rw [← smul_right_injective (G → ℂ) hne e]
  exact (o j).realizes
end Orbit
end ArtinRegulators
#print axioms ArtinRegulators.squares_of_returns
#print axioms ArtinRegulators.Symbols.simultaneous
#print axioms ArtinRegulators.common_orbit
