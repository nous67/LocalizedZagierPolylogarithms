import CenterFamily
import BlockIntegral

/-!
# Arguments of the center sum

The measures, coefficients and number of factors are fixed. The tests,
supports, prescribed values and the finite set of conductors are inputs
at the current scale. All three tests may couple the factors of a group.
-/
noncomputable section
open NumberField Finset Filter Real Module.Free MeasureTheory
open scoped Classical
namespace MainData
open GlobalSieve ArcLaws CenterFamily TileScales SingularProduct LocalEuler
set_option maxHeartbeats 1100000
variable {F : Type} [Field F] [NumberField F] {C : Type*} [Fintype C]

structure Coeff (F : Type) [Field F] [NumberField F] where
  a : 𝓞 F
  b : 𝓞 F
  c : 𝓞 F
  ne : a*b*c ≠ 0
  ab : IsCoprime a b
  ac : IsCoprime a c
  bc : IsCoprime b c
  two : ∀ p, primeNorm F p = 2 → a*b*c ∈ p.asIdeal

def series (d : Coeff F) : ℂ :=
  ((∏' p, (1 + correction (primeNorm F) (exceptional F d.ne) p) : ℝ) : ℂ)

def moment (d : Coeff F) : ℝ :=
  ∑' I, ‖idealTerm F I d.a d.b d.c‖ * Real.sqrt (Ideal.absNorm I)

theorem moment_nonneg (d : Coeff F) : 0 ≤ moment d :=
  tsum_nonneg fun _ => by positivity

structure Choice (d : Coeff F) (S : C → Finset (𝓞 F)) (X : ℝ) where
  A : Finset C
  B : Finset C
  D : Finset C
  u : C → 𝓞 F
  V : Finset (Ideal (𝓞 F))
  ab : Disjoint A B
  ac : Disjoint A D
  bc : Disjoint B D
  retained : ∀ j ∈ A ∪ B ∪ D, u j ∈ S j
  cover : ∀ q : Ideal (𝓞 F), q ≠ ⊥ → (Ideal.absNorm q : ℝ) ≤ X → q ∈ V
  allowed : Candidates X V (freeze d.a A u) (freeze d.b B u) (freeze d.c D u)

structure Test (F : Type) [Field F] [NumberField F] {C : Type*} [Fintype C]
    (P : Family (ChooseBasisIndex ℤ (𝓞 F)) C) (k : ℕ) (T : Finset C) (L : ℝ) where
  i : C
  j : Fin k → C
  Z : (Option (Fin k) → ChooseBasisIndex ℤ (𝓞 F) → ℝ) → ℂ
  count : T.card ≤ k
  head : i ∉ T
  tail : ∀ r, j r ∉ T
  norm : ∀ y, (∀ r, y r ∈ P.Z (BlockIntegral.label i j r)) → ‖Z y‖ ≤ 1
  lip : ∀ y, (∀ r, y r ∈ P.Z (BlockIntegral.label i j r)) →
    ∀ z, (∀ r, z r ∈ P.Z (BlockIntegral.label i j r)) →
      ‖Z y - Z z‖ ≤ L * dist y z

variable {P : Family (ChooseBasisIndex ℤ (𝓞 F)) C} {S : C → Finset (𝓞 F)}
    {X L : ℝ} {d : Coeff F} {k l m : ℕ} {T : Finset C}

def draw (S : C → Finset (𝓞 F)) (H : ℝ) (x : Test F P k T L) : ArcTest.Block S k :=
  BlockIntegral.block (RingOfIntegers.basis F) H S x.i x.j x.Z

def average (x : Test F P k T L) : ℂ :=
  ∫ y, x.Z y ∂Measure.pi (fun r => P.μ (BlockIntegral.label x.i x.j r))

theorem avg_norm (x : Test F P k T L) : ‖average x‖ ≤ 1 :=
  BlockIntegral.integral_le_one P x.i x.j x.Z x.norm

theorem usable {H W cap Y ε : ℝ} {w : C → 𝓞 F → ℝ}
    (G : GlobalSieve.Discrete (RingOfIntegers.basis F) P H W cap Y ε S w)
    (x : Test F P k T L) (hl : 0 ≤ L) :
    ArcTest.Admissible (draw S H x) H L T ∧ ‖ArcTest.mean (draw S H x) w‖ ≤ 1 :=
  ⟨BlockIntegral.admissible G x.i x.j x.count x.head x.tail hl x.Z x.norm x.lip,
   BlockIntegral.mean_le_one G x.i x.j x.Z x.norm⟩

def sumAt (w : C → 𝓞 F → ℝ) (H : ℝ) (e : Choice d S X)
    (x : Test F P k (e.B ∪ e.D) L) (y : Test F P l (e.A ∪ e.D) L)
    (z : Test F P m (e.A ∪ e.B) L) : ℂ :=
  ∑ q ∈ e.V, ArcCompare.block w (draw S H x) (draw S H y) (draw S H z) q
    (freeze d.a e.A e.u) (freeze d.b e.B e.u) (freeze d.c e.D e.u)

end MainData
#print axioms MainData.usable
#print axioms MainData.avg_norm
#print axioms MainData.moment_nonneg
