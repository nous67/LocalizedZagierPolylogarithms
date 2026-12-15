import JointPrecision
import PairedOne

/-!
# Realizing Bernstein atoms by admissible product tests

A single budget covers every coordinate of every grid element. The test
identity holds on the entire ambient space, so the same atoms can be
used in both the finite sum and the integral that eliminates one head.
-/
noncomputable section
open NumberField Finset Real Filter MeasureTheory WeightFive.FourierCount
open scoped Classical
namespace JointAtom
open MainData GlobalSieve CenterFamily TileScales ShiftedMain ArcLaws EquationReduction
open JointCube PairedOne
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 200000

variable {F : Type} [Field F] [NumberField F] {C : Type*} [Fintype C]
    (P : Family (Axis F) C) {k l m n r : ℕ} {L : ℝ}

theorem realize (T : Finset C) (x : Labels C k) (ht : T.card ≤ k)
    (hx : x.avoids T) {ψ : Option (Fin k) → (Axis F → ℝ) → ℝ} (hψ : Good n ψ)
    (hc : ((k:ℝ)+1)*(2*n*Fintype.card (Axis F)) ≤ L) :
    ∃ X : Test F P k T L, X.i = x.head ∧ X.j = x.tail ∧ BlockSplit.Product X ∧
      ∀ ξ, X.Z ξ = ((∏ i, ψ i (ξ i) : ℝ):ℂ) := by
  have hn : ∀ i, ∀ v ∈ P.Z (BlockIntegral.label x.head x.tail i), ‖(ψ i v:ℂ)‖ ≤ 1 := by
    intro i v _
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hψ.1 i v
  have hl : ∀ i, ∀ v ∈ P.Z (BlockIntegral.label x.head x.tail i),
      ∀ z ∈ P.Z (BlockIntegral.label x.head x.tail i),
      ‖(ψ i v:ℂ) - ψ i z‖ ≤ 2*n*Fintype.card (Axis F)*dist v z := by
    intro i v _ z _
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hψ.2 i v z
  have h₀ : (0:ℝ) ≤ 2*n*Fintype.card (Axis F) := by positivity
  refine ⟨ProductTests.testAt P T x.head x.tail ht hx.1 hx.2 (fun i v => (ψ i v:ℂ))
    h₀ hn hl hc,rfl,rfl,ProductTests.productAt _ _ _ _ _ _ _ _ h₀ hn hl hc,?_⟩
  intro ξ
  simp [ProductTests.testAt]

theorem budget (hk : k + 1 ≤ r)
    (hL : ((r:ℝ)*2*Fintype.card (Axis F))*n ≤ L) :
    ((k:ℝ)+1)*(2*n*Fintype.card (Axis F)) ≤ L := by
  have hk' : (k:ℝ)+1 ≤ r := by exact_mod_cast hk
  refine le_trans (mul_le_mul_of_nonneg_right hk' (by positivity)) ?_
  convert hL using 1
  ring

variable {d : Coeff F} {S : C → Finset (𝓞 F)} {Q : ℝ}

omit [Fintype C] in
theorem counts (e : Choice d S Q) (bal : Balanced (k:=k) (l:=l) (m:=m) e r)
    (hg : 2*(e.A.card + e.B.card + e.D.card) - e.A.card + 2 ≤ r) :
    (e.B ∪ e.D).card ≤ k ∧ (e.A ∪ e.D).card ≤ l ∧ (e.A ∪ e.B).card ≤ m := by
  obtain ⟨b₁,b₂,b₃⟩ := bal
  exact ⟨(card_union_le _ _).trans (by omega),(card_union_le _ _).trans (by omega),
    (card_union_le _ _).trans (by omega)⟩

theorem factors (e : Choice d S Q) (x : Labels C k) (y : Labels C l) (z : Labels C m)
    (bal : Balanced (k:=k) (l:=l) (m:=m) e r)
    (hg : 2*(e.A.card + e.B.card + e.D.card) - e.A.card + 2 ≤ r)
    (hx : x.avoids (e.B ∪ e.D)) (hy : y.avoids (e.A ∪ e.D)) (hz : z.avoids (e.A ∪ e.B))
    (hc : ((r:ℝ)*2*Fintype.card (Axis F))*n ≤ L)
    (a : BernsteinCount.Grid (Dim (Axis F) k l m) n) :
    ∃ (X : Test F P k (e.B ∪ e.D) L) (Y : Test F P l (e.A ∪ e.D) L)
      (Z : Test F P m (e.A ∪ e.B) L),
      (⟨X.i,X.j⟩ : Labels C k) = x ∧ (⟨Y.i,Y.j⟩ : Labels C l) = y ∧
      (⟨Z.i,Z.j⟩ : Labels C m) = z ∧ BlockSplit.Product X ∧
      ∀ ξ η ζ, ((BernsteinCount.atom (proj (Axis F) k l m) n a
        (encode P.R ξ η ζ)):ℂ) = X.Z ξ * Y.Z η * Z.Z ζ := by
  obtain ⟨ht,hu,hv⟩ := counts e bal hg
  obtain ⟨b₁,b₂,b₃⟩ := bal
  obtain ⟨ψ,φ,χ,hψ,hφ,hχ,he⟩ := JointCube.factor P.R n a
  obtain ⟨X,hXi,hXj,hh,hX⟩ := realize P _ x ht hx hψ (budget (by omega) hc)
  obtain ⟨Y,hYi,hYj,_,hY⟩ := realize P _ y hu hy hφ (budget (by omega) hc)
  obtain ⟨Z,hZi,hZj,_,hZ⟩ := realize P _ z hv hz hχ (budget (by omega) hc)
  refine ⟨X,Y,Z,by rw [hXi,hXj],by rw [hYi,hYj],by rw [hZi,hZj],hh,?_⟩
  intro ξ η ζ
  rw [he,hX,hY,hZ,Complex.ofReal_mul,Complex.ofReal_mul]

end JointAtom
#print axioms JointAtom.realize
#print axioms JointAtom.budget
#print axioms JointAtom.counts
#print axioms JointAtom.factors
