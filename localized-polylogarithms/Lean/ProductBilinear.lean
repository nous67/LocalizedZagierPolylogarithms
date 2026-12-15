import BelowThreshold
import Bilinear
import ProductWindow

/-!
# A bilinear bound on two blocks of free products

The masks act separately on the two tuples. Inside each block the
labels may repeat. Grouping the products before applying the lattice
estimate retains both global mean squares without requiring a
pointwise estimate on the weighted product fibres.
-/
noncomputable section
open NumberField Finset Real Filter Module.Free MeasureTheory WeightFive.FourierCount
open scoped Classical
namespace ProductBilinear
open TileScales GlobalSieve
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] {C : Type*} [Fintype C] {u v : ℕ}
open GluingScreen (sites)

def sum (S : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ) (i : Fin u → C) (j : Fin v → C)
    (a : 𝓞 F) (x : (Fin u → ↥(sites S)) → ℂ) (y : (Fin v → ↥(sites S)) → ℂ)
    (α : UnitAddTorus (Axis F)) : ℂ :=
  ∑ z : (Fin u → ↥(sites S)) × (Fin v → ↥(sites S)),
    (((∏ r, GluingScreen.extend S w (i r) (z.1 r) : ℝ) : ℂ) * x z.1) *
    (((∏ r, GluingScreen.extend S w (j r) (z.2 r) : ℝ) : ℂ) * y z.2) *
    phase (coords F) (a * (∏ r, (z.1 r).val) * ∏ r, (z.2 r).val) α

section Grouped
variable {I J : Type*} [Fintype I] [Fintype J] (p : I → 𝓞 F) (q : J → 𝓞 F)
    (x : I → ℂ) (y : J → ℂ)

def mass (z : ↥(univ.image p)) : ℂ := ∑ i with p i = z.val, x i

omit [NumberField F] in
theorem group (f : 𝓞 F → ℂ) :
    (∑ i, x i * f (p i)) = ∑ z : ↥(univ.image p), mass p x z * f z.val := by
  have hp : ∀ i ∈ univ, p i ∈ univ.image p := fun i hi => mem_image_of_mem p hi
  unfold mass
  rw [sum_coe_sort (univ.image p) (fun z => (∑ i with p i = z, x i) * f z),
    ← sum_fiberwise_of_maps_to hp]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [(mem_filter.mp hi).2]

/-- The grouped weights have precisely the global energy of the original polynomial. -/
theorem energy :
    (∑ z, ‖mass p x z‖^2) =
    ∫ α, ‖poly (coords F) (fun i => 1 * p i) x α‖^2 ∂prob (Axis F) := by
  have he : poly (coords F) (fun i => 1 * p i) x =
      poly (coords F) (fun z : ↥(univ.image p) => z.val) (mass p x) := by
    funext α
    simp only [poly, one_mul]
    exact group p x (fun z => phase (coords F) z α)
  rw [he, WeightFive.FourierCount.parseval _ (coords_injective F) _ Subtype.val_injective]

theorem regroup (a : 𝓞 F) (α : UnitAddTorus (Axis F)) :
    (∑ z : I × J, x z.1 * y z.2 * phase (coords F) (a * p z.1 * q z.2) α) =
    ∑ i : ↥(univ.image p), mass p x i *
      poly (coords F) (fun j : ↥(univ.image q) => a * i.val * j.val) (mass q y) α := by
  rw [Fintype.sum_prod_type]
  let f := fun b : 𝓞 F => ∑ j, y j * phase (coords F) (a * b * q j) α
  calc
    _ = ∑ i, x i * f (p i) := by
      refine sum_congr rfl fun i _ => ?_
      simp only [f, mul_sum, mul_assoc]
    _ = _ := by
      rw [group p x f]
      refine sum_congr rfl fun i _ => ?_
      exact congrArg (fun z => mass p x i * z)
        (group q y (fun z => phase (coords F) (a * i.val * z) α))

/-- Differences of actual products give a canonical finite kernel support. -/
def differences : Finset (𝓞 F) :=
  univ.image (fun z : J × J => q z.1 - q z.2)

theorem finite (M U L : ℕ) [NeZero U] (a : 𝓞 F) (α : UnitAddTorus (Axis F))
    (h : 𝓞 F → Axis F)
    (hp : ∀ i r, |(RingOfIntegers.basis F).equivFun (p i) r| ≤ (L : ℤ))
    {A B : ℝ}
    (hx : (∫ t, ‖poly (coords F) (fun i => 1 * p i) x t‖^2 ∂prob (Axis F)) ≤ A)
    (hy : (∫ t, ‖poly (coords F) (fun j => 1 * q j) y t‖^2 ∂prob (Axis F)) ≤ B) :
    ‖∑ z : I × J, x z.1 * y z.2 * phase (coords F) (a * p z.1 * q z.2) α‖^2 ≤
      A * (B * (((2*(L+M*U)+1 : ℕ) : ℝ)^Fintype.card (Axis F))) *
        ∑ w ∈ differences q,
          (3 / (1 + U * ‖phase (coords F) (a * RingOfIntegers.basis F (h w) * w) α - 1‖))^M := by
  let f := fun i : ↥(univ.image p) => i.val
  let g := fun j : ↥(univ.image q) => j.val
  have hu (i : ↥(univ.image p)) (r) :
      |(RingOfIntegers.basis F).equivFun (f i) r| ≤ (L : ℤ) := by
    obtain ⟨z,_,he⟩ := mem_image.mp i.property
    exact (congrArg (fun z => |(RingOfIntegers.basis F).equivFun z r|) he).symm.trans_le (hp z r)
  have hd (j k : ↥(univ.image q)) : g j - g k ∈ differences q := by
    obtain ⟨z,_,hz⟩ := mem_image.mp j.property
    obtain ⟨w,_,hw⟩ := mem_image.mp k.property
    exact mem_image.mpr ⟨(z,w), mem_univ _, congrArg₂ (· - ·) hz hw⟩
  rw [regroup]
  refine (Bilinear.lattice_energy (coords F) M U L (RingOfIntegers.basis F)
    f g (mass p x) (mass q y) a α Subtype.val_injective hu Subtype.val_injective
    (differences q) hd h).trans ?_
  rw [energy,energy, mul_assoc A, mul_assoc B]
  have ha : 0 ≤ A := (integral_nonneg fun _ => sq_nonneg _).trans hx
  have hb : 0 ≤ B := (integral_nonneg fun _ => sq_nonneg _).trans hy
  gcongr

end Grouped

variable (F) (P : Family (Axis F) C)
    {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}

/-- A single set of differences, coefficient bound and walk length work
at every frequency, even when the coordinate is chosen after the frequency. -/
theorem common
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ σ, mixedEmbedding.normAtPlace σ (TileApprox.chart F y) ≠ 0)
    (hg : FrozenLaws.Good F P S w) (u v M : ℕ) :
    ∃ A₀ Δ : ℝ, 0 ≤ A₀ ∧ 0 ≤ Δ ∧ ∀ᶠ t : ℕ in atTop,
    ∃ (D : Finset (𝓞 F)) (K : ℝ) (U : ℕ), 0 ≤ K ∧ 0 < U ∧ height t ^ u ≤ (U:ℝ) ∧
      (∀ z ∈ D, ∀ σ : InfinitePlace F,
        ‖σ.embedding (algebraMap (𝓞 F) F z)‖ ≤ A₀ * height t ^ v) ∧
      2*K*3^M*(height t^Module.finrank ℚ F)^v ≤ exp (Δ*t) ∧
      ∀ (i : Fin u → C) (j : Fin v → C) (a : 𝓞 F)
        (x : (Fin u → ↥(sites (S t))) → ℂ) (y : (Fin v → ↥(sites (S t))) → ℂ),
        (∀ z, ‖x z‖ ≤ 1) → (∀ z, ‖y z‖ ≤ 1) →
        ∀ (α : UnitAddTorus (Axis F)) (r : 𝓞 F → Axis F),
          ‖sum (S t) (w t) i j a x y α‖^2 ≤ K * ∑ z ∈ D,
            (3 / (1 + U * ‖phase (coords F) (a * RingOfIntegers.basis F (r z) * z) α - 1‖))^M := by
  obtain ⟨A,_,hA⟩ := FreeEnergy.uniform F P h hg u
  obtain ⟨B,_,hB⟩ := FreeEnergy.uniform F P h hg v
  obtain ⟨A₀,Δ,h₀,hΔ,hw⟩ := ProductWindow.uniform F P hg u v M A B
  refine ⟨A₀,Δ,h₀,hΔ,?_⟩
  filter_upwards [hA,hB,hw] with t ht ht' hwin
  obtain ⟨L,U,hU,hl,hp,hq,hcost⟩ := hwin
  letI : NeZero U := ⟨hU.ne'⟩
  let p := fun z : Fin u → ↥(sites (S t)) => ∏ j, (z j).val
  let q := fun z : Fin v → ↥(sites (S t)) => ∏ j, (z j).val
  let K := (exp (A*t)/(height t)^(Module.finrank ℚ F*u)) *
    ((exp (B*t)/(height t)^(Module.finrank ℚ F*v)) *
      (((2*(L+M*U)+1:ℕ):ℝ)^Fintype.card (Axis F)))
  have hK : 0 ≤ K := by unfold K height; positivity
  refine ⟨differences q,K,U,hK,hU,hl,?_,hcost,?_⟩
  · intro z hz σ
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hz
    exact hq i j σ
  · intro i j a x y hx hy α r
    exact finite p q
      (fun z => ((∏ n, GluingScreen.extend (S t) (w t) (i n) (z n) : ℝ) : ℂ) * x z)
      (fun z => ((∏ n, GluingScreen.extend (S t) (w t) (j n) (z n) : ℝ) : ℂ) * y z)
      M U L a α r hp (ht i 1 one_ne_zero x hx) (ht' j 1 one_ne_zero y hy)

/-- Pointwise form for applying the common-slope estimate. -/
theorem uniform
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ σ, mixedEmbedding.normAtPlace σ (TileApprox.chart F y) ≠ 0)
    (hg : FrozenLaws.Good F P S w) (u v M : ℕ) :
    ∃ A₀ Δ : ℝ, 0 ≤ A₀ ∧ 0 ≤ Δ ∧ ∀ᶠ t : ℕ in atTop,
    ∀ (i : Fin u → C) (j : Fin v → C) (a : 𝓞 F)
      (x : (Fin u → ↥(sites (S t))) → ℂ) (y : (Fin v → ↥(sites (S t))) → ℂ),
      (∀ z, ‖x z‖ ≤ 1) → (∀ z, ‖y z‖ ≤ 1) →
      ∀ (α : UnitAddTorus (Axis F)) (r : 𝓞 F → Axis F),
      ∃ (D : Finset (𝓞 F)) (K : ℝ) (U : ℕ), 0 ≤ K ∧ 0 < U ∧ height t ^ u ≤ (U:ℝ) ∧
        (∀ z ∈ D, ∀ σ : InfinitePlace F,
          ‖σ.embedding (algebraMap (𝓞 F) F z)‖ ≤ A₀ * height t ^ v) ∧
        2*K*3^M*(height t^Module.finrank ℚ F)^v ≤ exp (Δ*t) ∧
        ‖sum (S t) (w t) i j a x y α‖^2 ≤ K * ∑ z ∈ D,
          (3 / (1 + U * ‖phase (coords F) (a * RingOfIntegers.basis F (r z) * z) α - 1‖))^M := by
  obtain ⟨A₀,Δ,h₀,hΔ,hc⟩ := common F P h hg u v M
  refine ⟨A₀,Δ,h₀,hΔ,?_⟩
  filter_upwards [hc] with t ht i j a x y hx hy α r
  obtain ⟨D,K,U,hK,hU,hu,hD,hcost,hs⟩ := ht
  exact ⟨D,K,U,hK,hU,hu,hD,hcost,hs i j a x y hx hy α r⟩

end ProductBilinear
#print axioms ProductBilinear.sum
#print axioms ProductBilinear.energy
#print axioms ProductBilinear.regroup
#print axioms ProductBilinear.finite
#print axioms ProductBilinear.common
#print axioms ProductBilinear.uniform
