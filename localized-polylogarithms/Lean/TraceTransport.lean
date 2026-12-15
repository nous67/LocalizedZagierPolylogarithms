import TraceCenter
import TraceLower
import ChordLift

/-!
# Rational lifts after transport of an arc by integral multiplication

A fixed real lift of the image point determines a compatible rational
lift of the image center. The source frequency is recovered from the
source center class and the lifted image center, including when the
image of the arc crosses the boundary of a fundamental region.
-/

noncomputable section
open NumberField Finset WeightFive.FourierCount TraceCenter TorusMultiply
open scoped Classical
namespace TraceTransport
open TraceLift
variable (F : Type) [Field F] [NumberField F]

private theorem lift_sub (x y : Axis F → ℝ) (v : InfinitePlace F) :
    lift F (x-y) v = lift F x v - lift F y v := by
  simp only [lift, Pi.sub_apply, Complex.ofReal_sub, sub_mul, sum_sub_distrib]

private theorem lift_div (x : Axis F → ℝ) (Y : ℝ) (v : InfinitePlace F) :
    lift F (fun i => x i / Y) v = lift F x v / (Y : ℂ) := by
  simp only [lift, Complex.ofReal_div, div_mul_eq_mul_div, sum_div]

theorem injective : Function.Injective (lift F) := by
  intro x y h
  have hz : lift F (x-y) = 0 := by
    ext v
    rw [lift_sub, h, sub_self]
    rfl
  have hn := lower F (x-y)
  rw [hz, norm_zero, mul_zero] at hn
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hn)

/-- Integral multiplication is the transpose map on real trace coordinates. -/
theorem coord_mul (a : 𝓞 F) (θ : F) :
    coord F (algebraMap (𝓞 F) F a * θ) = transpose F a (coord F θ) := by
  apply injective F
  funext v
  rw [lift_transpose]
  unfold coord TraceCenter.pairing
  rw [eval,eval,map_mul]

theorem center_mul (a : 𝓞 F) (θ : F) :
    center F (algebraMap (𝓞 F) F a * θ) = multiply a (center F θ) := by
  funext i
  change ((coord F _ i : ℝ) : UnitAddCircle) = _
  rw [coord_mul]
  exact ChordLift.coe_transpose a (center F θ) (coord F θ) (fun _ => rfl) i

/-- All real representatives of a rational torus point come from the
field. The correction to the field element is in the trace dual. -/
theorem rational (θ : F) (y : Axis F → ℝ)
    (hy : ∀ i, (y i : UnitAddCircle) = center F θ i) :
    ∃ z : F, coord F z = y ∧ center F z = center F θ ∧ z - θ ∈ SlopeCount.dual F := by
  have hn (i : Axis F) : ∃ n : ℤ, (n:ℝ) = (y - coord F θ) i := by
    have h : (((y - coord F θ) i : ℝ) : UnitAddCircle) = 0 := by
      rw [Pi.sub_apply, AddCircle.coe_sub, hy, center, sub_self]
    rw [AddCircle.coe_eq_zero_iff] at h
    obtain ⟨n,h'⟩ := h
    exact ⟨n,by simpa only [zsmul_eq_mul,mul_one] using h'⟩
  choose n hn using hn
  let z := lattice F n + θ
  have he : coord F z = y := by
    apply injective F
    funext v
    have hz : lift F (coord F z) v = v.embedding z := eval F z v
    have ht : lift F (coord F θ) v = v.embedding θ := eval F θ v
    rw [hz,show z = lattice F n + θ from rfl,map_add,embedding_lattice,funext hn,
      lift_sub,ht,sub_add_cancel]
  refine ⟨z,he,?_,?_⟩
  · funext i
    change ((coord F z i : ℝ) : UnitAddCircle) = _
    rw [he,hy]
  · rw [show z = lattice F n + θ from rfl,add_sub_cancel_right]
    exact lattice_mem F n

/-- Transport at any displacement with a fixed lift y of the image
frequency. The point z is a rational lift of the image center. -/
theorem exists_lift (θ : F) (a : 𝓞 F) (Y : ℝ) (β y : Axis F → ℝ)
    {α : UnitAddTorus (Axis F)} (hα : α = TorusBox.scaled (center F θ) Y β)
    (hy : ∀ i, (y i : UnitAddCircle) = multiply a α i) :
    ∃ z : F, center F z = multiply a (center F θ) ∧
      ∀ v : InfinitePlace F, v.embedding z = lift F y v -
        v.embedding (algebraMap (𝓞 F) F a) * lift F β v / (Y : ℂ) := by
  let u := fun i => β i / Y
  let τ : UnitAddTorus (Axis F) := fun i => (u i : UnitAddCircle)
  have ha : α = center F θ + τ := hα
  have ht (i) : ((transpose F a u i : ℝ) : UnitAddCircle) = multiply a τ i :=
    ChordLift.coe_transpose a τ u (fun _ => rfl) i
  have hc (i) : (((y - transpose F a u) i : ℝ) : UnitAddCircle) =
      center F (algebraMap (𝓞 F) F a * θ) i := by
    rw [Pi.sub_apply,AddCircle.coe_sub,hy,ht,ha,map_add,Pi.add_apply,add_sub_cancel_right,
      center_mul]
  obtain ⟨z,hz,hc',_⟩ := rational F _ _ hc
  refine ⟨z,hc'.trans (center_mul F a θ),?_⟩
  intro v
  have he : lift F (coord F z) v = v.embedding z := eval F z v
  rw [← he,hz,lift_sub,lift_transpose,lift_div,mul_div_assoc]

/-- A given lifted image center and original torus center determine
the source frequency uniquely. No injectivity of multiplication on
the whole torus is required. -/
theorem unique {a : 𝓞 F} (ha : a ≠ 0) {Y : ℝ} {β β' y : Axis F → ℝ}
    {θ θ' z : F} {α α' : UnitAddTorus (Axis F)}
    (hα : α = TorusBox.scaled (center F θ) Y β)
    (hα' : α' = TorusBox.scaled (center F θ') Y β')
    (hcent : center F θ = center F θ')
    (hz : ∀ v : InfinitePlace F, v.embedding z = lift F y v -
      v.embedding (algebraMap (𝓞 F) F a) * lift F β v / (Y : ℂ))
    (hz' : ∀ v : InfinitePlace F, v.embedding z = lift F y v -
      v.embedding (algebraMap (𝓞 F) F a) * lift F β' v / (Y : ℂ)) :
    α = α' := by
  have he : (fun i => β i / Y) = (fun i => β' i / Y) := by
    apply injective F
    funext v
    have hv : v.embedding (algebraMap (𝓞 F) F a) ≠ 0 :=
      (map_ne_zero_iff _ v.embedding.injective).mpr
        ((map_ne_zero_iff _ RingOfIntegers.coe_injective).mpr ha)
    have h := (hz v).symm.trans (hz' v)
    rw [lift_div,lift_div]
    apply mul_left_cancel₀ hv
    rw [← mul_div_assoc,← mul_div_assoc]
    exact sub_right_injective h
  rw [hα,hα',hcent]
  funext i
  simp only [TorusBox.scaled,show β i / Y = β' i / Y from congrFun he i]

end TraceTransport
#print axioms TraceTransport.injective
#print axioms TraceTransport.coord_mul
#print axioms TraceTransport.center_mul
#print axioms TraceTransport.rational
#print axioms TraceTransport.exists_lift
#print axioms TraceTransport.unique
