import PairWeakChange
import ContinuumContinuous

/-!
# Local log representatives on precisely the active variables

After freezing any list of coordinates, a centered component can be
represented on just its own surviving support. This also covers the
empty support. The integrability of the projected function follows by
Fubini, without evaluating an L² class on a prescribed null slice.
-/
noncomputable section
open MeasureTheory Filter NumberField WeightFive.FourierCount
open Continuum Continuum.Projection PairWeak GlobalSieve
open scoped Classical
namespace DirectBox
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2500000

variable {k : ℕ}

theorem factor_sq {X : Fin k → Type} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    (U : Fin k → Prop) {φ : (∀ i, X i) → ℝ}
    (h : ∀ j, ¬U j → ∀ z t, φ (Function.update z j t) = φ z)
    (hf : MemLp φ 2 (Measure.pi μ)) :
    ∃ ψ : Sub X U → ℝ, φ = ψ ∘ proj X U ∧
      MemLp ψ 2 (Measure.pi fun i : Subtype U => μ i) ∧
      (φ =ᵐ[Measure.pi μ] 0 ↔ ψ =ᵐ[Measure.pi fun i : Subtype U => μ i] 0) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd X U
  have hp := measurePreserving_piEquivPiSubtypeProd μ U
  have he : MeasurePreserving (proj X U) (Measure.pi μ)
      (Measure.pi fun i : Subtype U => μ i) := measurePreserving_fst.comp hp
  have ht := hf.comp_measurePreserving hp.symm
  obtain ⟨w,hw,hq⟩ := ((ht.integrable (by norm_num)).prod_left_ae.and
    ht.integrable_sq.prod_left_ae).exists
  let ψ := fun y => φ (e.symm (y,w))
  have eq : φ = ψ ∘ proj X U := by
    funext z
    apply determined U h
    intro i hi
    have hh := congrFun (congrArg Prod.fst (e.apply_symm_apply (proj X U z,w)))
      (⟨i,hi⟩ : Subtype U)
    exact hh.symm
  refine ⟨ψ,eq,(memLp_two_iff_integrable_sq hw.aestronglyMeasurable).mpr hq,?_⟩
  constructor
  · intro hz
    obtain ⟨v,hv⟩ := (Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
        (hp.symm.quasiMeasurePreserving.ae hz))).exists
    filter_upwards [hv] with u hu
    change φ (e.symm (u,v)) = 0 at hu
    rw [eq,Function.comp_apply] at hu
    have hh : proj X U (e.symm (u,v)) = u := congrArg Prod.fst (e.apply_symm_apply (u,v))
    rwa [hh] at hu
  · intro hz
    rw [eq]
    exact he.quasiMeasurePreserving.ae hz

variable (F : Type) [Field F] [NumberField F] {C : Type} (P : Family (Axis F) C)

def select {D : Type} (e : D → C) : Family (Axis F) D where
  μ := P.μ ∘ e
  prob := fun i => P.prob (e i)
  Z := P.Z ∘ e
  ρ := P.ρ ∘ e
  R := P.R
  B := P.B
  L := P.L
  hR := P.hR
  hB := P.hB
  compact := fun i => P.compact (e i)
  bound := fun i => P.bound (e i)
  lip := fun i => P.lip (e i)
  off := fun i => P.off (e i)
  upper := fun i => P.upper (e i)
  density := fun i => P.density (e i)

theorem log_component (he : P.Z = fun _ => box F)
    (hp : ∀ i, ∀ x ∈ interior (P.Z i), 0 < P.ρ i x) (e : Fin k → C)
    {I : Type} {live : I → Prop} {dep : Fin k → I → Prop}
    {v : (∀ i, ↥(P.Z (e i))) → I → ℝ}
    (h : Centered (fun i => source P (e i)) live dep v) (a : I) :
    let U := fun i => dep i a
    let μ := Measure.pi (fun i => source P (e i))
    ∃ g : (Subtype U → Coord F) → ℝ, Measurable g ∧
      (∀ᵐ x ∂μ, v x a = g (fun i => logs F (x i).val)) ∧
      (∀ K ⊆ coordOpen F (Subtype U), IsCompact K → MemLp g 2 (volume.restrict K)) ∧
      ((fun x => v x a) =ᵐ[μ] 0 ↔ g =ᵐ[volume.restrict (coordOpen F (Subtype U))] 0) := by
  intro U μ
  obtain ⟨ψ,hψ,hq,hz⟩ := factor_sq U (fun i hi => h.free i a hi) (h.sq a)
  let Q := select F P (fun i : Subtype U => e i)
  have he' : Q.Z = fun _ => box F := funext fun i => congrFun he (e i)
  obtain ⟨g,hm,hg,hk,hn⟩ := log_representative F Q he' (fun i => hp (e i)) hq
  refine ⟨g,hm,?_,hk,hz.trans hn⟩
  have hr : MeasurePreserving (proj (fun i => ↥(P.Z (e i))) U) μ
      (Measure.pi (source Q)) :=
    measurePreserving_fst.comp (measurePreserving_piEquivPiSubtypeProd
      (fun i => source P (e i)) U)
  filter_upwards [hr.quasiMeasurePreserving.ae hg] with x hx
  exact (congrFun hψ x).trans hx

end DirectBox
#print axioms DirectBox.factor_sq
#print axioms DirectBox.log_component
