import Mathlib

/-!
# The differential domain of analytic functions on a complex open set

The elements are functions on the subtype, so equality is exactly equality
on the set. Representatives on the ambient space are used only to calculate
derivatives. Openness makes these calculations independent of the chosen
representative. Connectedness gives the integral domain property by the
identity theorem in arbitrary complex dimension.
-/

noncomputable section
open Filter Topology
namespace SliceAnalytic
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}

def ring (U : Set E) : Subalgebra ℂ (U → ℂ) where
  carrier := {f | ∃ F : E → ℂ, AnalyticOnNhd ℂ F U ∧ ∀ x : U, F x.val = f x}
  add_mem' := by
    rintro f g ⟨F,hF,hf⟩ ⟨G,hG,hg⟩
    exact ⟨F + G,hF.add hG,fun x => congrArg₂ (· + ·) (hf x) (hg x)⟩
  mul_mem' := by
    rintro f g ⟨F,hF,hf⟩ ⟨G,hG,hg⟩
    exact ⟨F * G,hF.mul hG,fun x => congrArg₂ (· * ·) (hf x) (hg x)⟩
  algebraMap_mem' c := ⟨fun _ => c,analyticOnNhd_const,fun _ => rfl⟩

def mk (f : E → ℂ) (hf : AnalyticOnNhd ℂ f U) : ring U :=
  ⟨fun x => f x.val,f,hf,fun _ => rfl⟩

@[simp] theorem mk_apply (f : E → ℂ) (hf : AnalyticOnNhd ℂ f U) (x : U) :
    (mk f hf).val x = f x.val := rfl

@[ext] theorem ext {f g : ring U} (h : ∀ x : U, f.val x = g.val x) : f = g :=
  Subtype.ext (funext h)

theorem exists_rep (f : ring U) :
    ∃ F : E → ℂ, AnalyticOnNhd ℂ F U ∧ ∀ x : U, F x.val = f.val x :=
  f.property

def rep (f : ring U) : E → ℂ := (exists_rep f).choose

theorem analytic (f : ring U) : AnalyticOnNhd ℂ (rep f) U :=
  (exists_rep f).choose_spec.1

@[simp] theorem rep_apply (f : ring U) (x : U) : rep f x.val = f.val x :=
  (exists_rep f).choose_spec.2 x

theorem noZeroDivisors (ho : IsOpen U) (hc : IsPreconnected U) : NoZeroDivisors (ring U) := by
  constructor
  intro f g hfg
  by_cases hf : ∀ x : U, f.val x = 0
  · exact Or.inl (ext hf)
  push_neg at hf
  obtain ⟨x,hx⟩ := hf
  have hn : rep f x.val ≠ 0 := by rwa [rep_apply]
  have he : rep g =ᶠ[𝓝 x.val] (fun _ => 0) := by
    filter_upwards [ho.mem_nhds x.property,
      ((analytic f) x.val x.property).continuousAt.eventually_ne hn] with y hy hne
    have hm : rep f y * rep g y = 0 := by
      rw [show rep f y = f.val ⟨y,hy⟩ from rep_apply f ⟨y,hy⟩,
        show rep g y = g.val ⟨y,hy⟩ from rep_apply g ⟨y,hy⟩]
      exact congrArg (fun a : ring U => a.val ⟨y,hy⟩) hfg
    exact (mul_eq_zero.mp hm).resolve_left hne
  have hz := (analytic g).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc x.property he
  exact Or.inr (ext fun y => (rep_apply g y).symm.trans (hz y.property))

theorem isDomain (ho : IsOpen U) (hc : IsConnected U) : IsDomain (ring U) := by
  letI : Nonempty U := hc.nonempty.to_subtype
  letI : NoZeroDivisors (ring U) := noZeroDivisors ho hc.isPreconnected
  exact NoZeroDivisors.to_isDomain _

/-- Point evaluation as a homomorphism of complex algebras. -/
def ev (x : U) : ring U →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ : U => ℂ) x).comp (ring U).val

@[simp] theorem ev_apply (x : U) (f : ring U) : ev x f = f.val x := rfl

theorem charZero (hc : IsConnected U) : CharZero (ring U) := by
  obtain ⟨x,hx⟩ := hc.nonempty
  exact (ev (U:=U) ⟨x,hx⟩).toRingHom.charZero

theorem analytic_dir (v : E) (f : E → ℂ) (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (fun x => fderiv ℂ f x v) U := by
  intro x hx
  exact ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (hf.fderiv x hx)

private def diff (v : E) (f : ring U) : ring U :=
  mk (fun x => fderiv ℂ (rep f) x v) (analytic_dir v _ (analytic f))

private theorem diff_eq (ho : IsOpen U) (v : E) (f : ring U) (F : E → ℂ)
    (hF : ∀ x : U, f.val x = F x.val) (x : U) :
    (diff v f).val x = fderiv ℂ F x.val v := by
  have he : rep f =ᶠ[𝓝 x.val] F := by
    filter_upwards [ho.mem_nhds x.property] with y hy
    exact (rep_apply f ⟨y,hy⟩).trans (hF ⟨y,hy⟩)
  change fderiv ℂ (rep f) x.val v = _
  rw [he.fderiv_eq]

private theorem diff_add (ho : IsOpen U) (v : E) (f g : ring U) :
    diff v (f + g) = diff v f + diff v g := by
  apply ext
  intro x
  rw [diff_eq ho v _ (rep f + rep g) (fun y => by simp [Pi.add_apply]),
    fderiv_add ((analytic f) _ x.property).differentiableAt
      ((analytic g) _ x.property).differentiableAt]
  rfl

private theorem diff_smul (ho : IsOpen U) (v : E) (c : ℂ) (f : ring U) :
    diff v (c • f) = c • diff v f := by
  apply ext
  intro x
  rw [diff_eq ho v _ (fun y => c * rep f y) (fun y => by simp [smul_eq_mul]),
    fderiv_const_mul ((analytic f) _ x.property).differentiableAt]
  rfl

private theorem diff_mul (ho : IsOpen U) (v : E) (f g : ring U) :
    diff v (f * g) = f * diff v g + g * diff v f := by
  apply ext
  intro x
  rw [diff_eq ho v _ (rep f * rep g) (fun y => by simp [Pi.mul_apply]),
    fderiv_mul ((analytic f) _ x.property).differentiableAt
      ((analytic g) _ x.property).differentiableAt,rep_apply,rep_apply]
  rfl

/-- Complex directional derivative of analytic functions on the open set. -/
def dir (ho : IsOpen U) (v : E) : Derivation ℂ (ring U) (ring U) :=
  Derivation.mk' (LinearMap.mk (AddHom.mk (diff v) (diff_add ho v)) (diff_smul ho v))
    (diff_mul ho v)

@[simp] theorem dir_mk (ho : IsOpen U) (v : E) (f : E → ℂ)
    (hf : AnalyticOnNhd ℂ f U) (x : U) :
    (dir ho v (mk f hf)).val x = fderiv ℂ f x.val v :=
  diff_eq ho v (mk f hf) f (fun _ => rfl) x

end SliceAnalytic

#print axioms SliceAnalytic.isDomain
#print axioms SliceAnalytic.charZero
#print axioms SliceAnalytic.dir
#print axioms SliceAnalytic.dir_mk
