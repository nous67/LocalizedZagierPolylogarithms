import SliceAnalyticChain
import SliceTopCorrection

/-!
# Pointwise comparison on a complex open set

An identity between complex numbers, for each point of the open set
and for a determining family of totals, gives the same identity in the
analytic ring. The correction polynomials are the concrete triangular
family from SliceTopCorrection.
-/
noncomputable section
open SliceTop MvPolynomial
open scoped Classical
namespace SliceAnalytic
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 230000

variable {J I : Type*} {N : ℕ} [Fintype J] [Fintype I] {U : Set (J → ℂ)}

/-- The pointwise left side, with the logarithms and polylogarithms
evaluated at the given vector of complex coordinates. -/
def relation (p : I → Place J) (r : I → Fin N) (a b t : J → ℂ)
    (Q : Totals J ℂ) (P : I → Totals J ℂ) (z : J → ℂ) : ℂ :=
  eval (values a b t (point N z)) Q +
    ∑ i, eval (Sum.elim t (point N z)) ((p i).corrected (r i)) *
      eval (values a b t (point N z)) (P i)

def expression (hu : Admissible U) (p : I → Place J) (r : I → Fin N) (a b t : J → ℂ)
    (Q : Totals J ℂ) (P : I → Totals J ℂ) : ring U :=
  aeval (values a b t (chainValues hu N)) Q +
    ∑ i, aeval (Sum.elim (algebraMap ℂ (ring U) ∘ t) (chainValues hu N)) ((p i).corrected (r i)) *
      aeval (values a b t (chainValues hu N)) (P i)

theorem ev_expression (hu : Admissible U) (p : I → Place J) (r : I → Fin N) (a b t : J → ℂ)
    (Q : Totals J ℂ) (P : I → Totals J ℂ) (x : U) :
    ev x (expression hu p r a b t Q P) = relation p r a b t Q P x.val := by
  simp only [expression,map_add,map_sum,map_mul,comp_aeval_apply,map_values,map_variables,ev_chainValues]
  rfl

theorem relation_on (ho : IsOpen U) (hu : Admissible U) (p : I → Place J) (r : I → Fin N)
    (a b t : J → ℂ) (Q : Totals J ℂ) (P : I → Totals J ℂ) :
    AnalyticOnNhd ℂ (relation p r a b t Q P) U := by
  intro z hz
  let f := expression hu p r a b t Q P
  refine (analytic f z hz).congr ?_
  filter_upwards [ho.mem_nhds hz] with y hy
  exact (rep_apply f ⟨y,hy⟩).trans (ev_expression hu p r a b t Q P ⟨y,hy⟩)

theorem corrected (ho : IsOpen U) (hc : IsConnected U) (hu : Admissible U)
    {T : Set (J → ℂ)} (hT : Determines T)
    (p : I → Place J) (r : I → Fin N)
    (hmain : Function.Injective (fun i => ((p i).main,r i)))
    (hother : ∀ i j, (p i).other ≠ some (p j).main)
    (a b : J → ℂ) (Q : Totals J ℂ) (P : I → Totals J ℂ)
    (h : ∀ t ∈ T, ∀ z ∈ U,
      eval (values a b t (point N z)) Q +
        ∑ i, eval (Sum.elim t (point N z)) ((p i).corrected (r i)) *
          eval (values a b t (point N z)) (P i) = 0) :
    Q = 0 ∧ ∀ i, P i = 0 := by
  letI := isDomain ho hc
  letI := charZero hc
  apply (differential U ho hu N).corrected hT p r hmain hother a b Q P
  intro t ht
  change expression hu p r a b t Q P = 0
  apply SliceAnalytic.ext
  intro z
  exact (ev_expression hu p r a b t Q P z).trans (h t ht z.val z.property)

end SliceAnalytic
#print axioms SliceAnalytic.ev_expression
#print axioms SliceAnalytic.relation_on
#print axioms SliceAnalytic.corrected
