import RoughPrime
import IdealPacking

/-!
# Mass carried by multiples of one prime ideal

Roughness excludes small primes. For a larger prime the packing estimate
bounds the number of points in the zero residue class. The argument uses
only a one-sided upper bound for the weights.
-/
noncomputable section
open NumberField Finset RoughPrime Real
open scoped Classical
namespace PrimeIncidence
variable {F : Type} [Field F] [NumberField F]
theorem bound (S : Finset (𝓞 F)) {W H A V : ℝ} (hw : 0 < W) (hh : 0 < H) (ha : 0 ≤ A)
    (hv : 0 ≤ V) (hz : ∀ x ∈ S, x ≠ 0) (hr : ∀ x ∈ S, rough F W x)
    (hb : ∀ x ∈ S, ∀ σ : F →+* ℂ, ‖σ (algebraMap (𝓞 F) F x)‖ ≤ A*H)
    (p : S → ℝ) (hp : ∀ x, p x ≤ V / H^Module.finrank ℚ F) (q : Pr F) :
    (∑ x : S with x.val ∈ q.asIdeal, p x) ≤ (4*A)^Module.finrank ℚ F * V / W := by
  let T := (univ : Finset S).filter fun x => x.val ∈ q.asIdeal
  change (∑ x ∈ T, p x) ≤ _
  obtain he|⟨x,hx⟩ := T.eq_empty_or_nonempty
  · rw [he, sum_empty]; positivity
  have hn : W < (Ideal.absNorm q.asIdeal : ℝ) := by
    by_contra! he
    exact hr x.val x.property q ((SingularProduct.mem_primesUpTo F hw q).mpr he)
      (mem_filter.mp hx).2
  let v := V / H^Module.finrank ℚ F
  have h := IdealPacking.mass T (fun y : S => y.val) Subtype.val_injective
    q.asIdeal q.ne_bot (fun _ => v) ha hh hv
    (fun y _ => hz _ y.property) (fun _ hy => (mem_filter.mp hy).2)
    (fun y _ => hb _ y.property)
    (fun _ _ => (abs_of_nonneg (by unfold v; positivity : 0 ≤ v)).le)
  refine (sum_le_sum (fun y (_ : y ∈ T) => (hp y).trans (le_abs_self v))).trans (h.trans ?_)
  rw [mul_one_div]
  exact div_le_div_of_nonneg_left (by positivity) hw hn.le

end PrimeIncidence
#print axioms PrimeIncidence.bound
