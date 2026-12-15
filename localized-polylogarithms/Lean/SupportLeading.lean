import SupportDifference

/-!
# Replacing compensated differences at a point

P marks directions in which the coefficient has bounded difference
degree. Products whose corresponding shifts differ by such directions
have equal action on P-invariant functions. Hence their difference lowers
the degree by one. The transfer to pure differences uses only a finite
set of translates of the point, even when the hypothesis is local.
-/
noncomputable section
open SupportDifference
namespace SupportLeading
set_option maxHeartbeats 1700000

variable {E : Type*} [AddCommGroup E]

/-- Strict degree, defined entirely in terms of finite differences. -/
def Degree (P : E → Prop) (n : ℕ) (f : E → ℝ) : Prop :=
  ∀ vs : List E, vs.length = n → (∀ v ∈ vs, P v) → product vs f = 0

theorem Degree.zero {P : E → Prop} {f : E → ℝ} (h : Degree P 0 f) : f = 0 :=
  h [] rfl (by simp)

theorem Degree.invariant {P : E → Prop} {f : E → ℝ} (h : Degree P 1 f)
    (u v : E) (hp : P (u-v)) : delta u f = delta v f := by
  have he : delta (u-v) f = 0 := by
    simpa only [product_cons,product_nil,mul_one] using h [u-v] rfl (by simpa using hp)
  funext x
  have hx := congrFun he (x+v)
  rw [delta_apply,Pi.zero_apply,sub_eq_zero,show x+v+(u-v) = x+u by abel] at hx
  rw [delta_apply,delta_apply,hx]

theorem product_same {P : E → Prop} {xs ys : List E}
    (hpair : List.Forall₂ (fun x y => P (x-y)) xs ys)
    (f : E → ℝ) (hf : Degree P 1 f) : product xs f = product ys f := by
  induction hpair with
  | nil => rfl
  | @cons u v us vs huv _ ih =>
    have hu : Commute (delta u) (product us) :=
      SliceDifferentiation.commute_product us delta (delta_commute u)
    have hv : Commute (delta v) (product us) :=
      SliceDifferentiation.commute_product us delta (delta_commute v)
    rw [product_cons,product_cons,hu.eq,Module.End.mul_apply,hf.invariant u v huv,
      ← Module.End.mul_apply,← hv.eq,Module.End.mul_apply,ih]
    rfl

/-- A compensated product and its pure counterpart agree in top degree. -/
theorem lower {P : E → Prop} {xs ys : List E}
    (hpair : List.Forall₂ (fun x y => P (x-y)) xs ys)
    {n : ℕ} {f : E → ℝ} (hf : Degree P (n+1) f) :
    Degree P n ((product xs - product ys) f) := by
  intro vs hv hp
  have hg : Degree P 1 (product vs f) := by
    intro us hu hpu
    rw [← Module.End.mul_apply,← product_append]
    apply hf _ (by rw [List.length_append,hu,hv,Nat.add_comm])
    intro u h
    exact (List.mem_append.mp h).elim (hpu u) (hp u)
  rw [← Module.End.mul_apply,
    ((product_commute vs xs).sub_right (product_commute vs ys)).eq,
    Module.End.mul_apply,LinearMap.sub_apply,product_same hpair _ hg,sub_self]

/-- Vanishing on translates by at most n permitted steps. -/
def Vanishes (Q : E → Prop) (x : E) (n : ℕ) (f : E → ℝ) : Prop :=
  ∀ ts : List E, ts.length ≤ n → (∀ u ∈ ts, Q u) → f (x + ts.sum) = 0

namespace Vanishes

variable {Q : E → Prop} {x : E} {n : ℕ} {f g : E → ℝ}

theorem here (h : Vanishes Q x n f) : f x = 0 := by
  simpa using h [] (by simp) (by simp)

theorem sub (hf : Vanishes Q x n f) (hg : Vanishes Q x n g) :
    Vanishes Q x n (f-g) := by
  intro ts ht hm
  rw [Pi.sub_apply,hf ts ht hm,hg ts ht hm,sub_zero]

theorem step {u : E} (h : Vanishes Q x (n+1) f) (hu : Q u) :
    Vanishes Q x n (delta u f) := by
  intro ts ht hm
  have hs := h (u :: ts) (by simpa using ht) (by simpa using And.intro hu hm)
  rw [List.sum_cons,add_comm u,← add_assoc] at hs
  rw [delta_apply,hs,h ts (by omega) hm,sub_zero]

theorem apply_product {vs : List E} (h : Vanishes Q x (n + vs.length) f)
    (hv : ∀ v ∈ vs, Q v) : Vanishes Q x n (product vs f) := by
  induction vs generalizing n with
  | nil => simpa using h
  | cons u vs ih =>
    rw [product_cons,Module.End.mul_apply]
    have h' : Vanishes Q x ((n+1) + vs.length) f := by
      rwa [show n + 1 + vs.length = n + (u :: vs).length by simp; omega]
    exact (ih h' (fun v h => hv v (List.mem_cons_of_mem _ h))).step (hv u (by simp))

theorem power {vs : List E} (h : Vanishes Q x (n * vs.length) f)
    (hv : ∀ v ∈ vs, Q v) : (product vs ^ n) f x = 0 := by
  induction n generalizing f with
  | zero => exact h.here
  | succ n ih =>
    rw [pow_succ,Module.End.mul_apply]
    rw [Nat.succ_mul] at h
    exact ih (h.apply_product hv)

end Vanishes

/-- Local transfer with a bound on the number of translations. -/
theorem transfer (P : E → Prop) (xs ys : List E)
    (hpair : List.Forall₂ (fun x y => P (x-y)) xs ys)
    (d : ℕ) (f : E → ℝ)
    (hf : ∀ vs : List E, vs.length = d+1 → (∀ u ∈ vs, P u) → product vs f = 0)
    (x : E)
    (hz : ∀ ts : List E, ts.length ≤ d*xs.length → (∀ u ∈ ts, u ∈ xs ∨ u ∈ ys) →
      product ys f (x+ts.sum) = 0) :
    (product xs ^ (d+1)) f x = 0 := by
  let Q := fun u => u ∈ xs ∨ u ∈ ys
  have hx : ∀ u ∈ xs, Q u := fun _ h => Or.inl h
  have hy : ∀ u ∈ ys, Q u := fun _ h => Or.inr h
  change Degree P (d+1) f at hf
  change Vanishes Q x (d*xs.length) (product ys f) at hz
  induction d generalizing f with
  | zero =>
    rw [pow_one,product_same hpair f hf]
    exact hz.here
  | succ d ih =>
    let g := (product xs - product ys) f
    have hg : Vanishes Q x (d*xs.length) (product ys g) := by
      have hc := (product_commute ys xs).sub_right (product_commute ys ys)
      rw [show product ys g = (product xs - product ys) (product ys f) from
        DFunLike.congr_fun hc.eq f,LinearMap.sub_apply]
      rw [Nat.succ_mul] at hz
      apply Vanishes.sub (hz.apply_product hx)
      exact Vanishes.apply_product (vs:=ys) (by rwa [← hpair.length_eq]) hy
    have he := ih g (lower hpair hf) hg
    have hfg : product xs f = g + product ys f := (sub_add_cancel _ _).symm
    rw [pow_succ,Module.End.mul_apply,hfg,map_add,Pi.add_apply,he,hz.power hx,zero_add]

end SupportLeading
#print axioms SupportLeading.lower
#print axioms SupportLeading.transfer
