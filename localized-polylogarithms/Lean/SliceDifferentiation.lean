import Mathlib

/-!
# Eliminating the auxiliary derivatives on a polynomial slice

The filtration is indexed by strict degree, so level zero is zero and
level D+1 permits degree D. A derivative in y preserves every level.
A derivative in v lowers the level by one. The list products are ordered
products of endomorphisms. Commutation is only needed to transfer an
annihilator and to collect the powers of the y derivatives.
-/
noncomputable section
namespace SliceDifferentiation
set_option maxHeartbeats 1200000

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

structure Filtration (R E : Type*) [Ring R] [AddCommGroup E] [Module R E] where
  level : ℕ → Submodule R E
  base : level 0 = ⊥
  mono : Monotone level

variable (V : Filtration R E) {A B C D : Module.End R E} {x : E}

def Preserves (A : Module.End R E) : Prop :=
  ∀ n x, x ∈ V.level n → A x ∈ V.level n

def Lowers (A : Module.End R E) : Prop :=
  ∀ n x, x ∈ V.level (n+1) → A x ∈ V.level n

theorem nilpotent (h : Lowers V A) (n : ℕ) (hx : x ∈ V.level n) : (A^n) x = 0 := by
  induction n generalizing x with
  | zero =>
    rw [V.base,Submodule.mem_bot] at hx
    simpa using hx
  | succ n ih =>
    rw [pow_succ,Module.End.mul_apply]
    exact ih (h n x hx)

theorem power_identity (h : Commute A D) (hd : D x = 0) (n : ℕ) :
    (A^n) x = ((A-D)^n) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,← ih,
      LinearMap.sub_apply,← Module.End.mul_apply D,(h.symm.pow_right n).eq,
      Module.End.mul_apply,hd,map_zero,sub_zero]

theorem annihilate (d : ℕ) (hx : x ∈ V.level (d+1))
    (hl : Lowers V (A-D)) (hc : Commute A D) (hd : D x = 0) :
    (A^(d+1)) x = 0 :=
  (power_identity hc hd _).trans (nilpotent V hl _ hx)

/-- An operator and its tangential replacement have equal leading action. -/
def Leading (A B : Module.End R E) : Prop :=
  Preserves V A ∧ Preserves V B ∧ Lowers V (A-B)

theorem derivative (ha : Preserves V A) (hb : Lowers V B) :
    Leading V A (A-B) := by
  refine ⟨ha,?_,by rw [sub_sub_cancel]; exact hb⟩
  intro n y hy
  rw [LinearMap.sub_apply]
  exact (V.level n).sub_mem (ha n y hy) (hb n y (V.mono (Nat.le_succ _) hy))

variable {V}

theorem Leading.mul (h : Leading V A B) (g : Leading V C D) :
    Leading V (A*C) (B*D) := by
  refine ⟨fun n y hy => h.1 n _ (g.1 n y hy),fun n y hy => h.2.1 n _ (g.2.1 n y hy),?_⟩
  intro n y hy
  have he : A*C - B*D = (A-B)*C + B*(C-D) := by rw [sub_mul,mul_sub]; abel
  rw [he,LinearMap.add_apply,Module.End.mul_apply,Module.End.mul_apply]
  exact (V.level n).add_mem (h.2.2 n _ (g.1 _ y hy)) (h.2.1 n _ (g.2.2 n y hy))

theorem leading_one (V : Filtration R E) : Leading V 1 1 :=
  ⟨fun _ _ h => h, fun _ _ h => h,fun _ _ _ => by simp⟩

theorem Leading.pow (h : Leading V A B) (n : ℕ) : Leading V (A^n) (B^n) := by
  induction n with
  | zero => simpa using leading_one V
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

variable {ι κ : Type*}
theorem leading_product (xs : List ι) (a b : ι → Module.End R E)
    (h : ∀ i, Leading V (a i) (b i)) :
    Leading V (xs.map a).prod (xs.map b).prod := by
  induction xs with
  | nil => exact leading_one V
  | cons i xs ih => simp only [List.map_cons,List.prod_cons]; exact (h i).mul ih

theorem commute_product (xs : List ι) (a : ι → Module.End R E) (h : ∀ i, Commute B (a i)) :
    Commute B (xs.map a).prod := by
  induction xs with
  | nil => exact Commute.one_right _
  | cons i xs ih => simp only [List.map_cons,List.prod_cons]; exact (h i).mul_right ih

theorem product_power (xs : List ι) (a : ι → Module.End R E)
    (h : ∀ i j, Commute (a i) (a j)) (n : ℕ) :
    (xs.map a).prod ^ n = (xs.map fun i => (a i)^n).prod := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons,List.prod_cons]
    rw [(commute_product xs a (h i)).mul_pow,ih]

theorem repeat_product (ys : List κ) (A : Module.End R E) :
    (ys.map fun _ => A).prod = A ^ ys.length := by
  induction ys with
  | nil => simp
  | cons l ys ih => simp only [List.map_cons,List.prod_cons,List.length_cons,ih,pow_succ']

/-- The exact order (k+1)(d+1)² in each surviving variable. The same
pool indices may denote different auxiliary coordinates for each i. -/
theorem mixed (V : Filtration R E) (xs : List ι) (ys : List κ)
    (a : ι → Module.End R E) (b : ι → κ → Module.End R E)
    (ha : ∀ i, Preserves V (a i)) (hb : ∀ i l, Lowers V (b i l))
    (haa : ∀ i j, Commute (a i) (a j)) (hab : ∀ i j l, Commute (a i) (b j l))
    (d k : ℕ) (hlen : ys.length = k+1) (hx : x ∈ V.level (d+1))
    (ht : (xs.map fun i => (ys.map fun l => (a i - b i l)^(d+1)).prod).prod x = 0) :
    (xs.map fun i => (a i)^((k+1)*(d+1)^2)).prod x = 0 := by
  let c := fun i => (a i)^((k+1)*(d+1))
  let t := fun i => (ys.map fun l => (a i - b i l)^(d+1)).prod
  have hl (i) : Leading V (c i) (t i) := by
    have he := leading_product ys (fun _ => (a i)^(d+1))
      (fun l => (a i - b i l)^(d+1)) (fun l => (derivative V (ha i) (hb i l)).pow _)
    rw [repeat_product,hlen,← pow_mul,Nat.mul_comm] at he
    exact he
  have hc (i j) : Commute (c i) (t j) := by
    apply Commute.pow_left
    exact commute_product ys _ (fun l => ((haa i j).sub_right (hab i j l)).pow_right _)
  have hm : Commute (xs.map c).prod (xs.map t).prod :=
    (commute_product xs c (fun i => (commute_product xs t (hc i)).symm)).symm
  have hq := annihilate V d hx (leading_product xs c t hl).2.2 hm ht
  rw [product_power xs c (fun i j => ((haa i j).pow_left _).pow_right _)] at hq
  simpa only [c,← pow_mul, Nat.mul_assoc, sq] using hq

end SliceDifferentiation
#print axioms SliceDifferentiation.power_identity
#print axioms SliceDifferentiation.annihilate
#print axioms SliceDifferentiation.mixed
