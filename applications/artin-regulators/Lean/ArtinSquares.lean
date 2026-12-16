import Mathlib

/-!
The rational scaling and odd-return arguments of Lemma 4.6.
The input identities are those of the rational symbol space (§4).
Everything is homogeneous at infinity. The last result checks the
eleven-step certificate for the quintic, without a numerical root.
-/
noncomputable section
namespace ArtinRegulators.Squares

variable {F V : Type} [Field F] [CharZero F] [AddCommGroup V] [Module ℚ V]

/-- A rational functional after quotienting by squares. -/
structure Test (F : Type) [Field F] where
  f : F → ℚ
  zero : f 0 = 0
  one : f 1 = 0
  inv : ∀ x, f x⁻¹ = -f x
  comp : ∀ x, f (1-x) = -f x
  neg : ∀ x, f (-x) = -f x
  five : ∀ a v, a ≠ 0 → a ≠ 1 → v ≠ 0 → v ≠ 1 → a*v ≠ 1 →
    f v - f (a*v) + f a - f (a*((1-v)/(1-a*v))) + f ((1-v)/(1-a*v)) = 0

namespace Test
variable (T : Test F)

omit [CharZero F] in
theorem complete (a v : F) (ha : a ≠ 0) (ha' : a ≠ 1) :
    T.f v - T.f (a*v) + T.f a - T.f (a*((1-v)/(1-a*v))) + T.f ((1-v)/(1-a*v)) = 0 := by
  by_cases h : v = 0
  · simp [h,T.zero,T.one]
  by_cases h' : v = 1
  · simp [h',T.zero,T.one]
  by_cases h'' : a*v = 1
  · have e : v = a⁻¹ := by field_simp; rw [mul_comm]; assumption
    rw [h'',e]
    simp [T.zero,T.one,T.inv]
  exact T.five a v ha ha' h h' h''

omit [CharZero F] in
theorem shift (x : F) : T.f (1+x) = T.f x := by
  rw [← sub_neg_eq_add,T.comp,T.neg,neg_neg]

theorem natural (n : ℕ) (hn : 0 < n) : ∀ x, T.f (n*x) = T.f x := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk0 : (k : F) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
    have hk1 : (k : F)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hneg : -(k : F) ≠ 1 := by
      intro h; apply hk1; rw [← h]; ring
    have hfk : T.f k = 0 := by simpa [T.one] using ih 1
    intro y
    let x := (((k:F)+1)*y - 1)/k
    have hx : 1 + k*x = ((k:F)+1)*y := by dsimp [x]; field_simp; ring
    let q := (1-x)/(1+k*x)
    have hq : T.f q = -T.f x := by
      have e := T.complete (-k) x (neg_ne_zero.mpr hk0) hneg
      simp only [neg_mul,sub_neg_eq_add,T.neg,hfk,ih] at e
      dsimp [q]; linarith
    have hy : T.f y = T.f (1+k*q) * (-1) := by
      by_cases hz : y = 0
      · have h : q = 0 := by simp [q,hx,hz]
        simp [hz,h,T.one,T.zero]
      have h : 1+k*q = y⁻¹ := by
        have e : 1+k*x ≠ 0 := by rw [hx]; exact mul_ne_zero hk1 hz
        dsimp [q]
        field_simp
        linear_combination -hx
      rw [h,T.inv]; ring
    rw [Nat.cast_succ,← hx,T.shift,ih]
    rw [T.shift,ih,hq] at hy
    linarith

theorem scale (r : ℚ) (hr : r ≠ 0) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ x, T.f (r*x) = s * T.f x := by
  have h (x : F) : T.f (r*x) = T.f (r.num*x) := by
    rw [← T.natural r.den r.den_pos ((r:F)*x),Rat.cast_def]
    congr 1
    have hn : (r.den : F) ≠ 0 := by exact_mod_cast r.den_ne_zero
    field_simp
  have hn : r.num ≠ 0 := by simpa using hr
  have hs := T.natural r.num.natAbs (Int.natAbs_pos.mpr hn)
  rcases lt_or_gt_of_ne hn with ht|ht
  · refine ⟨-1,Or.inr rfl,fun x => ?_⟩
    have e : (r.num : F) = -(r.num.natAbs : F) := by
      exact_mod_cast (show r.num = -(r.num.natAbs : ℤ) by omega)
    rw [h,e,neg_mul,T.neg,hs]; simp
  · refine ⟨1,Or.inl rfl,fun x => ?_⟩
    have e : (r.num : F) = (r.num.natAbs : F) := by
      rw [← Int.cast_natCast]; congr 1; omega
    rw [h,e,hs]; simp
end Test

/-- Steps are stored in reverse chronological order. -/
def step (a : F) (r : ℚ) (p : F × F) : F × F :=
  (p.2+r*p.1,p.2+a*r*p.1)

def walk (a : F) (rs : List ℚ) : F × F := rs.foldr (step a) (0,1)

omit [CharZero F] in
theorem walk_cons (a : F) (r : ℚ) (rs : List ℚ) :
    walk a (r::rs) = step a r (walk a rs) := rfl

def Returns (a : F) := ∃ rs : List ℚ, 0 ∉ rs ∧ rs.length % 2 = 1 ∧ (walk a rs).1 = 0

def D (T : Test F) (a : F) (p : F × F) := T.f (p.1/p.2) - T.f (a*(p.1/p.2))

variable (T : Test F) {a : F} (ha : a ≠ 0) (ha' : a ≠ 1)
include ha' in
theorem nonzero {p : F × F} (hp : p ≠ 0) {r : ℚ} (hr : r ≠ 0) : step a r p ≠ 0 := by
  intro e
  have h₁ : p.2+r*p.1 = 0 := congrArg Prod.fst e
  have h₂ : p.2+a*r*p.1 = 0 := congrArg Prod.snd e
  have h : (a-1)*r*p.1 = 0 := by linear_combination h₂ - h₁
  have hn : (r : F) ≠ 0 := by exact_mod_cast hr
  have hx := (mul_eq_zero.mp h).resolve_left (mul_ne_zero (sub_ne_zero.mpr ha') hn)
  simp only [hx,mul_zero,add_zero] at h₁
  exact hp (Prod.ext hx h₁)

include ha ha' in
theorem change {p : F × F} (hp : p ≠ 0) {r : ℚ} (hr : r ≠ 0) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ D T a (step a r p) = s * D T a p - T.f a := by
  obtain ⟨s,hs,h⟩ := T.scale r hr
  refine ⟨s,hs,?_⟩
  by_cases hz : p.2 = 0
  · have h₁ : p.1 ≠ 0 := fun h => hp (Prod.ext h hz)
    have hn : (r : F) ≠ 0 := by exact_mod_cast hr
    have e : (step a r p).1/(step a r p).2 = a⁻¹ := by
      simp only [step,hz,zero_add]; field_simp
    simp [D,e,hz,T.inv,ha,T.zero,T.one]
  · let x := p.1/p.2
    have he : (step a r p).1/(step a r p).2 = (1- -(r*x))/(1-a* -(r*x)) := by
      have e₁ : 1- -(r*x) = (p.2+r*p.1)/p.2 := by dsimp [x]; field_simp; ring
      have e₂ : 1-a* -(r*x) = (p.2+a*r*p.1)/p.2 := by dsimp [x]; field_simp; ring
      rw [e₁,e₂,div_div_div_cancel_right₀ hz]; rfl
    have e := T.complete a (-(r*x)) ha ha'
    rw [← he,mul_neg,show a*(r*x) = r*(a*x) by ring,T.neg,T.neg,h,h] at e
    unfold D
    dsimp only [x] at e
    linarith

include ha ha' in
theorem parity (rs : List ℚ) (h : 0 ∉ rs) :
    walk a rs ≠ 0 ∧ ∃ m k : ℤ, m = rs.length + 2*k ∧ D T a (walk a rs) = m*T.f a := by
  induction rs with
  | nil => exact ⟨by simp [walk],0,0,by simp [D,walk,T.zero]⟩
  | cons r rs ih =>
    obtain ⟨hr,hs⟩ := not_or.mp (mt List.mem_cons.mpr h)
    obtain ⟨hp,m,k,hm,hd⟩ := ih hs
    have hn := Ne.symm hr
    obtain ⟨s,hsg,e⟩ := change T ha ha' hp hn
    refine ⟨nonzero ha' hp hn,s*m-1,if s = 1 then k-1 else -k-rs.length-1,?_,?_⟩
    · simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      rcases hsg with rfl|rfl <;> norm_num <;> omega
    · rw [walk_cons,e,hd]; push_cast; ring

include ha ha' in
theorem vanish (h : Returns a) : T.f a = 0 := by
  obtain ⟨rs,hr,ho,hc⟩ := h
  obtain ⟨_,m,k,hm,hD⟩ := parity T ha ha' rs hr
  have hn : m ≠ 0 := by omega
  have hn' : (m : ℚ) ≠ 0 := by exact_mod_cast hn
  simp only [D,hc,zero_div,mul_zero,T.zero,sub_self] at hD
  exact (mul_eq_zero.mp hD.symm).resolve_left hn'

set_option maxHeartbeats 1600000 in
/-- Eleven steps from the supplied recurrence. -/
theorem quintic (a : F) (h : a^5 = a+1) : Returns a := by
  refine ⟨[-16,-60/59,5/113,-177/64,113/79,-512/117,553/71,-39/32,1/70,1,1],?_,rfl,?_⟩
  · norm_num
  · norm_num [walk,step]
    linear_combination 15*h

/-- The normalized symbol identities. Inputs outside the domain have
symbol zero. The five-term relation only needs ordinary arguments. -/
structure Rules (z : F → V) : Prop where
  zero : z 0 = 0
  one : z 1 = 0
  inv : ∀ x, z x⁻¹ = -z x
  comp : ∀ x, z (1-x) = -z x
  dup : ∀ x, z (x^2) = (2:ℚ) • (z x + z (-x))
  five : ∀ a v, a ≠ 0 → a ≠ 1 → v ≠ 0 → v ≠ 1 → a*v ≠ 1 →
    z v - z (a*v) + z a - z (a*((1-v)/(1-a*v))) + z ((1-v)/(1-a*v)) = 0

/-- Passing to the quotient by squares, tested by rational linear forms.
The general existence of a returning list is the continuant problem. -/
theorem in_span {z : F → V} (h : Rules z) (a : F) (ret : Returns a) :
    z a ∈ Submodule.span ℚ (Set.range fun x : F => z (x^2)) := by
  let W := Submodule.span ℚ (Set.range fun x : F => z (x^2))
  by_cases ha : a = 0
  · rw [ha,h.zero]; exact W.zero_mem
  by_cases ha' : a = 1
  · rw [ha',h.one]; exact W.zero_mem
  by_contra hn
  obtain ⟨φ,hφ,hw⟩ := W.exists_dual_map_eq_bot_of_notMem hn inferInstance
  let T : Test F :=
    { f := fun x => φ (z x)
      zero := by simp [h.zero]
      one := by simp [h.one]
      inv := by intro x; simp [h.inv]
      comp := by intro x; simp [h.comp]
      neg := by
        intro x
        have hx : φ (z (x^2)) ∈ W.map φ :=
          ⟨_,Submodule.subset_span ⟨x,rfl⟩,rfl⟩
        rw [hw,Submodule.mem_bot,h.dup,map_smul,map_add,smul_eq_mul] at hx
        linarith
      five := by
        intro b v hb hb' hv hv' hne
        simpa using congrArg φ (h.five b v hb hb' hv hv' hne) }
  exact hφ (vanish T ha ha' ret)

theorem square_span {z : F → V} (h : Rules z)
    (hspan : Submodule.span ℚ (Set.range z) = ⊤)
    (ret : ∀ a : F, a ≠ 0 → a ≠ 1 → Returns a) :
    Submodule.span ℚ (Set.range fun x : F => z (x^2)) = ⊤ := by
  apply top_unique
  rw [← hspan]
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  by_cases ha : a = 0
  · rw [ha,h.zero]; exact Submodule.zero_mem _
  by_cases ha' : a = 1
  · rw [ha',h.one]; exact Submodule.zero_mem _
  exact in_span h a (ret a ha ha')

end ArtinRegulators.Squares
#print axioms ArtinRegulators.Squares.Test.scale
#print axioms ArtinRegulators.Squares.vanish
#print axioms ArtinRegulators.Squares.quintic
#print axioms ArtinRegulators.Squares.in_span
#print axioms ArtinRegulators.Squares.square_span
