import GoncharovCutAffine

/-!
# Specialization of cyclic words by simultaneous affine normalization

For a valuation ring and a map to a field, a nonconstant finite tuple can be
translated and rescaled into the ring with at least two distinct reductions.
Its reduced affine class is independent of the choice. This implements the
normalization of §2.2 of Charlton–Matveiakin–Radchenko–Rudenko in weights ≥ 2.
The scale can be a difference of entries, so discreteness is unnecessary.
-/
noncomputable section
open scoped Classical
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 1500000

variable {K k : Type*} [Field K] [Field k]
  {O : ValuationSubring K} (r : O →+* k)

def Flat {X Y : Type*} (L : List X) (f : X → Y) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, f x = f y

def res (x : K) : k := if h : x ∈ O then r ⟨x,h⟩ else 0

@[simp] theorem res_zero : res r 0 = 0 := by
  rw [res,dif_pos O.zero_mem]
  exact map_zero r

@[simp] theorem res_one : res r 1 = 1 := by
  rw [res,dif_pos O.one_mem]
  exact map_one r

theorem res_add {x y : K} (hx : x ∈ O) (hy : y ∈ O) :
    res r (x+y) = res r x + res r y := by
  rw [res,dif_pos (O.add_mem x y hx hy),res,dif_pos hx,res,dif_pos hy]
  exact map_add r ⟨x,hx⟩ ⟨y,hy⟩

theorem res_mul {x y : K} (hx : x ∈ O) (hy : y ∈ O) :
    res r (x*y) = res r x * res r y := by
  rw [res,dif_pos (O.mul_mem x y hx hy),res,dif_pos hx,res,dif_pos hy]
  exact map_mul r ⟨x,hx⟩ ⟨y,hy⟩

/-- The same affine change is applied to every position. -/
structure Normal (L : List K) (m t : K) : Prop where
  unit : m ≠ 0
  integral : ∀ x ∈ L, m*x+t ∈ O
  separates : Flat L (fun x => res r (m*x+t)) → Flat L id

theorem dominant (O : ValuationSubring K) (L : List K) (a : K) :
    (∀ x ∈ L, x = a) ∨
    ∃ y ∈ L, y ≠ a ∧ ∀ x ∈ L, (x-a)/(y-a) ∈ O := by
  induction L with
  | nil => exact .inl (by simp)
  | cons z L ih =>
    rcases ih with h | ⟨y,hy,hy',h⟩
    · by_cases hz : z = a
      · exact .inl (by simpa [hz] using h)
      · right
        refine ⟨z,by simp,hz,?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · rw [div_self (sub_ne_zero.mpr hz)]; exact O.one_mem
        · rw [h x hx,sub_self,zero_div]; exact O.zero_mem
    · right
      by_cases hz : (z-a)/(y-a) ∈ O
      · exact ⟨y,by simp [hy],hy',by simpa using And.intro hz h⟩
      · have hn : z ≠ a := by
          intro he
          rw [he,sub_self,zero_div] at hz
          exact hz O.zero_mem
        have hinv := (O.mem_or_inv_mem ((z-a)/(y-a))).resolve_left hz
        rw [inv_div] at hinv
        refine ⟨z,by simp,hn,?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · rw [div_self (sub_ne_zero.mpr hn)]; exact O.one_mem
        · rw [← div_mul_div_cancel₀ (sub_ne_zero.mpr hy')]
          exact O.mul_mem _ _ (h x hx) hinv

theorem exists_normal (L : List K) : ∃ m t, Normal r L m t := by
  cases L with
  | nil => exact ⟨1,0,one_ne_zero,by simp,by simp [Flat]⟩
  | cons a L =>
    rcases dominant O (a::L) a with h | ⟨y,hy,hy',h⟩
    · refine ⟨1,-a,one_ne_zero,fun x hx => ?_,fun _ x hx y hy => ?_⟩
      · rw [h x hx,one_mul,add_neg_cancel]; exact O.zero_mem
      · exact (h x hx).trans (h y hy).symm
    · have hne := sub_ne_zero.mpr hy'
      have he (x : K) : (y-a)⁻¹*x + (-a/(y-a)) = (x-a)/(y-a) := by
        simp only [div_eq_mul_inv]
        ring
      refine ⟨(y-a)⁻¹,-a/(y-a),inv_ne_zero hne,fun x hx => ?_,fun hf => ?_⟩
      · rw [he]; exact h x hx
      · have heq := hf y hy a (by simp)
        dsimp only at heq
        rw [he,div_self hne,he,sub_self,zero_div,res_one,res_zero] at heq
        exact (one_ne_zero heq).elim

def reduced (L : List K) (m t : K) := cor (Arel k) (L.map fun x => res r (m*x+t))

theorem reduced_eq_aux {L : List K} {m t n u : K} (h : Normal r L m t)
    (h' : Normal r L n u) (hn : n/m ∈ O) : reduced r L m t = reduced r L n u := by
  cases L with
  | nil => rfl
  | cons a L =>
    have he (x : K) : n*x+u = n/m*(m*x+t) + (u-n/m*t) := by
      field_simp [h.unit]
      ring
    have hu : u-n/m*t ∈ O := by
      have ha := O.toSubring.sub_mem (h'.integral a (by simp))
        (O.mul_mem _ _ hn (h.integral a (by simp)))
      rw [he a,add_sub_cancel_left] at ha
      exact ha
    have hm (x : K) (hx : x ∈ a::L) :
        res r (n*x+u) = res r (n/m) * res r (m*x+t) + res r (u-n/m*t) := by
      rw [he x,res_add r (O.mul_mem _ _ hn (h.integral x hx)) hu,
        res_mul r hn (h.integral x hx)]
    by_cases hz : res r (n/m) = 0
    · have heq := h'.separates (fun x hx y hy => by dsimp only; rw [hm x hx,hm y hy,hz,zero_mul,zero_mul])
      let d := res r (n*a+u) - res r (m*a+t)
      have heL : (a::L).map (fun x => res r (n*x+u)) =
          ((a::L).map (fun x => res r (m*x+t))).map (fun x => x+d) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro x hx
        rw [show x = a from heq x hx a (by simp)]
        simp [d]
      rw [reduced,reduced,heL,translate _ le_rfl]
    · let c := Units.mk0 (res r (n/m)) hz
      have heL : (a::L).map (fun x => res r (n*x+u)) =
          ((a::L).map (fun x => res r (m*x+t))).map
            (fun x => (c:k)*x + res r (u-n/m*t)) := by
        rw [List.map_map]
        exact List.map_congr_left hm
      rw [reduced,reduced,heL,affine_invariant _ le_rfl]

theorem reduced_eq {L : List K} {m t n u : K} (h : Normal r L m t)
    (h' : Normal r L n u) : reduced r L m t = reduced r L n u := by
  rcases O.mem_or_inv_mem (n/m) with hn | hn
  · exact reduced_eq_aux r h h' hn
  · rw [inv_div] at hn
    exact (reduced_eq_aux r h' h hn).symm

def word (L : List K) :=
  reduced r L (exists_normal r L).choose (exists_normal r L).choose_spec.choose

theorem word_normal {L : List K} {m t : K} (h : Normal r L m t) :
    word r L = reduced r L m t :=
  reduced_eq r (exists_normal r L).choose_spec.choose_spec h

theorem word_integral {L : List K} (hi : ∀ x ∈ L, x ∈ O) (hn : ¬ Flat L (res r)) :
    word r L = cor (Arel k) (L.map (res r)) := by
  have he : Normal r L 1 0 := ⟨one_ne_zero,by simpa using hi,
    fun h => (hn (by simpa using h)).elim⟩
  rw [word_normal r he]
  simp only [reduced,one_mul,add_zero]

end GoncharovCut.Presentation.Spec
#print axioms GoncharovCut.Presentation.Spec.exists_normal
#print axioms GoncharovCut.Presentation.Spec.reduced_eq
#print axioms GoncharovCut.Presentation.Spec.word_integral
