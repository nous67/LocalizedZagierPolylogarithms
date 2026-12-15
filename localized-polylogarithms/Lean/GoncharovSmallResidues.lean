import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Tactic.Ring

/-!
# Short signed representatives modulo a prime

A collision among the points of a square of side ⌊√p⌋ + 1 produces
a nonzero signed numerator and a positive denominator, both bounded by
⌊√p⌋. Thus the short positive residues together with the sign generate
all units.
-/
namespace GoncharovFarey
variable (p : ℕ) [hp : Fact p.Prime]

/-- The residues used as generators. -/
def short : Set (ZMod p)ˣ :=
  {x | x = -1 ∨ ∃ a : ℕ, 0 < a ∧ a ≤ p.sqrt ∧ (x : ZMod p) = a}

/-- A positive short natural number is nonzero in the residue field. -/
theorem short_ne_zero {a : ℕ} (ha : 0 < a) (hb : a ≤ p.sqrt) :
    (a : ZMod p) ≠ 0 := by
  rw [← ZMod.val_ne_zero, ZMod.val_natCast_of_lt (hb.trans_lt
    (Nat.sqrt_lt_self hp.out.one_lt))]
  exact ha.ne'

/-- Thue's short congruence, with the denominator chosen positive. -/
theorem short_representative (t : ZMod p) (ht : t ≠ 0) :
    ∃ (s : ℤ) (b : ℕ), 0 < |s| ∧ |s| ≤ (p.sqrt : ℤ) ∧
      0 < b ∧ b ≤ p.sqrt ∧ (s : ZMod p) = t * (b : ZMod p) := by
  let A := Fin (p.sqrt + 1)
  let f : A × A → ZMod p := fun x => (x.1.val : ZMod p) - t * x.2.val
  have hcard : Fintype.card (ZMod p) < Fintype.card (A × A) := by
    unfold A
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_sqrt _
  obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hlt (a : A) : a.val ≤ p.sqrt := Nat.le_of_lt_succ a.isLt
  have hd : x.2.val ≠ y.2.val := by
    intro h
    unfold f at hf
    rw [h] at hf
    have e := congrArg ZMod.val (sub_left_inj.mp hf)
    have hsp := Nat.sqrt_lt_self hp.out.one_lt
    rw [ZMod.val_natCast_of_lt ((hlt x.1).trans_lt hsp),
      ZMod.val_natCast_of_lt ((hlt y.1).trans_lt hsp)] at e
    exact hxy (Prod.ext (Fin.ext e) (Fin.ext h))
  have oriented : ∃ u v : A × A, v.2.val < u.2.val ∧ f u = f v := by
    rcases lt_or_gt_of_ne hd with h|h
    · exact ⟨y, x, h, hf.symm⟩
    · exact ⟨x, y, h, hf⟩
  obtain ⟨u, v, huv, heq⟩ := oriented
  let s : ℤ := (u.1.val : ℤ) - (v.1.val : ℤ)
  let b := u.2.val - v.2.val
  have hb : 0 < b := Nat.sub_pos_of_lt huv
  have hb' : b ≤ p.sqrt := (Nat.sub_le _ _).trans (hlt u.2)
  have hs : (s : ZMod p) = t * (b : ZMod p) := by
    unfold s b
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_sub huv.le, mul_sub]
    unfold f at heq
    apply sub_eq_zero.mp
    calc
      _ = ((u.1.val : ZMod p) - t * u.2.val) - ((v.1.val : ZMod p) - t * v.2.val) := by ring
      _ = 0 := sub_eq_zero.mpr heq
  have hsn : s ≠ 0 := by
    intro h
    rw [h,Int.cast_zero] at hs
    exact mul_ne_zero ht (short_ne_zero p hb hb') hs.symm
  refine ⟨s,b,abs_pos.mpr hsn,abs_le.mpr ?_,hb,hb',hs⟩
  have hu := hlt u.1
  have hv := hlt v.1
  unfold s
  omega

/-- A short signed representative is a product of at most two generators. -/
theorem short_signed_mem {x : (ZMod p)ˣ} {s : ℤ} (hs : 0 < |s|)
    (hs' : |s| ≤ (p.sqrt : ℤ)) (he : (x : ZMod p) = s) :
    x ∈ Subgroup.closure (short p) := by
  have ha : 0 < s.natAbs := Int.natAbs_pos.mpr (abs_pos.mp hs)
  have hb : s.natAbs ≤ p.sqrt := by
    have h : (s.natAbs : ℤ) ≤ (p.sqrt : ℤ) := (Int.natCast_natAbs s).le.trans hs'
    exact_mod_cast h
  have hcast : (s.natAbs : ZMod p) = ((|s| : ℤ) : ZMod p) := by
    rw [← Int.natCast_natAbs, Int.cast_natCast]
  rcases le_total 0 s with h|h
  · rw [abs_of_nonneg h] at hcast
    exact Subgroup.subset_closure (k := short p) (show x ∈ short p from
      Or.inr ⟨s.natAbs, ha, hb, he.trans hcast.symm⟩)
  · rw [abs_of_nonpos h,Int.cast_neg,← he,← Units.val_neg] at hcast
    have hn : -x ∈ Subgroup.closure (short p) :=
      Subgroup.subset_closure (k := short p) (show -x ∈ short p from
        Or.inr ⟨s.natAbs,ha,hb,hcast.symm⟩)
    have hm : (-1 : (ZMod p)ˣ) ∈ Subgroup.closure (short p) :=
      Subgroup.subset_closure (k := short p) (show (-1 : (ZMod p)ˣ) ∈ short p from Or.inl rfl)
    simpa using (Subgroup.closure (short p)).mul_mem hm hn

/-- The sign and positive lifts at most ⌊√p⌋ generate every residue unit. -/
theorem short_generate : Subgroup.closure (short p) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨s,b,hs,hs',hb,hb',he⟩ := short_representative p x x.ne_zero
  let y := Units.mk0 (b : ZMod p) (short_ne_zero p hb hb')
  have hy : y ∈ Subgroup.closure (short p) :=
    Subgroup.subset_closure (k := short p) (show y ∈ short p from Or.inr ⟨b,hb,hb',rfl⟩)
  have hxy : x * y ∈ Subgroup.closure (short p) :=
    short_signed_mem p hs hs' he.symm
  simpa using (Subgroup.closure (short p)).div_mem hxy hy

end GoncharovFarey
#print axioms GoncharovFarey.short_ne_zero
#print axioms GoncharovFarey.short_representative
#print axioms GoncharovFarey.short_signed_mem
#print axioms GoncharovFarey.short_generate
