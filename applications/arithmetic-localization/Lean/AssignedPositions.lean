import SystemFree
import AssignedDraw
import PrepareLaws

/-! Each injection into the position labels gives an independent
block that can be conditioned on any admissible set of positions. -/

noncomputable section
open Finset Real Function Filter NumberField SingularProduct
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
namespace ArithmeticLocalization.Assignment
open ArithmeticLocalization.Frequency ColorVariance
variable {F C : Type} [Field F] [NumberField F] [Fintype C] [Nonempty C] [DecidableEq C]
    {X T b : ℝ} {S : Finset (𝓞 F)} {w : S → ℝ}
open WeightFive.FourierCount
variable {m : ℕ} {g : S → Axis F → ℝ} {c : Palette F X → C} {a : ℝ}

open Condition Factors
variable {I : Type} [Fintype I] {K n r : ℕ} {H : ℝ}
    (h : Prepared (1/b) b T X m S w g c) (j : I → C)

def system (h : Prepared (1/b) b T X m S w g c) (j : I → C) : System I F where
  A i := ↥(alphabet (corrected w c (j i)))
  ν i := law (corrected w c (j i))
  pos _ := positive _ (h.pos _)
  prob _ := prob _ (h.nonneg _) (h.pos _)
  z _ x := x.val.val

def testsAt (h : Prepared (1/b) b T X m S w g c) (j : I → C) (f : C → S → ℝ)
    (i : I) (x : (system h j).A i) := f (j i) x.val

theorem realized {u : 𝓞 F} (h : Prepared (1/b) b T X m S w g c) (j : I → C)
    (hj : Injective j)
    (hs : Scales (Module.finrank ℚ F) K n r b X H T) (hi : Fintype.card I = r)
    (p : I → Prop) (hc : Fintype.card (Subtype p) ≤ 2*n)
    (v : (system h j).Samples) (hu : BoxScale u b H)
    {f : C → S → ℝ} (hf : ∀ i x, |f i x| ≤ 1) :
    let s := system h j
    let block := s.block p v
    Nonempty (Factors.Free (block.test (s.mask p v (testsAt h j f))) (u*block.fixed)
      K r (H*T^r) X T (b^(2*n+1)) (loss C)) := by
  intro s block
  have hb := zero_lt_one.trans_le hs.hb
  apply System.realize s p v (testsAt h j f) hs hi hc hu
  · intro i σ
    have hx := (v i).val.property
    have ha := h.lower _ hx σ.embedding
    rw [one_div,mul_comm,← div_eq_mul_inv] at ha
    exact ⟨by rw [mul_comm]; exact (div_le_iff₀ hb).mp ha,
      h.input.box _ hx σ.embedding⟩
  · have ht := h.laws (f := fun k x => (f k x : ℂ)) (fun k x => by
      simpa only [Complex.norm_real,Real.norm_eq_abs] using hf k x)
    exact ⟨fun i l hne => ht.separate (j i) (j l) (hj.ne hne),fun i => ht.box (j i),
      fun i => ht.atoms (j i)⟩

end ArithmeticLocalization.Assignment
#print axioms ArithmeticLocalization.Assignment.realized
