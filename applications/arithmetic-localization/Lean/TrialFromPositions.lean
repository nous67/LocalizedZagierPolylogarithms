import ThreeBlocks

/-! The actual conditional trial attached to all three rows, using
the same assigned primes for every prescribed subset at that scale. -/

noncomputable section
open Finset Real Function Filter NumberField SingularProduct
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
namespace ArithmeticLocalization.Assignment
open ArithmeticLocalization.Frequency ColorVariance
variable {F : Type} [Field F] [NumberField F]
    {X T b : ℝ} {S : Finset (𝓞 F)} {w : S → ℝ}
open WeightFive.FourierCount
variable {m : ℕ} {g : S → Axis F → ℝ}
open Condition Factors
variable {r n K J : ℕ} {d : MainData.Coeff F} {H B : ℝ}
open Lifts
namespace Experiment
variable [NeZero r] (e : Experiment d b X T r)

def mask (f : Slot r → e.S → ℝ) (i : Fin 3) :=
  (system e.h (row i)).mask (e.p i) (e.v i) (testsAt e.h (row i) f)

def tested (f : Slot r → e.S → ℝ) (i : Fin 3) := (e.block i).test (e.mask f i)

def trial (H B : ℝ) (f : Slot r → e.S → ℝ) : Trial F where
  e := e.coeff
  a := Canonical.full e.coeff ((log X)^B) (H*T^r)
  x := e.tested f 0
  y := e.tested f 1
  z := e.tested f 2

def TripleBox (d : MainData.Coeff F) (b H : ℝ) :=
  BoxScale d.a b H ∧ BoxScale d.b b H ∧ BoxScale d.c b H

theorem blocks (B : ℝ) (hs : Scales (Module.finrank ℚ F) K n r b X H T)
    (hc : Fintype.card e.Positions ≤ 2*n) (hd : TripleBox d b H)
    {f : Slot r → e.S → ℝ} (hf : ∀ i x, |f i x| ≤ 1) :
    Nonempty (Blocks (e.trial H B f) K r X T (b^(2*n+1)) (loss (Slot r)) B) := by
  have aux (i : Fin 3) {a : 𝓞 F} (ha : BoxScale a b H) :
      Nonempty (Factors.Free (e.tested f i) (a * e.fixed i) K r (H*T^r)
        X T (b^(2*n+1)) (loss (Slot r))) :=
    realized e.h (row i) (fun _ _ he => congrArg Prod.snd he)
      hs (Fintype.card_fin r) (e.p i) ((e.subcard i).trans hc) (e.v i) ha hf
  have ht := zero_lt_one.trans_le hs.ht
  exact ⟨⟨mul_pos hs.hp (pow_pos ht _),hs.ht,hs.lower,hs.big,rfl,
    (aux 0 hd.1).some,(aux 1 hd.2.1).some,(aux 2 hd.2.2).some⟩⟩

/-- The trial used above is exactly the trial used by the conditional
count, whenever the three masks multiply to the selected test. -/
def data {Z : Type*} (H B : ℝ) (hH : 0 < H)
    (pt : (e.block 0).ι → (e.block 1).ι → (e.block 2).ι → Z) : Data F Z where
  a := Canonical.full e.coeff ((log X)^B) (H*T^r)
  positive := mul_pos hH (pow_pos e.h.input.scale r)
  d := d
  e := e.coeff
  x := e.block 0
  y := e.block 1
  z := e.block 2
  left := rfl
  middle := rfl
  right := rfl
  point := pt

end Experiment

end ArithmeticLocalization.Assignment
#print axioms ArithmeticLocalization.Assignment.Experiment.blocks
#print axioms ArithmeticLocalization.Assignment.Experiment.data
