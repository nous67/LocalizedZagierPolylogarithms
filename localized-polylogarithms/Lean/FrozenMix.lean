import FrozenLaws
import FirstSlice
import ProductLaw
import FrozenBudget
import MixDecay

/-!
# Unit mixing with prescribed factors over an arbitrary number field

The first free factor is distinguished. All other free factors are on
the union of the supports, each with its own probability extended by
zero. Only the first coordinate of the weight is required to be regular.
-/
noncomputable section
open NumberField Finset Filter Real Module.Free
open scoped Classical
namespace FrozenMix
open TileScales GlobalSieve GluingScreen FrozenLaws MixingTransfer
set_option maxHeartbeats 2800000
variable {F : Type} [Field F] [NumberField F] {C : Type*} [Fintype C]
  {k : ℕ}

def tailLaw (S : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ) (j : Fin k → C)
    (f : Ideal (𝓞 F)) (v : (Fin k → ↥(sites S)) → (𝓞 F ⧸ f)ˣ) :=
  ModeLift.residueLaw (fun y => ∏ r, extend S w (j r) (y r)) v

/-- The mass here is the pushforward of the independently sampled head
and tail under multiplication in the residue group. -/
def Result (S : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ) (H L ε : ℝ)
    (f : Ideal (𝓞 F)) [Fintype (𝓞 F ⧸ f)ˣ] (i : C) (j : Fin k → C) : Prop :=
  ∃ (u : ↥(S i) → (𝓞 F ⧸ f)ˣ) (v : (Fin k → ↥(sites S)) → (𝓞 F ⧸ f)ˣ),
    (∀ x, (u x).val = Ideal.Quotient.mk f x.val) ∧
    (∀ y, 0 < (∏ r, extend S w (j r) (y r)) →
      (v y).val = Ideal.Quotient.mk f (∏ r, (y r).val)) ∧
    ∀ W : ↥(S i) × (Fin k → ↥(sites S)) → ℂ, (∀ a, ‖W a‖ ≤ 1) →
      (∀ x y : ↥(S i), ∀ a, ‖W (x,a)-W (y,a)‖ ≤
        L * dist (AmbientTile.scaled (RingOfIntegers.basis F) H x.val)
          (AmbientTile.scaled (RingOfIntegers.basis F) H y.val)) →
      let m := mass (joint (ModeLift.residueLaw (fun x => w i x.val) u) (tailLaw S w j f v)) W
      ‖∑ x, m x‖ ≤ 1 ∧ scaled (Ideal.absNorm f) (center m) ≤ ε

variable (F) (P : Family (ChooseBasisIndex ℤ (𝓞 F)) C)
  {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}

/-- Uniformity in the frozen assignment, including arbitrary divisors.
There may be repeated free labels. The number of frozen labels must
not exceed the number of free factors following the first one. -/
theorem uniform (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ w, mixedEmbedding.normAtPlace w (TileApprox.chart F y) ≠ 0)
    (hg : Good F P S w) (k : ℕ) {p b : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b) :
    ∀ᶠ t : ℕ in atTop, ∀ (T : Finset C) (f : Ideal (𝓞 F)),
      T.card ≤ k → Allowed F (S t) (exp (b*t)) T f → f ≠ ⊥ ∧
      ∀ [Fintype (𝓞 F ⧸ f)ˣ] (i : C) (j : Fin k → C), i ∉ T → (∀ r, j r ∉ T) →
        Result (S t) (w t) (height t) (exp (b*t)) (exp (-p*t)) f i j := by
  obtain ⟨l,A,hl,ha,box⟩ := SupportWindow.bounds F P h
  let d := Module.finrank ℚ F
  let E : ℝ := (10*(d:ℝ)+1)*Real.log (Fintype.card C)+2
  let U := (TileWindow.centers F (A/l) 1 1).card
  obtain ⟨M,J,N,_,_,hn,hdec⟩ := MixDecay.bounds d k U (E := E) ha P.hR hp
    (show 0 ≤ b+1 by positivity)
  filter_upwards [hg N b hn hb, hdec, FrozenBudget.bound (F := F) k A b ha,
      TileLaws.eventual F C ha hb, eventually_gt_atTop 0] with t gl dec budget sz ht T f hT hallow
  obtain ⟨G,hgood⟩ := gl
  obtain ⟨hf,Htests⟩ := hgood T f hallow
  obtain ⟨D,z,hD,hx,hz,hfD⟩ := hallow
  have hnorm := budget T z D f hT hD hx
    (fun j hj => (G.valid j _ (hz j hj)).1)
    (fun j hj σ => (box _ (exp_pos _) j _ (G.valid j _ (hz j hj)).2.2 σ).2) hfD
  refine ⟨hf, ?_⟩
  intro inst i j hi hj
  let A₀ := sites (S t)
  let a := fun r => extend (S t) (w t) (j r)
  have hpos : 0 < height t := exp_pos _
  have hcp : 0 ≤ 2 * atomCap F C t := by dsimp only [atomCap]; positivity
  have hcap (r : Fin k) (x : A₀) :
      0 ≤ a r x ∧ a r x ≤ 2 * atomCap F C t := by
    unfold a extend
    split_ifs with hx
    · exact ⟨(G.atom _ _ hx).1.le, (G.atom _ _ hx).2⟩
    · exact ⟨le_rfl,hcp⟩
  have hunit (r : Fin k) (x : A₀) (hx : 0 < a r x) : IsUnit (Ideal.Quotient.mk f x.val) := by
    apply (Htests _ (hj r)).1
    by_contra he
    simp only [a,extend,if_neg he,lt_self_iff_false] at hx
  have hnon (r) (x) := (hcap r x).1
  obtain ⟨v,hv⟩ := ProductLaw.units A₀ k f a hnon hunit
  let u := fun x : ↥(S t i) => ((Htests i hi).1 x.val x.property).unit
  have hu (x : ↥(S t i)) : (u x).val = Ideal.Quotient.mk f x.val :=
    ((Htests i hi).1 x.val x.property).unit_spec
  refine ⟨u,v,hu,hv,?_⟩
  intro W hW hLip
  have hw (x) hx := (G.atom i x hx).1
  have hq := ProductLaw.law A₀ k f a v hnon (fun r => prob (S t) (w t) G.total (j r))
  refine ⟨FirstSlice.mass_le_one (FirstSlice.law hw (G.total i) u) hq W hW, ?_⟩
  have hscale : 1 < exp ((t:ℝ)^2) := one_lt_exp_iff.mpr (by positivity)
  have hr (x) (h : x ∈ A₀) : RoughPrime.rough F (exp ((t:ℝ)^2)) x := by
    obtain ⟨r,_,hx'⟩ := mem_biUnion.mp h
    exact (G.valid r x hx').2.1
  have hbox (x) (h : x ∈ A₀) :
      ∀ σ : F →+* ℂ, l*height t ≤ ‖σ (algebraMap (𝓞 F) F x)‖ ∧
        ‖σ (algebraMap (𝓞 F) F x)‖ ≤ A*height t := by
    obtain ⟨r,_,hx'⟩ := mem_biUnion.mp h
    exact box _ (exp_pos _) r _ (G.valid r x hx').2.2
  have htail v' := (ProductLaw.cap A₀ k f hf hscale hl ha (exp_pos _) sz.2.2.1 hr hbox
    a hcp hcap v hv v').trans (dec.1 _ hnorm)
  have hloc (x) (hx : x ∈ S t i) (r : ChooseBasisIndex ℤ (𝓞 F)) :
      |AmbientTile.scaled (RingOfIntegers.basis F) (height t) x r| ≤ P.R := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ r).trans (P.bound i _ (G.valid i x hx).2.2)
  have hLip' (x y : ↥(S t i)) a' := (hLip x y a').trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (show b ≤ b+1 by linarith) (Nat.cast_nonneg t))) dist_nonneg)
  refine (FirstSlice.mix (Htests i hi) hw (G.total i) u hu hloc hq htail
    (exp_pos _).le (exp_pos _).le (exp_pos (-M*t)) (exp_pos _).le W hW hLip').trans ?_
  rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank]
  exact dec.2

end FrozenMix
#print axioms FrozenMix.uniform
