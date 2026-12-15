import PacketDecay

/-!
# Decay on a measurable region covered by dyadic packets

The same normalization multiplies the two local energies, the global
energy cap and the target absolute integral. We implement it by scaling
the original measure before restricting to each packet. There is no
disjointness requirement on the covering sets.
-/
noncomputable section
open MeasureTheory Filter Finset Real TileScales PacketDecay
namespace DyadicDecay

private theorem pointwise {X D E J a C : ℝ} (hX : 0 < X) (hD : 1 ≤ D)
    (hE : 1 ≤ E) (hJ : 1 ≤ J) (h : a*X ≤ C*D) :
    a ≤ C / (E*J*(X/(D*E*J))) := by
  have hd := zero_lt_one.trans_le hD
  have he := zero_lt_one.trans_le hE
  have hj := zero_lt_one.trans_le hJ
  have eq : E*J*(X/(D*E*J)) = X / D := by field_simp
  rw [eq,div_div_eq_mul_div]
  exact (le_div_iff₀ hX).mpr h

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

theorem uniform {d : ℕ} (hd : 1 ≤ d) (p Δ : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ {b : ℝ}, 1 ≤ b → cutoff p Δ ≤ b-1 →
      ∀ {ι : Type*} (s : Finset ι) (W : ι → Set Ω) (μ : Measure Ω) [IsFiniteMeasure μ]
        (U : Set Ω) (f g h : Ω → ℂ) (G H K r : ℕ) (X Dg Dh Dk : ι → ℝ),
      2*(G+H+K)-G+2 ≤ r → (s.card : ℝ) ≤ exp (Δ*t) →
      MeasurableSet U → U ⊆ ⋃ i ∈ s, W i → Continuous f → Continuous g → Continuous h →
      (∀ i ∈ s, MeasurableSet (W i) ∧ 1 ≤ Dg i ∧ 1 ≤ Dh i ∧ 1 ≤ Dk i ∧
        X i ≤ 2 * (height t ^ (G+H+K))^d * scale d t ∧
        exp ((b-1)*t) * (Dg i * Dh i * Dk i) ≤ X i ∧
        (∀ α ∈ W i, ‖f α‖^2 * X i ≤ 2*exp (Δ*t) * Dg i) ∧
        (height t ^ r)^d * (∫ α in W i, ‖g α‖^2 ∂μ) ≤ exp (Δ*t) * Dh i *
          (1 + X i * (X i / (Dg i * Dh i * Dk i)) / (Dh i * (height t ^ (r-H))^d)) ∧
        (height t ^ r)^d * (∫ α in W i, ‖h α‖^2 ∂μ) ≤ exp (Δ*t) * Dk i *
          (1 + X i * (X i / (Dg i * Dh i * Dk i)) / (Dk i * (height t ^ (r-K))^d)) ∧
        (height t ^ r)^d * (∫ α in W i, ‖h α‖^2 ∂μ) ≤ exp (Δ*t) * (height t ^ K)^d) →
      (height t ^ r)^d * (∫ α in U, ‖f α * g α * h α‖ ∂μ) ≤ exp (-p*t) := by
  filter_upwards [PacketDecay.bound (Ω := Ω) hd p Δ 2 1 2 1
      (by norm_num) zero_lt_one (by norm_num)]
    with t ht b hb hc ι s W μ hμ U f g h G H K r X Dg Dh Dk budget hs hU cover hf hg hh hw
  let L := (height t ^ r)^d
  have hL : 0 ≤ L := by unfold L height; positivity
  let ν := ENNReal.ofReal L • μ
  haveI : IsFiniteMeasure ν := by
    constructor
    rw [show ν = ENNReal.ofReal L • μ from rfl, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _)
  have scaled (v : Ω → ℝ) (T : Set Ω) :
      (∫ α in T, v α ∂ν) = L * ∫ α in T, v α ∂μ := by
    unfold ν
    rw [Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal hL,smul_eq_mul]
  let q : ι → Packet Ω := fun i =>
    ⟨ν.restrict (W i),f,g,h,G,H,K,r,X i,X i / (Dg i * Dh i * Dk i),Dh i,Dk i⟩
  have active (i) (hi : i ∈ s) :
      Bounds (q i) d t (2 * exp (Δ*t)) (1 * exp (Δ*t)) 2 ∧ Far (q i) t (b-1) := by
    obtain ⟨hm,hgcd,hhcd,hkcd,hx,hl,hf',hg',hh',hglob⟩ := hw i hi
    have hpos : 0 < Dg i * Dh i * Dk i := mul_pos
      (mul_pos (zero_lt_one.trans_le hgcd) (zero_lt_one.trans_le hhcd))
      (zero_lt_one.trans_le hkcd)
    have hX := (mul_pos (exp_pos _) hpos).trans_le hl
    have hZ : exp ((b-1)*t) ≤ (q i).Z := (le_div_iff₀ hpos).mpr hl
    have he : 1 ≤ exp ((b-1)*t) :=
      one_le_exp_iff.mpr (mul_nonneg (sub_nonneg.mpr hb) (Nat.cast_nonneg _))
    refine ⟨?_,exp ((b-1)*t),0,he,by simpa using hZ,Or.inl le_rfl⟩
    rw [one_mul]
    refine ⟨budget,hhcd,hkcd,hX.le,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa only [q,mul_assoc] using hx
    · exact (show MemLp g 2 ν from
        hg.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).restrict (W i)
    · exact (show MemLp h 2 ν from
        hh.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).restrict (W i)
    · filter_upwards [ae_restrict_mem (μ := ν) hm] with α hα
      exact pointwise hX hgcd hhcd hkcd (hf' α hα)
    · exact (scaled (fun α => ‖g α‖^2) (W i)).le.trans hg'
    · exact (scaled (fun α => ‖h α‖^2) (W i)).le.trans hh'
    · exact (scaled (fun α => ‖h α‖^2) (W i)).le.trans hglob
  have he := ht hc s q (by simpa only [one_mul] using hs)
    (fun i hi => (active i hi).1) (fun i hi => (active i hi).2)
    (μ := ν) (f := fun α => f α * g α * h α) W ((hf.mul hg).mul hh).aestronglyMeasurable
    hU (fun i hi => (hw i hi).1) cover (fun _ _ => rfl)
    (fun _ _ => Eventually.of_forall fun _ => rfl)
  exact (scaled (fun α => ‖f α * g α * h α‖) U).ge.trans he.2.1

end DyadicDecay
#print axioms DyadicDecay.uniform
