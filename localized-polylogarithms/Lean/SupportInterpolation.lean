import SupportInterpolationGrid

/-!
# Local forward differences imply interpolation on a real interval

On any closed subinterval the step size can be chosen uniformly.
Take successively finer subdivisions of one coarse mesh. Every fine
grid polynomial passes through all the coarse interpolation nodes,
so uniqueness identifies the same polynomial at every sufficiently
fine scale. Continuity identifies the function between grid points.
-/
noncomputable section
open Finset Polynomial Function Filter
open scoped Classical Topology fwdDiff
namespace SupportInterpolation
set_option maxHeartbeats 1600000

variable {M : ℕ} {a b r : ℝ} {f : ℝ → ℝ}

theorem uniform_step (hd : ∀ x ∈ Set.Icc a b,
    ∀ᶠ p : ℝ × ℝ in 𝓝 (x,0), (fwdDiff p.2)^[M+1] f p.1 = 0) :
    ∀ᶠ h in 𝓝 (0 : ℝ), ∀ y ∈ Set.Icc a b, (fwdDiff h)^[M+1] f y = 0 := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro y hy
  exact (continuous_swap.tendsto (0,y)).eventually (hd y hy)

theorem subdivision (hab : a < b)
    (hd : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ y ∈ Set.Icc a b, (fwdDiff h)^[M+1] f y = 0) :
    ∃ (P : ℝ[X]) (h : ℕ → ℝ), P.natDegree ≤ M ∧ (∀ n, 0 < h n) ∧
      Tendsto h atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ k : ℕ, a + k * h n ≤ b →
        f (a + k * h n) = P.eval (a + k * h n) := by
  let d := (b-a) / (M+1 : ℝ)
  let h := fun n : ℕ => d / (n+1 : ℝ)
  have hp : 0 < d := div_pos (sub_pos.mpr hab) (by positivity)
  have hh (n : ℕ) : 0 < h n := div_pos hp (by positivity)
  have ht : Tendsto h atTop (𝓝 0) := by
    simpa only [h,mul_zero,mul_one_div] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul d
  let v := mesh M a d
  have hv : Set.InjOn v (↑(univ : Finset (Fin (M+1)))) := (mesh_injective M a hp).injOn
  have hb (i : Fin (M+1)) : v i ≤ b := by
    have hi : (i.val : ℝ) ≤ (M+1 : ℝ) := by exact_mod_cast i.isLt.le
    have he : (M+1 : ℝ) * d = b-a := mul_div_cancel₀ _ (by positivity)
    unfold v mesh
    linarith [mul_le_mul_of_nonneg_right hi hp.le]
  refine ⟨Lagrange.interpolate univ v (f ∘ v),h,?_,hh,ht,?_⟩
  · exact natDegree_le_of_degree_le (by
      simpa only [card_univ,Fintype.card_fin,Nat.add_sub_cancel] using
        Lagrange.degree_interpolate_le (f ∘ v) hv)
  filter_upwards [ht.eventually hd] with n hn
  obtain ⟨Q,hQ,he⟩ := grid_polynomial (hh n) hn
  have hdeg : Q.degree < ↑(univ : Finset (Fin (M+1))).card := by
    rw [card_univ,Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hQ)
  have hnodes (i : Fin (M+1)) (_ : i ∈ univ) : Q.eval (v i) = (f ∘ v) i := by
    have hmesh : a + ((i.val * (n+1) : ℕ) : ℝ) * h n = v i := by
      simp only [h, v, mesh, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      rw [mul_assoc,mul_div_cancel₀ _ (by positivity : (n+1 : ℝ) ≠ 0)]
    have hi := he (i.val * (n+1)) (hmesh.trans_le (hb i))
    rw [hmesh] at hi
    exact hi.symm
  rw [← Lagrange.eq_interpolate_of_eval_eq (f ∘ v) hv hdeg hnodes]
  exact he

theorem interval (hab : a < b) (hc : ContinuousOn f (Set.Icc a b))
    (hd : ∀ x ∈ Set.Icc a b,
      ∀ᶠ p : ℝ × ℝ in 𝓝 (x,0), (fwdDiff p.2)^[M+1] f p.1 = 0) :
    ∃ P : ℝ[X], P.natDegree ≤ M ∧ ∀ x ∈ Set.Icc a b, f x = P.eval x := by
  obtain ⟨P,h,hP,hpos,ht,he⟩ := subdivision hab (uniform_step hd)
  refine ⟨P,hP,?_⟩
  intro x hx
  let k := fun n => ⌊(x-a) / h n⌋₊
  let y := fun n => a + k n * h n
  have hy (n : ℕ) : a ≤ y n ∧ y n ≤ x ∧ x - h n ≤ y n := by
    have hp := hpos n
    have hu : (k n : ℝ) * h n ≤ x-a :=
      (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hx.1) hp.le))
    have hl : x-a < ((k n : ℝ)+1) * h n :=
      (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
    unfold y
    exact ⟨le_add_of_nonneg_right (by positivity),by linarith,by linarith⟩
  have hyb (n : ℕ) : y n ∈ Set.Icc a b := ⟨(hy n).1, (hy n).2.1.trans hx.2⟩
  have hty : Tendsto y atTop (𝓝 x) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun n => x - h n) atTop (𝓝 x) by simpa using ht.const_sub x)
      tendsto_const_nhds (fun n => (hy n).2.2) (fun n => (hy n).2.1)
  have htf := (hc x hx).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hty,Eventually.of_forall hyb⟩)
  have heq : f ∘ y =ᶠ[atTop] (fun z => P.eval z) ∘ y := by
    filter_upwards [he] with n hn
    exact hn (k n) (hyb n).2
  exact tendsto_nhds_unique (htf.congr' heq) ((P.continuous.tendsto x).comp hty)

theorem interpolate (hr : 0 < r) (hc : ContinuousOn f (Set.Ioo (-r) r))
    (hd : ∀ x ∈ Set.Ioo (-r) r,
      ∀ᶠ p : ℝ × ℝ in 𝓝 (x,0), (fwdDiff p.2)^[M+1] f p.1 = 0)
    (v : Fin (M+1) → ℝ) (hv : Injective v) (hn : ∀ i, v i ∈ Set.Ioo (-r) r)
    (x : ℝ) (hx : x ∈ Set.Ioo (-r) r) :
    f x = (Lagrange.interpolate univ v (fun i => f (v i))).eval x := by
  obtain ⟨i,hi⟩ := Finite.exists_max (fun j => |v j|)
  have hx' := abs_lt.mpr hx
  have hv' := abs_lt.mpr (hn i)
  obtain ⟨R,hlo,h₂⟩ := exists_between (max_lt hr (max_lt hx' hv'))
  obtain ⟨hR,h₁⟩ := max_lt_iff.mp hlo
  have hs : Set.Icc (-R) R ⊆ Set.Ioo (-r) r := Set.Icc_subset_Ioo (neg_lt_neg h₂) h₂
  obtain ⟨P,hP,he⟩ := interval (neg_lt_self hR) (hc.mono hs) (fun y hy => hd y (hs hy))
  have hdeg : P.degree < ↑(univ : Finset (Fin (M+1))).card := by
    rw [card_univ,Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hP)
  have hnodes (j : Fin (M+1)) (_ : j ∈ univ) : P.eval (v j) = f (v j) :=
    (he _ (abs_le.mp ((hi j).trans (le_max_right _ _ |>.trans h₁.le)))).symm
  rw [← Lagrange.eq_interpolate_of_eval_eq (fun i => f (v i)) hv.injOn hdeg hnodes]
  exact he _ (abs_le.mp ((le_max_left _ _).trans h₁.le))

end SupportInterpolation
#print axioms SupportInterpolation.subdivision
#print axioms SupportInterpolation.interval
#print axioms SupportInterpolation.interpolate
