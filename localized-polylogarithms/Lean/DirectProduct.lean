import DirectLabels

/-! Exact disintegration for a projection fixing the specified set of labels. -/
noncomputable section
open Finset PairedOne NumberField WeightFive.FourierCount JointSamples
open scoped Classical
namespace DirectLabels.Groups
variable {C : Type} [Fintype C] {r : ℕ} (G : Groups C r) (T : Finset C)
    (h : T.card < r)

def paste {Z : Type} (v : C → Z)
    (q : (Slot G.a T → Z) × (Slot G.b T → Z) × (Slot G.c T → Z)) : C → Z :=
  fun i => Sum.elim (fun j : ↥T => v j.val) (Sum.elim q.1 (Sum.elim q.2.1 q.2.2))
    ((G.order T h).symm i)

theorem paste_at {Z : Type} (v : C → Z)
    (q : (Slot G.a T → Z) × (Slot G.b T → Z) × (Slot G.c T → Z))
    (j : G.Index T) :
    G.paste T h v q (G.index T h j) =
      Sum.elim (fun i : ↥T => v i.val) (Sum.elim q.1 (Sum.elim q.2.1 q.2.2)) j := by
  change G.paste T h v q (G.order T h j) = _
  rw [paste,Equiv.symm_apply_apply]

theorem paste_dist {Z : Type} [PseudoMetricSpace Z] (v : C → Z)
    (q q' : (Slot G.a T → Z) × (Slot G.b T → Z) × (Slot G.c T → Z)) :
    dist (G.paste T h v q) (G.paste T h v q') ≤ dist q q' := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  obtain ⟨j,rfl⟩ := G.onto T h i
  rw [paste_at,paste_at]
  rcases j with j|j|j|j
  · exact (dist_self _).trans_le dist_nonneg
  · exact (dist_le_pi_dist _ _ j).trans (le_max_left _ _)
  · exact (dist_le_pi_dist _ _ j).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (dist_le_pi_dist _ _ j).trans ((le_max_right _ _).trans (le_max_right _ _))

variable {F : Type} [Field F] (S : C → Finset (𝓞 F))

abbrev Row := ∀ i, ↥(S i)

def points (u : Row S) : C → 𝓞 F := fun i => (u i).val

def extract {k : ℕ} (x : Labels C k) (u : Row S) : Sample S x :=
  fun i => u (lab x i)

abbrev Free : Type :=
  Sample S (G.x T h) × Sample S (G.y T h) × Sample S (G.z T h)

def pick (u : Row S) : G.Free T h S :=
  (extract S (G.x T h) u,extract S (G.y T h) u,extract S (G.z T h) u)

def fill (v : Row S) (q : G.Free T h S) : Row S :=
  Equiv.piCongrLeft (fun i => ↥(S i)) (G.order T h)
    (fun j => match j with
    | .inl i => v i.val
    | .inr (.inl i) => q.1 i
    | .inr (.inr (.inl i)) => q.2.1 i
    | .inr (.inr (.inr i)) => q.2.2 i)

theorem fill_at (v : Row S) (q : G.Free T h S) (j : G.Index T) :
    G.fill T h S v q (G.index T h j) =
    (match j with
    | .inl i => v i.val
    | .inr (.inl i) => q.1 i
    | .inr (.inr (.inl i)) => q.2.1 i
    | .inr (.inr (.inr i)) => q.2.2 i) := by
  unfold fill
  exact Equiv.piCongrLeft_apply_apply _ _ _ _

theorem sum_fiber {A : Type*} [DecidableEq A] (p : Row S → A)
    (hp : KernelAssembly.Freezes p T) (v : Row S) (f : Row S → ℝ)
    (g : G.Free T h S → ℝ) (hf : ∀ u, p u = p v → f u = g (G.pick T h S u)) :
    PairTransfer.mass p f (p v) = ∑ q, g q := by
  rw [KernelAssembly.mass_eq_sum]
  refine sum_bij (fun u _ => G.pick T h S u) (fun _ _ => mem_univ _) ?_ ?_
    (fun u hu => hf u (mem_filter.mp hu).2)
  · intro u hu u' hu' he
    have ht := (hp u u').mp ((mem_filter.mp hu).2.trans (mem_filter.mp hu').2.symm)
    funext i
    obtain ⟨j,rfl⟩ := G.onto T h i
    rcases j with j|j|j|j
    · exact ht j.val j.property
    · exact congrFun (congrArg Prod.fst he) j
    · exact congrFun (congrArg (fun q => q.2.1) he) j
    · exact congrFun (congrArg (fun q => q.2.2) he) j
  · intro q _
    refine ⟨G.fill T h S v q,mem_filter.mpr ⟨mem_univ _,(hp _ _).mpr ?_⟩,?_⟩
    · intro i hi
      exact G.fill_at T h S v q (.inl ⟨i,hi⟩)
    · refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
      · exact G.fill_at T h S v q (.inr (.inl j))
      · exact G.fill_at T h S v q (.inr (.inr (.inl j)))
      · exact G.fill_at T h S v q (.inr (.inr (.inr j)))

variable (w : C → 𝓞 F → ℝ)
def prob (u : Row S) := ∏ i, w i (u i).val

theorem factor (u v : Row S) (hu : ∀ i ∈ T, u i = v i) :
    prob S w u = (∏ i ∈ T, w i (v i).val) *
    (weight S w (G.x T h) (G.pick T h S u).1 *
     weight S w (G.y T h) (G.pick T h S u).2.1 *
     weight S w (G.z T h) (G.pick T h S u).2.2) := by
  unfold prob
  rw [← (G.order T h).prod_comp (fun i => w i (u i).val)]
  simp only [Fintype.prod_sum_type]
  have he : (∏ i : ↥T, w i.val (u i.val).val) = ∏ i ∈ T, w i (v i).val := by
    rw [prod_coe_sort T (fun i => w i (u i).val)]
    exact prod_congr rfl fun i hi => by rw [hu i hi]
  rw [mul_assoc (weight _ _ _ _) (weight _ _ _ _) (weight _ _ _ _),← he]
  rfl

variable [NumberField F] (H : ℝ)

def scaled (v : Row S) := fun i => AmbientTile.scaled (RingOfIntegers.basis F) H (v i).val

theorem scaled_paste (u v : Row S) (hu : ∀ i ∈ T, u i = v i) :
    G.paste T h (scaled S H v)
      (vector S H (G.x T h) (G.pick T h S u).1,
       vector S H (G.y T h) (G.pick T h S u).2.1,
       vector S H (G.z T h) (G.pick T h S u).2.2) = scaled S H u := by
  funext i
  obtain ⟨j,rfl⟩ := G.onto T h i
  rw [paste_at]
  rcases j with j|j|j|j
  · change _ = AmbientTile.scaled _ _ (u j.val).val
    rw [hu j.val j.property]
    rfl
  all_goals rfl

end DirectLabels.Groups
#print axioms DirectLabels.Groups.sum_fiber
#print axioms DirectLabels.Groups.factor
#print axioms DirectLabels.Groups.scaled_paste
