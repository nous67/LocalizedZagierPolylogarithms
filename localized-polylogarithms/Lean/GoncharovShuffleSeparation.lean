import GoncharovShuffleWords
import GoncharovShuffleBasis
import GoncharovShuffleSupport
import GoncharovShuffleDynkin
import GoncharovShuffleTranspose

/-!
# The kernel of the bracket tests is exactly the shuffle span

The transpose of the right Dynkin operator is a signed sum of shuffles
of an initial segment with the reversed final segment. In the quotient
only the last split survives. Its coefficient is the length of the word.
-/
noncomputable section
open scoped Classical
namespace GoncharovCut.Shuffle
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 2600

variable {I A β : Type*} (wt : I → ℕ) (deg : β → I) (n k : ℕ)

/-- The actual shuffle relations of length k and weight n. -/
def relations : Submodule ℚ (Free β) :=
  Submodule.span ℚ {z | ∃ p q : List β, p ≠ [] ∧ q ≠ [] ∧
    Good wt deg n k (p ++ q) ∧ shuffle_sum p q = z}

theorem relations_le : relations wt deg n k ≤ part wt deg n k := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨p,q,_,_,⟨hl,hm⟩,rfl⟩
  rw [List.length_append] at hl
  rw [List.map_append,List.sum_append] at hm
  suffices aux : ∀ L : List (List β), (∀ r ∈ L, r ∈ shuffles p q) →
      (L.map pureWord).sum ∈ part wt deg n k from aux _ (fun _ h => h)
  intro L
  induction L with
  | nil => exact fun _ => Submodule.zero_mem _
  | cons r L ih =>
    intro h
    have hr := h r List.mem_cons_self
    rw [List.map_cons,List.sum_cons]
    exact Submodule.add_mem _ (pure_mem wt deg n k r ⟨(shuffles_length p q r hr).trans hl,
      (shuffles_mass wt deg p q r hr).trans hm⟩) (ih (fun u hu => h u (List.mem_cons_of_mem _ hu)))

def signedShuffle (l s : List β) : Free β :=
  ((l.length : ℚ) * (-1:ℚ)^s.length) • shuffle_sum l s.reverse

def dynTranspose (β : Type*) : Free β →ₗ[ℚ] Free β :=
  Finsupp.linearCombination ℚ (fun r => splitSum r signedShuffle)

theorem dyn_pure (r : List β) :
    dynTranspose β (pureWord r) = splitSum r signedShuffle := by
  rw [dynTranspose,pureWord,Finsupp.linearCombination_single,one_smul]

theorem dyn_class (r : List β) (hr : Good wt deg n k r) :
    (relations wt deg n k).mkQ (dynTranspose β (pureWord r)) =
      (k : ℚ) • (relations wt deg n k).mkQ (pureWord r) := by
  let R := relations wt deg n k
  let f := R.mkQ
  have h (l s : List β) (e : l ++ s = r) (hl : l ≠ []) (hs : s ≠ []) :
      f.toAddMonoidHom (signedShuffle l s) = 0 := by
    have hg : Good wt deg n k (l ++ s.reverse) := by
      subst r
      simpa [Good,List.map_reverse] using hr
    change R.mkQ _ = 0
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact R.smul_mem _ (Submodule.subset_span ⟨l,s.reverse,hl,by simpa,hg,rfl⟩)
  have h0 : f.toAddMonoidHom (signedShuffle [] r) = 0 := by simp [signedShuffle]
  have hlast : signedShuffle r [] = (k : ℚ) • pureWord r := by
    have he : shuffles r ([] : List β) = [r] := by cases r <;> rw [shuffles]
    simp [signedShuffle,shuffle_sum,he,pureWord,hr.1]
  rw [dyn_pure]
  change f.toAddMonoidHom (splitSum r signedShuffle) = _
  rw [← splitSum_map r f.toAddMonoidHom signedShuffle,
    splitSum_pure r (fun l s => f.toAddMonoidHom (signedShuffle l s)) h h0,hlast]
  exact map_smul f _ _

theorem dyn_class_linear (z : Free β) (hz : z ∈ part wt deg n k) :
    (relations wt deg n k).mkQ (dynTranspose β z) =
      (k : ℚ) • (relations wt deg n k).mkQ z := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r,hr,rfl⟩ := hx
    exact dyn_class wt deg n k r hr
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy,map_add,smul_add]
  | smul a x _ hx => rw [map_smul,map_smul,hx,map_smul,smul_comm]

variable (φ : (I × A) → β → ℚ)

theorem dyn_pair (w : List (I × A)) (r : List β) :
    pairMap φ w (dynTranspose β (pureWord r)) = rightDyn w (fun s => pairing φ s r) := by
  rw [dyn_pure,rightDyn,shuffle_transpose]
  change (pairMap φ w).toAddMonoidHom (splitSum r signedShuffle) = _
  rw [← splitSum_map r (pairMap φ w).toAddMonoidHom signedShuffle]
  simp only [LinearMap.toAddMonoidHom_coe,signedShuffle,map_smul,pairMap_shuffle_sum,smul_eq_mul]

theorem readTree_shuffle (t : Tree I A) (p q : List β) (hp : p ≠ []) (hq : q ≠ []) :
    readTree φ t (shuffle_sum p q) = 0 := by
  rw [shuffle_sum,map_list_sum,List.map_map]
  change ((shuffles p q).map (fun r => readTree φ t (pureWord r))).sum = 0
  simp only [readTree_pure]
  exact t.shuffle_pairing φ p q hp hq

theorem relations_ker : relations wt deg n k ≤ LinearMap.ker (readPart wt n k φ) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨p,q,hp,hq,_,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext t
  exact readTree_shuffle φ t.val p q hp hq

variable (hg : ∀ i a b, φ (i,a) b ≠ 0 → i = deg b)
    (hd : ∀ b, ∃ a, ∀ c, φ a c = if b = c then 1 else 0)

include hg in
theorem readTree_wrong (t : Tree I A) (ht : ¬ (t.size = k ∧ t.mass wt = n))
    (z : Free β) (hz : z ∈ part wt deg n k) : readTree φ t z = 0 := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r,hr,rfl⟩ := hx
    rw [readTree_pure]
    by_contra h
    have e := t.pairing_support wt deg φ hg r h
    exact ht ⟨e.1.trans hr.1,e.2.trans hr.2⟩
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add,hx,hy,zero_add]
  | smul a x _ hx => rw [map_smul,hx,smul_zero]

include hg hd in
theorem dyn_zero (z : Free β) (hz : z ∈ part wt deg n k)
    (h : readPart wt n k φ z = 0) : dynTranspose β z = 0 := by
  apply zero_of_pairs φ hd
  intro w
  by_cases hw : w = []
  · subst w
    clear h
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r,_,rfl⟩ := hx
      rw [dyn_pair,rightDyn,unshuffle]
      simp
    | zero => simp
    | add x y _ _ hx hy => rw [map_add,map_add,hx,hy,zero_add]
    | smul a x _ hx => rw [map_smul,map_smul,hx,smul_zero]
  obtain ⟨t,he⟩ := rightDyn_tree w hw
  have heq : pairMap φ w (dynTranspose β z) = readTree φ t z := by
    clear h
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r,_,rfl⟩ := hx
      rw [dyn_pair,he,readTree_pure]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add,map_add,hx,hy,map_add]
    | smul a x _ hx => rw [map_smul,map_smul,hx,map_smul]
  rw [heq]
  by_cases ht : t.size = k ∧ t.mass wt = n
  · exact congrFun h ⟨t,ht⟩
  exact readTree_wrong wt deg n k φ hg t ht z hz

include hg hd in
theorem separation (hk : 0 < k) (z : Free β) (hz : z ∈ part wt deg n k) :
    readPart wt n k φ z = 0 ↔ z ∈ relations wt deg n k := by
  refine ⟨fun h => ?_, fun h => LinearMap.mem_ker.mp (relations_ker wt deg n k φ h)⟩
  have e := dyn_class_linear wt deg n k z hz
  rw [dyn_zero wt deg n k φ hg hd z hz h,map_zero] at e
  have hw := (smul_eq_zero.mp e.symm).resolve_left (show (k:ℚ) ≠ 0 by positivity)
  rwa [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hw

end GoncharovCut.Shuffle
#print axioms GoncharovCut.Shuffle.relations_le
#print axioms GoncharovCut.Shuffle.dyn_class
#print axioms GoncharovCut.Shuffle.dyn_zero
#print axioms GoncharovCut.Shuffle.separation
