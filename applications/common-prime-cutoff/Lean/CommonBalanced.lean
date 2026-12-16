import CommonShifts

/-! From the bounded triples of Proposition 3.1 to the two padded
families. The prime cutoff and the upper bound B on the small
balancing primes are independent parameters. -/
open ArithmeticLocalization
open scoped Classical
noncomputable section
namespace CommonPrimeCutoff.Padding
set_option maxHeartbeats 1300000
variable {ι : Type} {X B n : ℕ}

variable {p : ι → ℕ} {t : Finset ι} {r : Fin 3 ↪ ι} {d : ι}

def nodes (k n : ℕ) : Finset ℝ := (Finset.Icc k (k+n)).image (fun a : ℕ => (a:ℝ))

theorem card_nodes (k n : ℕ) : n < (nodes k n).card := by
  rw [nodes,Finset.card_image_of_injective _ (Nat.cast_injective (R := ℝ)),Nat.card_Icc]
  omega

theorem of_nodes {l : Type} {a : l → ℝ} {k : l → ℕ} (h : ∀ i, a i ∈ nodes (k i) n) :
    ∃ u : l → ℕ, (∀ i, k i ≤ u i ∧ u i ≤ k i+n) ∧ ∀ i, (u i : ℝ) = a i := by
  choose u hu he using fun i => Finset.mem_image.mp (h i)
  exact ⟨u,fun i => Finset.mem_Icc.mp (hu i),he⟩

variable [Fintype ι] {J A : Type}

/-- A single product point outside the prescribed prime set gives y.
Every admissible triple has a grid with this same offset at that point.
This definition allows arbitrary overlaps of the other prime supports. -/
def BoundedGrids (D : Samples ι A (Option J) Unit) (p : ι → ℕ) (X B n : ℕ) : Prop :=
  ∀ P : Finset ι, P.card ≤ n + 3 →
    ∃ y : Point ι, (∀ i ∈ P, y (.inl i) = 0) ∧
      ∀ a, Admissible p P X B n a → y + shift p a ∈ seeds D n

theorem padded {S : Set (Point ι)} {y : Point ι} (hX : 1 < X)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hpX : ∀ i, p i ≤ X)
    (ht : t.card ≤ n) (hr : ∀ j, r j ∉ t) (hrB : ∀ j, p (r j) ≤ B)
    (hd : p d = 2) (hd' : d ∈ t ∨ ∃ j, r j = d)
    (h : ∀ a, Admissible p (enlarged t r) X B n a → y + shift p a ∈ S) (b : ι → Branch) :
    Padded n S y (directions Finset.univ t b) := by
  refine ⟨fun _ => nodes 1 n,fun _ => card_nodes ..,fun a ha => ?_⟩
  obtain ⟨u,hu,heu⟩ := of_nodes (n := n) (k := fun _ => 1) (fun i => ha (.inl i))
  let s := tag ∘ b
  choose k hk hl using fun j => balance (base_pos hp t s u j)
    (base_lt hX hpX t ht s u (fun i => (hu i).2.trans_eq (Nat.add_comm 1 n)) j)
    (hp (r j)).one_lt (hrB j) n
  refine ⟨padMap r,fun j => nodes (k j) n,fun _ => card_nodes ..,fun w hw => ?_⟩
  obtain ⟨v,hv,hev⟩ := of_nodes (n := n) (k := k) hw
  have had : Admissible p (enlarged t r) X B n (triple p t r s u v) :=
    admissible hp hinj hr hd hd' s u v (fun i => (hu i).1)
      (fun j => (hk j).trans_le (hv j).1) (fun j => hl j _ (hv j).1 (hv j).2)
  have he : directions Finset.univ t b (Sum.elim (fun i => u i) (fun i => u i)) =
      directions Finset.univ t b a := by
    funext i; cases i <;> simp [directions,coords,flatten,heu]
  have hm := h _ had
  unfold s at hm
  rw [shift_triple hp hinj,he,funext hev,← add_assoc] at hm
  exact hm

/-- R is a stock of at least n+3 small primes including 2, each
bounded by B. For the first n+3 primes this gives the constant of §3. -/
theorem paired {D : Samples ι A (Option J) Unit} (hX : 1 < X)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hpX : ∀ i, p i ≤ X)
    (R : Finset ι) (hR : n + 3 ≤ R.card) (hB : ∀ i ∈ R, p i ≤ B)
    (hd : p d = 2) (hdR : d ∈ R) (hg : BoundedGrids D p X B n) :
    PairedGrids D n := by
  intro t ht
  obtain ⟨r,hr,hd'⟩ := reserve t R d hdR ht hR
  obtain ⟨y,hy,h⟩ := hg (enlarged t r) (enlarged_card ht r)
  have h' := padded hX hp hinj hpX ht (fun j => (hr j).2) (fun j => hB _ (hr j).1) hd hd' h
  exact ⟨y,fun i hi => hy i (Finset.mem_union_left _ hi),h' firstOnly,fun i _ => h' (moveOne i)⟩

end CommonPrimeCutoff.Padding
#print axioms CommonPrimeCutoff.Padding.padded
#print axioms CommonPrimeCutoff.Padding.paired
