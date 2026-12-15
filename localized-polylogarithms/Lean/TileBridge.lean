import TileLaws
import TileIndex
import TileStatement

/-!
# Full ring-valued laws from uncolored number-field counts

Use a common finite alphabet for all the rough points, take every
nonzero modulus below the specified cutoff, then extend the colored
laws by zero to the whole ring. Coprimality is preserved across
different translates, even if the original tiles are not disjoint.
-/
noncomputable section
open NumberField Finset RoughPrime TileStatement TileLaws
open scoped Classical
namespace TileBridge

private theorem push_sum {α : Type*} (D : Finset α) (s : Finset ↥D) (u : Finset α)
    (a : ↥D → ℝ) (w : α → ℝ)
    (he : ∀ x : ↥D, w x.val = a x)
    (hin : ∀ x ∈ s, x.val ∈ u)
    (hout : ∀ y ∈ u, w y ≠ 0 → ∃ x ∈ s, x.val = y) :
    ∑ y ∈ u, w y = ∑ x ∈ s, a x := by
  have hsub : s.image Subtype.val ⊆ u := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hin x hx
  rw [← sum_subset hsub (fun y hy hn => of_not_not fun hw => hn (mem_image.mpr (hout y hy hw))),
    sum_image Subtype.val_injective.injOn]
  exact sum_congr rfl fun x _ => he x

private theorem card_lift {α : Type*} (D V : Finset α) (hsub : V ⊆ D)
    (s : Finset ↥D) (hs : ∀ x : ↥D, x ∈ s ↔ x.val ∈ V) : s.card = V.card := by
  have e : s.image Subtype.val = V := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (hs x).mp hx
    · intro hy
      exact mem_image.mpr ⟨⟨y,hsub hy⟩,(hs _).mpr hy,rfl⟩
  exact (card_image_of_injective s Subtype.val_injective).symm.trans (congrArg card e)

variable {F : Type} [Field F] [NumberField F]

/-- All four families of uncolored hypotheses are uniform in the
translate, and class models are independent of the particular unit. -/
theorem build (C : Type*) [Fintype C] [Nonempty C]
    (Z : Finset (𝓞 F)) (T : 𝓞 F → Finset (𝓞 F))
    {W A H N L δ X : ℝ} {K : ℕ}
    (hW : 1 < W) (hA : 0 ≤ A) (hH : 0 < H) (hN : 0 < N) (hL : 0 < L)
    (hδ : 0 < δ) (hd : δ ≤ 1/(4*L)) (hX : 0 < X) (hXW : X ≤ W)
    (hn : ∀ x : 𝓞 F, rough F W x → x ≠ 0)
    (hb : ∀ z ∈ Z, ∀ x ∈ T z, ∀ σ : F →+* ℂ, ‖σ (algebraMap (𝓞 F) F x)‖ ≤ A*H)
    (hK : (A*H)^Module.finrank ℚ F < W^(K+1))
    (hrough : ∀ z ∈ Z, 1/L - δ ≤ ((sifted F W (T z)).card : ℝ)/N)
    (hclass : ∀ z ∈ Z, ∀ q : Ideal (𝓞 F), q ≠ ⊥ → (Ideal.absNorm q : ℝ) ≤ X →
      ∃ model : ℝ, ∀ v : 𝓞 F ⧸ q, IsUnit v →
      |(((sifted F W (T z)).filter fun x => Ideal.Quotient.mk q x = v).card : ℝ)/N-model| ≤ δ)
    (ht : ((Fintype.card C : ℝ) * Z.card *
        ((∑ q : ↥(TileIndex.moduli F X), (Nat.card (TileIndex.G F q) : ℝ)) + 1)) *
      ((Fintype.card C : ℝ)^K * (((4*A)^Module.finrank ℚ F)^2 * (idealSum F / Real.sqrt W))) <
      (δ*N/H^Module.finrank ℚ F)^2) :
    ∃ a : Sample F C, Good Z T W (2*L*(Fintype.card C:ℝ)^K/N) X (8*L*δ) a := by
  let V : 𝓞 F → Finset (𝓞 F) := fun z => sifted F W (T z)
  let D := Z.biUnion V
  let S : ↥Z → Finset ↥D := fun z => univ.filter (fun x => x.val ∈ V z.val)
  have sub (z : ↥Z) : V z.val ⊆ D := fun x hx => mem_biUnion.mpr ⟨z.val,z.property,hx⟩
  have memS (z : ↥Z) (x : ↥D) : x ∈ S z ↔ x.val ∈ V z.val := by
    simp only [S, mem_filter, mem_univ, true_and]
  have hx (x : ↥D) : ∃ z ∈ Z, x.val ∈ T z ∧ rough F W x.val := by
    obtain ⟨z,hz,hh⟩ := mem_biUnion.mp x.property
    exact ⟨z,hz,mem_filter.mp hh⟩
  have hxr (x : ↥D) : rough F W x.val := by
    obtain ⟨_,_,_,hr⟩ := hx x
    exact hr
  have hw := zero_lt_one.trans hW
  have hcut (x : ↥D) (p : Pr F) (hp : x.val ∈ p.asIdeal) :
      W ≤ (Ideal.absNorm p.asIdeal : ℝ) := by
    by_contra! h
    exact hxr x p ((SingularProduct.mem_primesUpTo F hw p).mpr h.le) hp
  let Q := ↥(TileIndex.moduli F X)
  let G : Q → Type := TileIndex.G F
  letI : ∀ q : Q, Fintype (G q) := TileIndex.enumG F
  letI : ∀ q : Q, DecidableEq (G q) := fun q => Classical.typeDecidableEq (G q)
  letI : ∀ q : Q, Nonempty (G q) := fun q => ⟨(1 : (𝓞 F ⧸ q.val)ˣ)⟩
  have hq (q : Q) : q.val ≠ ⊥ ∧ (Ideal.absNorm q.val : ℝ) ≤ X :=
    (TileIndex.mem F hX q.val).mp q.property
  let r : ∀ q : Q, ↥D → G q := fun q x =>
    (unit_of_rough F hw (hq q).1 ((hq q).2.trans hXW) (hxr x)).unit
  have eq (q : Q) (v : G q) (x : ↥D) :
      r q x = v ↔ Ideal.Quotient.mk q.val x.val = v.val := by
    rw [← Units.val_inj]
    rfl
  have htotal (z : ↥Z) : 1/L - δ ≤ ((S z).card : ℝ)/N := by
    rw [card_lift D _ (sub z) _ (memS z)]
    exact hrough z.val z.property
  have hres (z : ↥Z) (q : Q) : ∃ model : ℝ, ∀ v : G q,
      |(((S z).filter fun x => r q x = v).card : ℝ)/N-model| ≤ δ := by
    obtain ⟨b,hm⟩ := hclass z.val z.property q.val (hq q).1 (hq q).2
    refine ⟨b,fun v => ?_⟩
    have hsub := (filter_subset (fun y => Ideal.Quotient.mk q.val y = v.val) (V z.val)).trans (sub z)
    rw [card_lift D _ hsub _ (by intro x; simp only [mem_filter, memS, eq])]
    exact hm v.val v.isUnit
  have count : testCount C (↥Z) G = (Fintype.card C : ℝ) * Z.card *
      ((∑ q : ↥(TileIndex.moduli F X), (Nat.card (TileIndex.G F q) : ℝ)) + 1) := by
    simp only [testCount, Fintype.card_coe]
    simp only [← Nat.card_eq_fintype_card]
    rfl
  have hb' (x : ↥D) (σ : F →+* ℂ) :
      ‖σ (algebraMap (𝓞 F) F x.val)‖ ≤ A*H := by
    obtain ⟨z,hz,hh,_⟩ := hx x
    exact hb z hz _ hh σ
  obtain ⟨c,w,g⟩ := TileLaws.construct C (fun x : ↥D => x.val) Subtype.val_injective S r
    hW hA hH hN hL hδ hd (fun x => hn _ (hxr x)) hcut hb' hK htotal hres
    (by rw [count]; exact ht)
  let f : C → 𝓞 F → 𝓞 F → ℝ := fun i z x => if hz : z ∈ Z then
    if h : x ∈ D then w i ⟨z,hz⟩ ⟨x,h⟩ else 0 else 0
  have fe (i : C) (z : ↥Z) (x : ↥D) : f i z.val x.val = w i z x := by
    simp only [f, dif_pos z.property, dif_pos x.property]
  have unpack (i : C) (z x : 𝓞 F) (hh : f i z x ≠ 0) :
      ∃ hz : z ∈ Z, ∃ h : x ∈ D, (⟨x,h⟩ : ↥D) ∈ S ⟨z,hz⟩ ∧ w i ⟨z,hz⟩ ⟨x,h⟩ ≠ 0 := by
    unfold f at hh
    split at hh
    · rename_i hz
      split at hh
      · rename_i h
        exact ⟨hz,h,of_not_not (fun he => hh (g.off _ _ _ he)),hh⟩
      · contradiction
    · contradiction
  have inTile (z : ↥Z) (x : ↥D) (hs : x ∈ S z) : x.val ∈ T z.val :=
    (mem_filter.mp ((memS z x).mp hs)).1
  refine ⟨(c,f), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i z x h
    obtain ⟨hz,hx,hs,_⟩ := unpack i z x h
    have hr := hxr ⟨x,hx⟩
    exact ⟨hz,inTile _ _ hs,hn x hr,hr⟩
  · intro i z x h
    obtain ⟨hz,hx,_,hw'⟩ := unpack i z x h
    exact g.color i ⟨z,hz⟩ ⟨x,hx⟩ hw'
  · intro i j hij z y x u hx hu
    obtain ⟨hz,hx',_,h₁⟩ := unpack i z x hx
    obtain ⟨hy,hu',_,h₂⟩ := unpack j y u hu
    exact g.pairwise i j hij ⟨z,hz⟩ ⟨y,hy⟩ ⟨x,hx'⟩ ⟨u,hu'⟩ h₁ h₂
  · intro i z x
    by_cases hf : f i z x = 0
    · change 0 ≤ f i z x ∧ f i z x ≤ _
      rw [hf]
      exact ⟨le_rfl,by positivity⟩
    · obtain ⟨hz,hx,_,_⟩ := unpack i z x hf
      change 0 ≤ f i z x ∧ f i z x ≤ _
      rw [fe i ⟨z,hz⟩ ⟨x,hx⟩]
      exact g.atom _ _ _
  · intro i z hz
    let z' : ↥Z := ⟨z,hz⟩
    exact (push_sum D (S z') (T z) (w i z') (f i z) (fe i z') (inTile z') (by
      intro y _ hy
      obtain ⟨_,hd',hs,_⟩ := unpack i z y hy
      exact ⟨⟨y,hd'⟩,hs,rfl⟩)).trans (g.total i z')
  · intro i z hz q hq' hnorm v hv
    let q' : Q := ⟨q,(TileIndex.mem F hX q).mpr ⟨hq',hnorm⟩⟩
    let z' : ↥Z := ⟨z,hz⟩
    let v' : G q' := hv.unit
    have heq (x : ↥D) : r q' x = v' ↔ Ideal.Quotient.mk q x.val = v :=
      eq q' v' x
    have data := g.residue i z' q' v'
    have hp := push_sum D ((S z').filter (fun x => r q' x = v'))
      ((T z).filter (fun x => Ideal.Quotient.mk q x = v)) (w i z') (f i z) (fe i z') (by
        intro x hm
        obtain ⟨hs,hv'⟩ := mem_filter.mp hm
        exact mem_filter.mpr ⟨inTile z' x hs, (heq x).mp hv'⟩) (by
        intro y hy h
        obtain ⟨_,hd',hs,_⟩ := unpack i z y h
        exact ⟨⟨y,hd'⟩,mem_filter.mpr ⟨hs,(heq _).mpr (mem_filter.mp hy).2⟩,rfl⟩)
    rw [← Nat.card_eq_fintype_card, ← hp] at data
    exact data

end TileBridge
#print axioms TileBridge.build
