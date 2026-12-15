import HitTransport
import TraceTransport
import CollisionMultiplicity

/-!
# Multiplicity from packing lifted image centers

Fix one real representative of the target point. Each point in a finite
fiber selects a source center and a lift of its image. Over a single
lift the source centers differ by elements of the annihilator of the
gcd ideal. The displacement identity recovers the source point from
the lifted image and the source center class.
-/

noncomputable section
open NumberField WeightFive.FourierCount TorusMultiply Finset
open scoped Classical
namespace FiberCount

variable {F : Type} [Field F] [NumberField F]

/-- A lifted image center that can occur above the real target lift y. -/
def Admissible (a : 𝓞 F) (Y : ℝ) (P : F → (Axis F → ℝ) → Prop)
    (y : Axis F → ℝ) (z : F) : Prop :=
  ∃ θ β, P θ β ∧ TraceCenter.center F z = multiply a (TraceCenter.center F θ) ∧
    ∀ v : InfinitePlace F, v.embedding z = TraceLift.lift F y v -
      v.embedding (algebraMap (𝓞 F) F a) * TraceLift.lift F β v / (Y : ℂ)

variable {a : 𝓞 F} {D : Ideal (𝓞 F)} {Y L : ℝ} {U : Set (UnitAddTorus (Axis F))}

/-- For each distinct lifted image, translate by one of its source centers.
The translation records only a class in the annihilator of D. -/
theorem count {ι : Type*} [Fintype ι] (hD : D ≠ ⊥)
    (c : ι → UnitAddTorus (Axis F)) (z : ι → F)
    (hg : ∀ i, TorusExact.conductor (c i) ⊔ Ideal.span {a} = D)
    (he : ∀ i, TraceCenter.center F (z i) = multiply a (c i))
    (hi : ∀ i j, c i = c j → z i = z j → i = j) :
    Fintype.card ι ≤ Ideal.absNorm D * (univ.image z).card := by
  let s := univ.image z
  let key (i : ι) : s := ⟨z i,mem_image_of_mem z (mem_univ i)⟩
  have hs (u : s) : ∃ i, z i = u.val := by
    obtain ⟨i,_,h⟩ := mem_image.mp u.property
    exact ⟨i,h⟩
  choose base hb using hs
  letI := CollisionMultiplicity.finite hD
  letI := Fintype.ofFinite (CollisionMultiplicity.level D)
  have hdiff (i : ι) : c i - c (base (key i)) ∈ CollisionMultiplicity.level D := by
    apply CollisionMultiplicity.collision hD (hg i) (hg _)
    rw [← he, ← he, hb]
  let code (i : ι) : CollisionMultiplicity.level D × s :=
    (⟨c i - c (base (key i)),hdiff i⟩,key i)
  have inj : Function.Injective code := by
    intro i j h
    have hk : key i = key j := congrArg Prod.snd h
    have hc : c i - c (base (key i)) = c j - c (base (key j)) :=
      congrArg (fun p : CollisionMultiplicity.level D × s => p.1.val) h
    rw [hk] at hc
    exact hi i j (sub_left_injective hc) (congrArg Subtype.val hk)
  have hc := Fintype.card_le_of_injective code inj
  rw [Fintype.card_prod, Fintype.card_coe] at hc
  rw [← CollisionMultiplicity.card hD, Nat.card_eq_fintype_card]
  exact hc

/-- A packing bound for lifted image centers implies a pointwise bound
on the multiplicity of integral multiplication restricted to U. -/
theorem bound (ha : a ≠ 0) (hD : D ≠ ⊥) (P : F → (Axis F → ℝ) → Prop)
    (cover : ∀ α ∈ U, ∃ θ β, P θ β ∧ α = TorusBox.scaled (TraceCenter.center F θ) Y β)
    (gcd : ∀ θ β, P θ β → TorusExact.conductor (TraceCenter.center F θ) ⊔ Ideal.span {a} = D)
    (packing : ∀ y (s : Finset F), (∀ z ∈ s, Admissible a Y P y z) → (s.card : ℝ) ≤ L) :
    HitTransport.Bound a U ((Ideal.absNorm D : ℝ) * L) := by
  intro τ t ht
  obtain ⟨y,hy,_⟩ := ChordLift.real_lift τ
  choose θ β hP hα using fun i : t => cover i.val (ht _ i.property).1
  have hy' (i : t) (j : Axis F) : (y j : UnitAddCircle) = multiply a i.val j := by
    rw [(ht _ i.property).2,hy]
  choose z he hz using fun i : t =>
    TraceTransport.exists_lift F (θ i) a Y (β i) y (hα i) (hy' i)
  have hinj (i j : t) (hc : TraceCenter.center F (θ i) = TraceCenter.center F (θ j))
      (h : z i = z j) : i = j := by
    apply Subtype.ext
    apply TraceTransport.unique F ha (hα i) (hα j) hc (hz i)
    rw [h]
    exact hz j
  have hc := count hD (fun i => TraceCenter.center F (θ i)) z
    (fun i => gcd _ _ (hP i)) he hinj
  rw [Fintype.card_coe] at hc
  have hl : ((univ.image z).card : ℝ) ≤ L := by
    apply packing y
    intro w hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    exact ⟨θ i,β i,hP i,he i,hz i⟩
  exact le_trans (by exact_mod_cast hc) (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))

end FiberCount
#print axioms FiberCount.count
#print axioms FiberCount.bound
