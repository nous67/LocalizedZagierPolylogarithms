import GoncharovSpecFull
import GoncharovFullDescent

/-!
# Rational specialization relations, including weight one in the test

The cumulative subspace R n F uses only relations of weights at most n.
In the next step, we take differences of specializations at zero and one
of words over F(t) in weight n+1 whose full cut vanishes modulo the old
relations. The logarithm factor is retained throughout the test.
This is the recursive construction of §2.3 of
Charlton–Matveiakin–Radchenko–Rudenko.
-/
noncomputable section
open scoped Classical TensorProduct
namespace GoncharovCut.Presentation.Spec
open Full
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 3100

abbrev A (F : Type*) [Field F] := Space (Arel F)

variable {K k : Type*} [Field K] [Field k]
  {O : ValuationSubring K} (r : O →+* k)
  (ℓ : G K →ₗ[ℚ] G k) (hℓ : ∀ x : K, res r x ≠ 0 → ℓ (log x) = log (res r x))

include hℓ in
theorem full_sp_cut (x : A K) :
    d k (sp r x) = TensorProduct.map (fullSp r ℓ) (fullSp r ℓ) (d K x) := by
  have he : (d k).comp (sp r) =
      (TensorProduct.map (fullSp r ℓ) (fullSp r ℓ)).comp (d K) := by
    apply quotient_ext
    intro L
    rw [LinearMap.comp_apply,LinearMap.comp_apply]
    by_cases h : Flat L id
    · rw [cor_flat h,map_zero,map_zero,map_zero,map_zero]
    obtain ⟨M,hn,he⟩ := norm_presentation r L h
    rw [he,sp_integral r M hn,d_cor,d_cor,full_cut_integral r ℓ hℓ M hn]
  exact LinearMap.congr_fun he x

def reduce (U : Submodule ℚ (A K)) :
    Full.V (Arel K) →ₗ[ℚ] ((A K ⧸ U) × G K) :=
  U.mkQ.prodMap LinearMap.id

def cutMod (U : Submodule ℚ (A K)) :=
  (TensorProduct.map (reduce U) (reduce U)).comp (d K)

def prim (n : ℕ) (U : Submodule ℚ (A K)) : Submodule ℚ (A K) :=
  (affine K).weights n ⊓ LinearMap.ker (cutMod U)

theorem cutMod_factor {U : Submodule ℚ (A K)} {B : Type*} [AddCommGroup B] [Module ℚ B]
    (T : A K →ₗ[ℚ] B) (hT : U ≤ LinearMap.ker T) {x : A K} (hx : cutMod U x = 0) :
    TensorProduct.map (T.prodMap ℓ) (T.prodMap ℓ) (d K x) = 0 := by
  let f := (U.liftQ T hT).prodMap ℓ
  have he : T.prodMap ℓ = f.comp (reduce U) := by
    apply LinearMap.ext
    rintro ⟨u,v⟩
    rfl
  rw [he,← TensorProduct.map_map]
  change TensorProduct.map f f (cutMod U x) = 0
  rw [hx,map_zero]

theorem prim_map (T : A K →ₗ[ℚ] A k)
    (hd : ∀ x, d k (T x) = TensorProduct.map (T.prodMap ℓ) (T.prodMap ℓ) (d K x))
    (n : ℕ) (hw : (affine K).weights n ≤ ((affine k).weights n).comap T)
    {U : Submodule ℚ (A K)} {U' : Submodule ℚ (A k)} (hT : U ≤ U'.comap T)
    {x : A K} (hx : x ∈ prim n U) : T x ∈ prim n U' := by
  refine ⟨hw hx.1,LinearMap.mem_ker.mpr ?_⟩
  rw [cutMod,LinearMap.comp_apply,hd,TensorProduct.map_map]
  have he : (reduce U').comp (T.prodMap ℓ) = (U'.mkQ.comp T).prodMap ℓ := rfl
  rw [he]
  apply cutMod_factor ℓ _ _ (LinearMap.mem_ker.mp hx.2)
  intro u hu
  rw [LinearMap.mem_ker,LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact hT hu

abbrev atPoint (a : K) : A (RatFunc K) →ₗ[ℚ] A K := sp (finiteResidue a)

theorem atPoint_cut (a : K) (x : A (RatFunc K)) :
    d K (atPoint a x) =
    TensorProduct.map ((atPoint a).prodMap (logSpec a)) ((atPoint a).prodMap (logSpec a))
      (d (RatFunc K) x) :=
  full_sp_cut _ _ (logSpec_residue a) x

theorem prim_atPoint (a : K) (n : ℕ) {U : Submodule ℚ (A (RatFunc K))}
    {U' : Submodule ℚ (A K)} (h : U ≤ U'.comap (atPoint a))
    {x : A (RatFunc K)} (hx : x ∈ prim n U) : atPoint a x ∈ prim n U' :=
  prim_map _ _ (atPoint_cut a) _ (sp_weights _ n) h hx

def difference (F : Type*) [Field F] : A (RatFunc F) →ₗ[ℚ] A F :=
  atPoint (0:F) - atPoint (1:F)

def R : ℕ → (F : Type*) → [Field F] → Submodule ℚ (A F)
  | 0, _, _ => ⊥
  | n+1, F, _ => R n F ⊔ (prim (n+1) (R n (RatFunc F))).map (difference F)

def allRel (F : Type*) [Field F] := ⨆ n, R n F
def W (F : Type*) [Field F] : Submodule ℚ (Free F) := (allRel F).comap (Arel F).mkQ

theorem R_mono (F : Type*) [Field F] : Monotone (fun n => R n F) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [R]
  exact le_sup_left

theorem R_le_all (F : Type*) [Field F] (n : ℕ) : R n F ≤ allRel F :=
  le_iSup (fun m => R m F) n

theorem diff_mem {n : ℕ} {x : A (RatFunc K)} (hx : x ∈ prim (n+1) (R n (RatFunc K))) :
    atPoint (0:K) x - atPoint (1:K) x ∈ R (n+1) K := by
  rw [R]
  exact (show (prim (n+1) (R n (RatFunc K))).map (difference K) ≤
    R n K ⊔ _ from le_sup_right) ⟨x,hx,rfl⟩

theorem Arel_le_W (F : Type*) [Field F] : Arel F ≤ W F := by
  intro x hx
  change (Arel F).mkQ x ∈ allRel F
  have he : (Arel F).mkQ x = 0 := by
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact hx
  rw [he]
  exact (allRel F).zero_mem

theorem allRel_le {U : Submodule ℚ (A K)}
    (h : ∀ n, ∀ x ∈ prim (n+1) (R n (RatFunc K)), atPoint (0:K) x - atPoint (1:K) x ∈ U) :
    allRel K ≤ U := by
  apply iSup_le
  intro n
  induction n with
  | zero => rw [R]; exact bot_le
  | succ n ih =>
    rw [R]
    refine sup_le ih ?_
    rintro _ ⟨x,hx,rfl⟩
    exact h n x hx

def Specializes (F : Type*) [Field F] : Prop :=
  ∀ (n : ℕ) (a : F), R n (RatFunc F) ≤ (R n F).comap (atPoint a)

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms full_sp_cut
#print axioms cutMod_factor
#print axioms prim_map
#print axioms atPoint_cut
#print axioms prim_atPoint
#print axioms R_mono
#print axioms diff_mem
#print axioms Arel_le_W
