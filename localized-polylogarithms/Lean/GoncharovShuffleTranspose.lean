import GoncharovCutShuffle

/-!
# Transpose of the length-weighted unshuffle

Splitting a word includes the cuts before the first and after the last
letter. The slotwise pairing kills mismatched lengths. Consequently the
length and sign attached to an unshuffle can be read off on the other
side of the pairing, with the second word reversed.
-/

noncomputable section
namespace GoncharovCut

variable {α β V W : Type*} [AddCommGroup V] [AddCommGroup W]

def splitSum : List β → (List β → List β → V) → V
  | [], H => H [] []
  | a :: r, H => H [] (a :: r) + splitSum r (fun l s => H (a :: l) s)

theorem splitSum_congr (r : List β) (H K : List β → List β → V)
    (h : ∀ l s, l ++ s = r → H l s = K l s) :
    splitSum r H = splitSum r K := by
  induction r generalizing H K with
  | nil => exact h [] [] rfl
  | cons a r ih =>
    rw [splitSum,splitSum,h [] (a::r) rfl]
    exact congrArg (_ + ·) (ih _ _ fun l s e => h (a::l) s (congrArg (a :: ·) e))

theorem splitSum_map (r : List β) (u : V →+ W) (H : List β → List β → V) :
    splitSum r (fun l s => u (H l s)) = u (splitSum r H) := by
  induction r generalizing H with
  | nil => rfl
  | cons a r ih =>
    rw [splitSum,splitSum,map_add,ih (fun l s => H (a::l) s)]

theorem splitSum_add (r : List β) (H K : List β → List β → V) :
    splitSum r (fun l s => H l s + K l s) = splitSum r H + splitSum r K := by
  induction r generalizing H K with
  | nil => rfl
  | cons a r ih =>
    simp only [splitSum,ih]
    abel

theorem splitSum_sub (r : List β) (H K : List β → List β → V) :
    splitSum r (fun l s => H l s - K l s) = splitSum r H - splitSum r K := by
  induction r generalizing H K with
  | nil => rfl
  | cons a r ih =>
    simp only [splitSum,ih]
    abel

theorem splitSum_zero (r : List β) : splitSum r (fun _ _ => (0 : V)) = 0 := by
  induction r <;> simp_all [splitSum]

theorem splitSum_smul [Module ℚ V] (r : List β) (c : ℚ) (H : List β → List β → V) :
    splitSum r (fun l s => c • H l s) = c • splitSum r H :=
  splitSum_map r (AddMonoidHom.mk' (fun v : V => c • v) (smul_add c)) H

theorem splitSum_mul (r : List β) (c : ℚ) (H : List β → List β → ℚ) :
    splitSum r (fun l s => c * H l s) = c * splitSum r H :=
  splitSum_smul r c H

theorem splitSum_last (r : List β) (H : List β → List β → V)
    (h : ∀ l s, l ++ s = r → s ≠ [] → H l s = 0) :
    splitSum r H = H r [] := by
  induction r generalizing H with
  | nil => rfl
  | cons a r ih =>
    rw [splitSum,h [] (a::r) rfl (List.cons_ne_nil _ _),zero_add]
    exact ih _ fun l s e hs => h (a::l) s (congrArg (a :: ·) e) hs

theorem splitSum_pure (r : List β) (H : List β → List β → V)
    (h : ∀ l s, l ++ s = r → l ≠ [] → s ≠ [] → H l s = 0) (h0 : H [] r = 0) :
    splitSum r H = H r [] := by
  apply splitSum_last
  intro l s e hs
  by_cases hl : l = []
  · subst l
    rw [List.nil_append] at e
    exact e.symm ▸ h0
  · exact h l s e hl hs

theorem unshuffle_splitSum (w : List α) (r : List β)
    (F : List α → List α → List β → List β → V) :
    unshuffle w (fun p q => splitSum r (F p q)) =
      splitSum r (fun l s => unshuffle w (fun p q => F p q l s)) := by
  induction w generalizing F with
  | nil => rfl
  | cons a w ih =>
    simp only [unshuffle,splitSum_add]
    rw [ih (fun p q => F (a::p) q),ih (fun p q => F p (a::q))]

variable (φ : α → β → ℚ)

theorem pairing_length_ne (p : List α) (r : List β) (h : p.length ≠ r.length) :
    pairing φ p r = 0 := by
  induction p generalizing r with
  | nil => cases r <;> simp_all [pairing]
  | cons x p ih =>
    cases r with
    | nil => rfl
    | cons y r => rw [pairing,ih r (by simpa using h),mul_zero]

theorem pairing_append (p q : List α) (r : List β) :
    pairing φ (p ++ q) r = splitSum r (fun l s => pairing φ p l * pairing φ q s) := by
  induction p generalizing r with
  | nil =>
    cases r <;> simp [pairing,splitSum,splitSum_zero]
  | cons x p ih =>
    cases r with
    | nil => simp [pairing,splitSum]
    | cons y r =>
      simp only [List.cons_append,pairing,splitSum,zero_mul,zero_add,ih,mul_assoc,splitSum_mul]

theorem pairing_append_of_length (p q : List α) (l s : List β) (h : p.length = l.length) :
    pairing φ (p ++ q) (l ++ s) = pairing φ p l * pairing φ q s := by
  induction p generalizing l with
  | nil =>
    have hl : l = [] := List.length_eq_zero_iff.mp h.symm
    simp [hl,pairing]
  | cons x p ih =>
    cases l with
    | nil => simp at h
    | cons y l => rw [List.cons_append,List.cons_append,pairing,pairing,
        ih l (by simpa using h),mul_assoc]

theorem pairing_reverse_both (p : List α) (r : List β) :
    pairing φ p.reverse r.reverse = pairing φ p r := by
  by_cases h : p.length = r.length
  · induction p generalizing r with
    | nil =>
      have hr : r = [] := List.length_eq_zero_iff.mp h.symm
      simp [hr]
    | cons x p ih =>
      cases r with
      | nil => simp at h
      | cons y r =>
        have hl : p.length = r.length := by simpa using h
        rw [List.reverse_cons,List.reverse_cons,pairing_append_of_length _ _ _ _ _ (by simpa using hl),
          ih r hl]
        simp [pairing,mul_comm]
  · rw [pairing_length_ne _ _ _ (by simpa using h),pairing_length_ne _ _ _ h]

theorem pairing_reverse (p : List α) (s : List β) :
    pairing φ p.reverse s = pairing φ p s.reverse := by
  simpa using pairing_reverse_both φ p s.reverse

theorem weighted_pairing_append (p q : List α) (r : List β) :
    (p.length : ℚ) * (-1:ℚ)^q.length * pairing φ (p ++ q.reverse) r =
      splitSum r (fun l s => (l.length : ℚ) * (-1:ℚ)^s.length *
        (pairing φ p l * pairing φ q s.reverse)) := by
  rw [pairing_append,← splitSum_mul]
  apply splitSum_congr
  intro l s _
  rw [pairing_reverse]
  by_cases hp : p.length = l.length
  · by_cases hq : q.length = s.length
    · rw [hp,hq]
    · rw [pairing_length_ne φ q s.reverse (by simpa using hq),mul_zero,mul_zero,mul_zero]
  · rw [pairing_length_ne φ p l hp,zero_mul,mul_zero,mul_zero]

theorem shuffle_transpose (w : List α) (r : List β) :
    unshuffle w (fun p q => (p.length : ℚ) * (-1:ℚ)^q.length * pairing φ (p ++ q.reverse) r) =
      splitSum r (fun l s => (l.length : ℚ) * (-1:ℚ)^s.length *
        ((shuffles l s.reverse).map (pairing φ w)).sum) := by
  simp only [weighted_pairing_append]
  rw [unshuffle_splitSum w r (fun p q l s => (l.length : ℚ) * (-1:ℚ)^s.length *
    (pairing φ p l * pairing φ q s.reverse))]
  simp only [unshuffle_mul,unshuffle_pairing]

end GoncharovCut
#print axioms GoncharovCut.splitSum_map
#print axioms GoncharovCut.splitSum_sub
#print axioms GoncharovCut.splitSum_pure
#print axioms GoncharovCut.pairing_append
#print axioms GoncharovCut.shuffle_transpose
