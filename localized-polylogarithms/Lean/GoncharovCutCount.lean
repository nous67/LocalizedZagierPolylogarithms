import GoncharovCutLists

/-!
# Nonzero vertices in cyclic cuts

Each cut counts its base vertex twice. If both parts meet their respective
depth thresholds, the base is nonzero and both counts are exact. On a block,
the two counts force the location of the cut.
-/

namespace GoncharovCut

/-- Number of labelled vertices, with multiplicity. -/
def nz (L : List Vertex) : ℕ := (L.filter Option.isSome).length

theorem nz_append (L M : List Vertex) : nz (L ++ M) = nz L + nz M := by
  simp [nz]

theorem nz_drop (L : List Vertex) (j : ℕ) : nz (L.drop j) = nz L - nz (L.take j) := by
  have h := nz_append (L.take j) (L.drop j)
  rw [List.take_append_drop] at h
  omega

theorem nz_cut (L : List Vertex) (j a : ℕ) :
    nz (left L j a) + nz (right L j a) = nz L + nz ((L.rotate j).take 1) := by
  have h : nz ((L.rotate j).take (a+1)) + nz ((L.rotate j).drop (a+1)) = nz L := by
    rw [← nz_append, List.take_append_drop]
    exact ((L.rotate_perm j).filter Option.isSome).length_eq
  rw [left, right, nz_append]
  omega

theorem nz_total (L : List Vertex) (j a : ℕ) :
    nz (left L j a) + nz (right L j a) ≤ nz L + 1 := by
  rw [nz_cut]
  apply Nat.add_le_add_left
  exact (List.length_filter_le _ _).trans (by rw [List.length_take]; exact min_le_left _ _)

theorem nz_block (s k n : ℕ) : nz (block s k n) = k + 1 := by
  simp [block, nz, List.filter_map, Function.comp_def]

theorem nz_take_block (s k n t : ℕ) :
    nz ((block s k n).take t) = min t (k+1) := by
  rw [block, List.take_append, nz_append, ← List.map_take, List.take_replicate]
  simp [-List.map_take, nz, List.filter_map, Function.comp_def]

/-- The two terms count labels before and after wrapping around the block. -/
theorem nz_rotate_take (s k n j t : ℕ) (hk : k ≤ n) (hj : j ≤ n) :
    nz (((block s k n).rotate j).take t) =
      (min (j+t) (k+1) - min j (k+1)) + min (min (t - (n+1-j)) j) (k+1) := by
  have hj' : j ≤ (block s k n).length := by rw [block_length _ _ _ hk]; omega
  rw [List.rotate_eq_drop_append_take hj', List.take_append, nz_append,
    List.take_drop, nz_drop, List.take_take, List.take_take, List.length_drop,
    block_length _ _ _ hk, Nat.min_eq_left (Nat.le_add_right j t),
    nz_take_block, nz_take_block, nz_take_block]

/-- Uniqueness only requires that each piece have room for one extra label. -/
theorem surviving_of_lt (s p q a b j : ℕ) (hpa : p < a) (hqb : q < b)
    (hj : j ≤ a+b) (hL : p+1 ≤ nz (left (block s (p+q) (a+b)) j a))
    (hR : q+1 ≤ nz (right (block s (p+q) (a+b)) j a)) : j = q := by
  have hk : p+q ≤ a+b := by omega
  have hsum := nz_total (block s (p+q) (a+b)) j a
  rw [nz_block] at hsum
  have hn : nz (left (block s (p+q) (a+b)) j a) = p+1 := by omega
  have he : j ≤ p+q := by
    have hcut := nz_cut (block s (p+q) (a+b)) j a
    rw [nz_block, nz_rotate_take _ _ _ _ _ hk hj] at hcut
    omega
  rw [left, nz_rotate_take _ _ _ _ _ hk hj] at hn
  omega

theorem surviving (s p q a b j : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hpa : 2*p ≤ a) (hqb : 2*q ≤ b) (hj : j ≤ a+b)
    (hL : p+1 ≤ nz (left (block s (p+q) (a+b)) j a))
    (hR : q+1 ≤ nz (right (block s (p+q) (a+b)) j a)) : j = q :=
  surviving_of_lt s p q a b j (by omega) (by omega) hj hL hR

end GoncharovCut

#print axioms GoncharovCut.nz_total
#print axioms GoncharovCut.surviving
