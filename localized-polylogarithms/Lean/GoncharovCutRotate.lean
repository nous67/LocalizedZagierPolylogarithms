import GoncharovCutLists

/-!
# Cyclic cuts through the final marked vertex

The left block starts at the pivot. The right list starts with that same
pivot, followed by the remaining empty positions and then the prefix of
marked vertices. Moving the pivot and the empty positions to the end
restores the original linear order of the marked vertices.
-/
namespace GoncharovCut

private theorem rotate_size {α : Type*} (L R : List α) (m : ℕ) (hm : L.length = m) :
    (L ++ R).rotate m = R ++ L := by
  rw [← hm, List.rotate_append_length_eq]

theorem rotated_block (s k n j : ℕ) (hj : j ≤ k) :
    (block s k n).rotate j =
      (((List.range (k-j+1)).map fun i => some (s+j+i)) ++ List.replicate (n-k) none) ++
        ((List.range j).map fun i => some (s+i)) := by
  have h : ((List.range (k+1)).map fun i => some (s+i)) =
      ((List.range j).map fun i => some (s+i)) ++
      ((List.range (k-j+1)).map fun i => some (s+j+i)) := by
    rw [show k+1 = j+(k-j+1) by omega, List.range_add, List.map_append, List.map_map]
    simp only [Function.comp_def, Nat.add_assoc]
  rw [block, h, List.append_assoc]
  exact rotate_size _ _ _ (by simp)

theorem pivot_block (s k n j : ℕ) (hj : j ≤ k) :
    ((block s k n).rotate j).take 1 = [some (s+j)] := by
  rw [rotated_block s k n j hj, List.range_succ_eq_map (n:=k-j), List.map_cons, Nat.add_zero]
  rfl

theorem cut_block (s k n j a : ℕ) (hkn : k ≤ n) (hj : j ≤ k)
    (ha : k-j ≤ a) (hb : a ≤ n-j) :
    (block s k n).rotate j = block (s+j) (k-j) a ++
      (List.replicate (n-a-j) none ++ ((List.range j).map fun i => some (s+i))) := by
  rw [rotated_block s k n j hj, show n-k = a-(k-j)+(n-a-j) by omega, List.replicate_add]
  simp only [block, List.append_assoc]

theorem left_block (s k n j a : ℕ) (hkn : k ≤ n) (hj : j ≤ k)
    (ha : k-j ≤ a) (hb : a ≤ n-j) :
    left (block s k n) j a = block (s+j) (k-j) a := by
  rw [left, cut_block s k n j a hkn hj ha hb]
  exact List.take_left' (block_length (s+j) (k-j) a ha)

theorem right_block (s k n j a : ℕ) (hkn : k ≤ n) (hj : j ≤ k)
    (ha : k-j ≤ a) (hb : a ≤ n-j) :
    (right (block s k n) j a).rotate (n-a-j+1) = block s j (n-a) := by
  rw [right, pivot_block s k n j hj, cut_block s k n j a hkn hj ha hb,
    List.drop_left' (block_length (s+j) (k-j) a ha), ← List.append_assoc]
  let L : List Vertex := [some (s+j)] ++ List.replicate (n-a-j) none
  have hL : L.length = n-a-j+1 := by simp [L]
  rw [rotate_size L _ _ hL, block, List.range_succ, List.map_append, List.append_assoc]
  rfl

end GoncharovCut

#print axioms GoncharovCut.left_block
#print axioms GoncharovCut.right_block
