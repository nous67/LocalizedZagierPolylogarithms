import Mathlib

/-!
# Lists for cyclic cuts of blocks
-/
namespace GoncharovCut

abbrev Vertex := Option ℕ

def block (s k n : ℕ) : List Vertex :=
  ((List.range (k+1)).map fun i => some (s+i)) ++ List.replicate (n-k) none

def left (L : List Vertex) (j a : ℕ) : List Vertex := (L.rotate j).take (a+1)

def right (L : List Vertex) (j a : ℕ) : List Vertex :=
  (L.rotate j).take 1 ++ (L.rotate j).drop (a+1)

theorem block_length (s k n : ℕ) (h : k ≤ n) : (block s k n).length = n+1 := by
  simp only [block, List.length_append, List.length_map, List.length_range, List.length_replicate]
  omega

end GoncharovCut

#print axioms GoncharovCut.block_length
