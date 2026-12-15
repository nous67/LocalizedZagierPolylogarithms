import GoncharovBoxAlgebra
import GoncharovBoxData

/-!
# The five-term relation in a box of real embeddings

One real coordinate proves each nonvanishing condition. Membership at
every coordinate gives both zero values for each of the five pairs.
-/
namespace GoncharovDilogr.Box
set_option maxHeartbeats 1500000

variable {F V I : Type*} [Field F] [Nonempty I] [AddCommGroup V] {f : F → V}

theorem good_of_goodR (ρ : I → F →+* ℝ) (p : ℝ)
    (hz : ∀ x : F, (∀ i, ρ i x ∈ Set.Ioo p (1-p)) → f x = 0)
    {d P Q : F} (hg : ∀ i, GoodR p (ρ i d) (ρ i P) (ρ i Q)) :
    Good f d P Q := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨hP,hQ,hA,hB,hD,_,_⟩ := hg i
  have lift (t : F) (ht : 0 < ρ i t) : t ≠ 0 := (map_ne_zero (ρ i)).mp ht.ne'
  refine ⟨lift _ hP,lift _ hQ,lift _ ?_,lift _ ?_,lift _ ?_,hz _ ?_,hz _ ?_⟩
  · simpa only [map_add,map_mul,map_one] using hA
  · simpa only [map_add,map_mul,map_one] using hB
  · simpa only [map_add,map_mul] using hD
  · intro j
    simpa only [map_div₀,map_add,map_mul] using (hg j).2.2.2.2.2.1
  · intro j
    simpa only [map_div₀,map_add,map_mul,map_one] using (hg j).2.2.2.2.2.2

theorem transfer (h : FiveRelation f) (ρ : I → F →+* ℝ) (p : ℝ)
    (hz : ∀ x : F, (∀ i, ρ i x ∈ Set.Ioo p (1-p)) → f x = 0)
    (x y : F) (hn : ∀ i, Nice p (ρ i x) (ρ i y)) : f x = f y := by
  by_cases he : x = y
  · rw [he]
  obtain ⟨k⟩ := ‹Nonempty I›
  obtain ⟨hx,hx',hy,hy',_⟩ := hn k
  have nonone (t : F) (ht : ρ k t < 1) : t ≠ 1 := by
    rintro rfl
    exact ht.ne (map_one (ρ k))
  apply spread h x y ((map_ne_zero (ρ k)).mp hx.ne') (nonone x hx')
    ((map_ne_zero (ρ k)).mp hy.ne') (nonone y hy') he
  refine ⟨?_,?_,?_,?_,?_⟩ <;> apply good_of_goodR ρ p hz <;> intro i <;>
    simp only [map_sub,map_div₀,map_add,map_mul,map_one,map_ofNat]
  · exact (hn i).2.2.2.2.1
  · exact (hn i).2.2.2.2.2.1
  · exact (hn i).2.2.2.2.2.2.1
  · exact (hn i).2.2.2.2.2.2.2.1
  · exact (hn i).2.2.2.2.2.2.2.2

end GoncharovDilogr.Box
#print axioms GoncharovDilogr.Box.good_of_goodR
#print axioms GoncharovDilogr.Box.transfer
