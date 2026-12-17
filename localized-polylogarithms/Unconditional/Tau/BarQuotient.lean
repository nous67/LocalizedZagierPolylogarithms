import BarIndependence
import SymbolPeriods

/-!
# Fixed lines, the Bloch-Wigner evaluation and the remaining rank question

The map on H₃ kills classes of cycles supported in a subgroup fixing a line.
This includes the triangular and diagonal subgroups in any basis. We use a
slightly larger subspace, since only the first step of each bar simplex has
to fix the line. No assertion of homology stability is used.
-/
noncomputable section
namespace ZagierBridge.Bar
open CategoryTheory groupHomology Finsupp NumberField TauCeti
open scoped Classical TensorProduct Matrix
set_option maxHeartbeats 5000000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 410000

variable {F : Type} [Field F]

def chain (z : cycles (coeff F) 3) : (Fin 3 → Group2 F) →₀ ℚ :=
  iCycles (coeff F) 3 z

def lineClasses (F : Type) [Field F] : Submodule ℚ (H₃ F) :=
  Submodule.span ℚ {c | ∃ (w : Point F) (z : cycles (coeff F) 3),
    groupHomology.π (coeff F) 3 z = c ∧
    ∀ g ∈ (chain z).support, g 0 • w = w}

abbrev Reduced (F : Type) [Field F] := (H₃ F) ⧸ lineClasses F

variable (v : Point F) [Infinite F]

theorem evaluate (z : cycles (coeff F) 3) :
    fromHomology v (groupHomology.π (coeff F) 3 z) = eval v (chain z) :=
  congrArg (fun f => ModuleCat.Hom.hom f z) (on_cycles v)

theorem fixed_line (w : Point F) (z : cycles (coeff F) 3)
    (hz : ∀ g ∈ (chain z).support, g 0 • w = w) :
    fromHomology v (groupHomology.π (coeff F) 3 z) = 0 := by
  rw [independent w v,evaluate,eval,Finsupp.linearCombination_apply,Finsupp.sum]
  apply Finset.sum_eq_zero
  intro g hg
  simp [scalar,value,hz g hg]

theorem lines_le_ker : lineClasses F ≤ LinearMap.ker (fromHomology v).hom := by
  rw [lineClasses,Submodule.span_le]
  rintro _ ⟨w,z,rfl,hz⟩
  exact fixed_line v w z hz

def reducedMap : Reduced F →ₗ[ℚ] ZagierSymbols.Ambient F :=
  (lineClasses F).liftQ (fromHomology v).hom (lines_le_ker v)

theorem reducedMap_mk (c : H₃ F) :
    reducedMap v ((lineClasses F).mkQ c) = fromHomology v c := rfl

omit [Infinite F] in
theorem real_evaluation (g h k : Group2 F) (σ : Place F 2) :
    ((Bloch.regulator F).toIntLinearMap.liftBaseChange ℚ (scalar v g h k)) σ =
      6 * Polylog.blochWigner (σ.val.embedding
        (Projectivization.crossRatio v (g • v) ((g*h) • v) ((g*h*k) • v))) := by
  change ((1:ℚ) • Bloch.regulator F (value v g h k)) σ = _
  rw [one_smul,value,tet,six,map_nsmul,Pi.smul_apply,Bloch.regulator_symbol,nsmul_eq_mul]
  norm_num

theorem real_cycle (z : cycles (coeff F) 3) (σ : Place F 2) :
    ((Bloch.regulator F).toIntLinearMap.liftBaseChange ℚ
      (fromHomology v (groupHomology.π (coeff F) 3 z))) σ =
    ∑ g ∈ (chain z).support, ((chain z g : ℚ) : ℝ) * (6 * Polylog.blochWigner
      (σ.val.embedding (Projectivization.crossRatio v (g 0 • v) ((g 0*g 1) • v)
        ((g 0*g 1*g 2) • v)))) := by
  rw [evaluate,eval,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_smul,Pi.smul_apply,real_evaluation,← Rat.cast_smul_eq_qsmul ℝ,smul_eq_mul]

/-- The two remaining algebraic obligations along this route are explicit.
The first concerns hitting classes. The second is a bound after killing
fixed-line homology. Neither follows from the cocycle identity alone. -/
theorem rank_of_homology [NumberField F]
    (hit : ∀ z : BBDR.Cycle F 0, ∃ c : H₃ F, fromHomology v c = ZagierSymbols.symbol F z)
    (fin : Module.Finite ℚ (Reduced F))
    (bound : Module.finrank ℚ (Reduced F) ≤ Fintype.card (Place F 2)) :
    ZagierSymbols.RankBound F := by
  have hs : ZagierSymbols.space F ≤ LinearMap.range (reducedMap v) := by
    rw [ZagierSymbols.space,Submodule.span_le]
    rintro _ ⟨z,rfl⟩
    obtain ⟨c,hc⟩ := hit z
    exact ⟨(lineClasses F).mkQ c,hc⟩
  have hi := Submodule.inclusion_injective hs
  exact ⟨Module.Finite.of_injective (Submodule.inclusion hs) hi,
    (LinearMap.finrank_le_finrank_of_injective hi).trans
      ((reducedMap v).finrank_range_le.trans bound)⟩

end ZagierBridge.Bar
#print axioms ZagierBridge.Bar.fixed_line
#print axioms ZagierBridge.Bar.reducedMap
#print axioms ZagierBridge.Bar.real_cycle
#print axioms ZagierBridge.Bar.rank_of_homology
