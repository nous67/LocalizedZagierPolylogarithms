import Lean
import Lean.Replay

/- Run from the project root after lake build. Read only the project's
   compiled declarations and replay them over an import of Mathlib.
   Reconstruct the elaborator environment at module boundaries so that
   generated private names are local to their own compilation unit. -/
open Lean

private def kindOfEntry : ConstantInfo → String
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

private def requireProjectResult (env : Environment) (project : NameSet)
    (n : Name) (definitionExpected : Bool := false) : IO Unit := do
  unless project.contains n do
    throw <| IO.userError s!"not a replayed project declaration: {n}"
  let some ci := env.toKernelEnv.find? n
    | throw <| IO.userError s!"missing project declaration: {n}"
  match ci, definitionExpected with
  | .thmInfo _, false | .defnInfo _, true => pure ()
  | _, _ =>
    let expected := if definitionExpected then "definition" else "theorem"
    throw <| IO.userError s!"{n} should be a {expected}, found {kindOfEntry ci}"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut env ← importModules #[{ module := `Mathlib }] {}
  let mut todo : Std.HashMap Name ModuleData := {}
  for ent in ← System.FilePath.readDir "." do
    let p := ent.path
    unless p.extension == some "lean" do continue
    let some mod := p.fileStem | throw <| IO.userError "missing file stem"
    let (md, _) ← readModuleData (System.FilePath.mk ".lake/build/lib/lean" / (mod ++ ".olean"))
    todo := todo.insert mod.toName md
  let total := todo.size
  let mut allNames : Array Name := #[]
  let mut excluded : Array Name := #[]
  let mut count := 0
  let mut ignored := 0
  let mut duplicates := 0
  for _ in [:total] do
    if todo.isEmpty then break
    let ready := todo.toList.filter fun (_, md) => md.imports.all fun i => !todo.contains i.module
    if ready.isEmpty then throw <| IO.userError "cyclic import graph"
    for (name, md) in ready do
      todo := todo.erase name
      let mut cs : Std.HashMap Name ConstantInfo := {}
      for ci in md.constants do
        if ci.isUnsafe || ci.isPartial then
          ignored := ignored + 1
          excluded := excluded.push ci.name
          IO.println s!"Compiler entry outside safe replay in {name}: {ci.name}"
          continue
        if let .axiomInfo _ := ci then
          throw <| IO.userError s!"unexpected local axiom {ci.name}"
        if ci.getUsedConstantsAsSet.contains `sorryAx then
          throw <| IO.userError s!"placeholder in {ci.name}"
        if let some old := env.toKernelEnv.find? ci.name then
          unless kindOfEntry old == kindOfEntry ci && old.type == ci.type &&
              old.value? (allowOpaque := true) == ci.value? (allowOpaque := true) &&
              old.levelParams == ci.levelParams do
            throw <| IO.userError s!"incompatible duplicate {ci.name}"
          duplicates := duplicates + 1
          continue
        cs := cs.insert ci.name ci
        allNames := allNames.push ci.name
      count := count + cs.size
      let next ← Environment.replay cs env
      env := Environment.ofKernelEnv next.toKernelEnv
      for (n, _) in cs do
        unless (env.toKernelEnv.find? n).isSome do throw <| IO.userError s!"replay omitted {n}"
  unless todo.isEmpty do throw <| IO.userError "modules remaining"
  IO.println s!"{total} modules. {count} distinct safe declarations. {ignored} unsafe or partial entries excluded. {duplicates} repeated names."
  let project := allNames.foldl (fun (acc : NameSet) n => acc.insert n) {}
  for n in [`ZagierComparison.real_coordinates, `ZagierComparison.weight_two, `Zagier.primitive_rank, `Zagier.classical_formula, `Zagier.rank_and_determinant, `ZagierComparison.totally_real_weight_three, `ZagierComparison.mixed_supports,
      `Zagier.image_rank, `Zagier.weight_five, `Zagier.weight_five_totally_real,
      `BBDR.equiv,
      `BBDR.rank,
      `BBDR.localized,
      `BBDR.determinant,
      `BBDR.normalized,
      `BBDR.from_skew,
      `ZagierInversion.symbols_ne_zero,
      `ZagierInversion.twice_symbols_zero,
      `ZagierFlatCheck.primitive_gap,
      `Goncharov.canonical_grids,
      `Goncharov.number_field_determines,
      `Goncharov.number_field_blocks,
      `Goncharov.number_field_simultaneous,
      `Goncharov.number_field_depth,
      `GoncharovTriangular.coordinates,
      `GoncharovBox.powers_room,
      `ZagierRoots.rational_determinant,
      `ZagierComplex.rank,
      `ZagierComplex.determinant,
      `ZagierComplex.of_krs,
      `ZagierPrequotient.Tower.mod_reg,
      `BBDR.Input.volume_iff_borel,
      `ZagierBernoulli.tower_expansion,
      `ZagierComplex.from_flat,
      `ZagierComplex.rank_from_witnesses,
      `Goncharov.finite_family,
      `Goncharov.common,
      `Goncharov.simultaneous_real,
      `Goncharov.depth_of_coordinates_and_cuts,
      `Goncharov.range_and_span,
      `GoncharovSeparation.coordinates_injective,
      `GoncharovTensor.column_bottom,
      `GoncharovTensor.column_tail,
      `GoncharovTensor.simultaneous,
      `GoncharovTensor.rational_corrected,
      `GoncharovTensor.depth_criterion,
      `GoncharovCut.equation_twelve,
      `GoncharovCut.Coalgebra.lift_cut,
      `GoncharovCut.Tree.dynkin,
      `GoncharovCut.Tree.shuffle_value,
      `GoncharovCut.Coalgebra.sibling,
      `GoncharovCut.Coalgebra.word_upper,
      `GoncharovCut.Coalgebra.depth_from_generation,
      `GoncharovKoszul.B_iff,
      `GoncharovTensor.krs_span,
      `GoncharovTensor.local_iff,
      `GoncharovCut.Presentation.quotient_depth,
      `CyclicSum.cancel,
      `GoncharovCut.Presentation.jacobi,
      `GoncharovCut.Presentation.affine_jacobi,
      `GoncharovCut.Presentation.compatible_Aextra,
      `GoncharovCut.Presentation.structural,
      `GoncharovCut.Presentation.comparison_depth,
      `GoncharovCut.Presentation.affineExtra_depth_iff,
      `GoncharovCut.Presentation.affine_depth_iff,
      `GoncharovCut.Coalgebra.blocks_top,
      `GoncharovCut.Coalgebra.blocks_depth,
      `GoncharovCut.Presentation.comparison_blocks,
      `GoncharovCut.Shuffle.separation,
      `GoncharovCut.Shuffle.wordEquiv,
      `GoncharovCut.Coalgebra.lieCut_kernel,
      `GoncharovCut.Coalgebra.gradedLie_evaluation,
      `GoncharovCut.Coalgebra.first_eq,
      `GoncharovCut.Presentation.depth_of_generation,
      `GoncharovCut.Presentation.Spec.generic_commute,
      `GoncharovCut.Presentation.Spec.specializes,
      `GoncharovCut.Presentation.Spec.fullCompatible,
      `GoncharovCut.Presentation.Spec.full_point_cut,
      `GoncharovCut.Presentation.Spec.zero_iff_difference,
      `GoncharovCut.Presentation.Full.jacobi,
      `GoncharovCut.Presentation.Full.stepMap_mixed,
      `GoncharovCut.Presentation.Full.full_primitive,
      `GoncharovCut.Presentation.Full.rationalData_determinants_iff,
      `GoncharovCut.Presentation.Full.bottomWedge,
      `GoncharovCut.Presentation.Full.tailWedge,
      `GoncharovPeriod.Data.injective,
      `GoncharovPeriod.RationalData.depth,
      `GoncharovCut.Presentation.Spec.depth_from_periods,
      `GoncharovCut.Presentation.Spec.weight_two_depth,
      `GoncharovCut.Presentation.Spec.weight_two_lie,
      `GoncharovPeriod.RationalData.depth_of_separation,
      `GoncharovPeriod.det_iff_bijective,
      `GoncharovPeriod.bijective_of_bound,
      `GoncharovCut.Presentation.Spec.period_surjective,
      `GoncharovCut.Presentation.Spec.relationTest_iff,
      `GoncharovCut.Presentation.Spec.functional_iff_relations,
      `GoncharovCut.Presentation.Spec.recover_periods,
      `GoncharovCut.Presentation.Spec.arithmetic_iff_periods,
      `GoncharovCut.Presentation.Spec.exact_dimension,
      `GoncharovCut.Presentation.Spec.depth_from_separation,
      `GoncharovCut.Presentation.Spec.depth_from_arithmetic,
      `GoncharovPeriod.KRS.lead_real,
      `GoncharovPeriod.KRS.unscaled_eq,
      `GoncharovPeriod.KRS.expansion_eq,
      `GoncharovCut.Presentation.Spec.depth_from_expansion,
      `GoncharovCut.Presentation.Spec.integral_bottom,
      `GoncharovCut.Presentation.Spec.integral_next,
      `GoncharovCut.Presentation.Spec.descend_integral,
      `GoncharovCut.Presentation.Spec.global_local,
      `GoncharovCut.Presentation.Spec.cycle_compatibility,
      `GoncharovCut.Presentation.Spec.cycleMap_value,
      `GoncharovCut.Presentation.Spec.comparison_covolume_iff,
      `GoncharovCut.Presentation.Spec.global_iff,
      `GoncharovCut.Presentation.Spec.unique_values,
      `GoncharovCut.Presentation.Spec.global_localized,
      `GoncharovCut.Presentation.Spec.joint,
      `GoncharovCut.Presentation.Spec.volume_law_iff,
      `GoncharovCut.Presentation.Spec.lower_only,
      `GoncharovCut.Presentation.Spec.depth_and_nonvanishing,
      `GoncharovCut.Presentation.Spec.joint_from_tests,
      `BBDR.basis_and_rank,
      `BBDR.manuscript_of_columns,
      `BBDR.manuscript,
      `BBDR.both_from_tests,
      `GoncharovPeriod.KRS.lead_rational,
      `GoncharovPeriod.KRS.lead_unitScale,
      `GoncharovCut.Presentation.Spec.uniform_graded,
      `GoncharovCut.Presentation.Spec.universal_depth,
      `GoncharovCut.Presentation.Spec.scaled_columns,
      `GoncharovCut.Presentation.Spec.volume_from_borel,
      `GoncharovCut.Presentation.Spec.both_from_borel,
      `GoncharovCut.Presentation.Spec.weight_two_number_field,
      `GoncharovCut.Presentation.Spec.weight_three_lie,
      `GoncharovCut.Presentation.Spec.weight_three_diagonal,
      `GoncharovCut.Presentation.Spec.weight_three_le,
      `GoncharovCut.Presentation.Spec.weight_three_depth,
      `GoncharovCut.Presentation.Spec.formal_poly_inv_all,
      `GoncharovCut.Presentation.Spec.diagonal_iff_parity,
      `GoncharovCut.Presentation.Spec.top_surjection,
      `GoncharovCut.Presentation.Spec.maximal_surjection,
      `GoncharovCut.Presentation.Spec.top_words,
      `GoncharovCut.Presentation.Spec.local_joint,
      `GoncharovCut.Presentation.Spec.both_local,
      `GoncharovCut.Presentation.Spec.local_volume_iff,
      `GoncharovCut.Presentation.Spec.local_lower_only,
      `GoncharovCut.Presentation.Spec.supported_basis,
      `GoncharovCut.Presentation.Spec.depth_from_chains,
      `GoncharovCut.Presentation.Spec.named_from_chains,
      `GoncharovCut.Presentation.Spec.values_from_chains,
      `GoncharovCut.Presentation.Spec.primitiveBound_of_cofree,
      `GoncharovCut.Presentation.Spec.primitiveBound_of_chains,
      `GoncharovCut.Presentation.Spec.hodge_disc_functional,
      `GoncharovCut.Presentation.Spec.zagierEquiv_unique_on_cycles,
      `GoncharovCut.Presentation.Spec.diff_of_full,
      `GoncharovCut.Presentation.Spec.manuscript_from_lower,
      `ZagierThree.localized_three,
      `ZagierThree.midpoint_value,
      `GoncharovArch.rigidity,
      `ZagierThree.named_map,
      `ZagierThree.rational_even,
      `GoncharovCut.Coalgebra.graded_injective_iff,
      `ZagierIntegral.split_local,
      `GoncharovCut.Presentation.Spec.depth_cap_iff,
      `GoncharovCut.Presentation.Spec.depth_pred_top,
      `GoncharovCut.Presentation.Spec.formal_poly_double,
      `GoncharovCut.Presentation.Spec.formal_three_term,
      `GoncharovCut.Presentation.Spec.pureThree_near_neg,
      `GoncharovCut.Presentation.Spec.pureThree_near_one_double,
      `GoncharovCut.Presentation.Spec.claim_iff_pureThree,
      `GoncharovCut.Presentation.Spec.claim_iff_local_pureThree,
      `GoncharovCut.Presentation.Spec.claim_of_near_neg,
      `GoncharovCut.Presentation.Spec.functional_iff_higher,
      `GoncharovCut.Presentation.Spec.higher_iff_periods,
      `GoncharovCut.Presentation.Spec.depth_higher,
      `GoncharovCut.Presentation.Spec.both_higher,
      `GoncharovCut.Presentation.Spec.zagier_higher,
      `GoncharovCut.Presentation.Spec.low_det,
      `GoncharovCut.Presentation.Spec.low_zagier,
      `GoncharovCut.Presentation.Spec.flatten_cut_all,
      `GoncharovBW.specialization,
      `GoncharovBW.D_deriv,
      `GoncharovBW.D_reflect,
      `GoncharovBW.classicalD,
      `GoncharovBW.global_test,
      `GoncharovBW.functional,
      `GoncharovBW.onto,
      `GoncharovBW.injective_iff,
      `GoncharovBW.T_deriv,
      `GoncharovBW.D_at_poly,
      `GoncharovBW.quadValue_res,
      `GoncharovBW.T_specialization,
      `GoncharovBW.T_trace,
      `GoncharovBW.classicalT,
      `GoncharovBW.T_three,
      `GoncharovBW.pair_global_values,
      `GoncharovBW.pair_global,
      `GoncharovBW.pair_functional,
      `GoncharovBW.pair_localized_of_bound,
      `GoncharovBloch.symbol_five,
      `GoncharovBloch.proj_symbol,
      `GoncharovBloch.proj_onto,
      `GoncharovBloch.boundary_symbol,
      `GoncharovBloch.period_symbol,
      `GoncharovBloch.primitives_onto,
      `GoncharovBloch.pre_bijective,
      `GoncharovBloch.upper_iff,
      `GoncharovBloch.rank_exact,
      `GoncharovBloch.localized_three_det,
      `GoncharovBloch.window_span,
      `GoncharovBloch.clear_window,
      `GoncharovBloch.kill_torsion,
      `GoncharovBloch.boundary_toPre,
      `GoncharovBloch.local_representative,
      `GoncharovBloch.local_primitive_rep,
      `GoncharovBloch.local_period,
      `GoncharovBloch.transport_det,
      `GoncharovBloch.value_equiv,
      `GoncharovBloch.all_windows,
      `GoncharovBloch.named_two,
      `ZagierGaussian.degree,
      `ZagierGaussian.scale_all,
      `ZagierGaussian.card_all,
      `ZagierGaussian.field_discr,
      `ZagierGaussian.fourth,
      `ZagierGaussian.ramified,
      `ZagierGaussian.norm_root,
      `ZagierGaussian.split_exists,
      `ZagierGaussian.prime_above,
      `ZagierGaussian.cover_split,
      `ZagierGaussian.cover_inert,
      `ZagierGaussian.count_double,
      `ZagierGaussian.coeff_rec,
      `ZagierGaussian.conv_hasSum,
      `ZagierGaussian.count_coeff,
      `ZagierGaussian.factorization,
      `ZagierGaussian.character_value,
      `ZagierGaussian.character_even,
      `ZagierGaussian.character_odd,
      `ZagierGaussian.character_three,
      `ZagierGaussian.gaussian_two,
      `ZagierGaussian.gaussian_three,
      `ZagierGaussian.localized_two,
      `ZagierGaussian.concrete_two,
      `ZagierGaussian.localized_three,
      `ZagierGaussian.mid_cycle,
      `ZagierGaussian.all_weights,
      `ZagierGaussian.all_volume,
      `ZagierGaussian.named_gaussian,
      `ZagierGaussian.named_rational,
      `GoncharovCut.Presentation.Spec.volume_unit,
      `BBDR.zeta_positive,
      `BBDR.extend_project,
      `BBDR.extend_periods,
      `BBDR.borel_nondegenerate,
      `BBDR.borel_injective,
      `BBDR.contains_of_formula,
      `BBDR.exists_regulator_formula,
      `BBDR.regulatorLift_unique,
      `BBDR.zagier_from_containment,
      `BBDR.zagier_from_citations,
      `BBDR.zagier_all_weights,
      `GoncharovCut.Presentation.Spec.embedFormal_poly,
      `GoncharovCut.Presentation.Spec.embedFormal_cut,
      `GoncharovCut.Presentation.Spec.closed_iff_global,
      `GoncharovCut.Presentation.Spec.complex_iff_values,
      `GoncharovCut.Presentation.Spec.complex_global,
      `GoncharovCut.Presentation.Spec.complex_literal_global,
      `GoncharovCut.Presentation.Spec.complex_global_hodge,
      `GoncharovCut.Presentation.Spec.edgeIso_apply,
      `GoncharovCut.Presentation.Spec.edge_kernel,
      `GoncharovCut.Presentation.Spec.edge_image,
      `GoncharovCut.Presentation.Spec.primitiveQuotMap_injective,
      `GoncharovCut.Presentation.Spec.primitiveQuotEquiv_mk,
      `GoncharovCut.Presentation.Spec.quotientHomology_rep,
      `GoncharovCut.Presentation.Spec.quotientHomology_unique,
      `GoncharovCut.Presentation.Spec.inducedInput_equiv,
      `GoncharovCut.Presentation.Spec.inducedPsi_unique,
      `GoncharovCut.Presentation.Spec.rank_from_citations,
      `GoncharovCut.Presentation.Spec.relations_from_citations,
      `GoncharovCut.Presentation.Spec.goncharov_from_citations,
      `GoncharovCut.Presentation.Spec.both_from_citations,
      `GoncharovCut.Presentation.Spec.goncharov_all_weights,
      `GoncharovFarey.short_representative,
      `GoncharovFarey.signed_potential,
      `GoncharovFarey.short_ratLog,
      `NumberFieldReview.from_sources,
      `NumberFieldReview.integral_both,
      `NumberFieldReview.both,
      `NumberFieldReview.depth,
      `NumberFieldReview.from_existence,
      `BBDR.Published.integral_zagier_all_weights,
      `BBDR.Published.integral_conjecture_all_weights,
      `BBDR.Published.conjecture_via_borel,
      `BBDR.Published.diagram_iff,
      `BBDR.Published.diagram_injective,
      `BBDR.Published.borel_to_beilinson,
      `BBDR.Published.determinant_double,
      `GoncharovCut.Presentation.Spec.goncharov_edge_places,
      `GoncharovCut.Presentation.Spec.EdgeRealization.shrinking_window,
      `GoncharovCut.Presentation.Spec.EdgeRealization.primitive_dimension,
      `GoncharovCut.Presentation.Spec.EdgeRealization.CorrelatorRealization.pullback_word,
      `GoncharovCut.Presentation.Spec.EdgeRealization.CorrelatorRealization.from_midpoint,
      `GoncharovCut.Presentation.Spec.EdgeRealization.CorrelatorRealization.from_disc,
      `GoncharovPeriod.KRS.levin_circle_explicit,
      `PairedPrescription.manuscript_budget,
      `PairedPrescription.equation,
      `PairedSupport.joint_volume_cell,
      `PairedSupport.normalized,
      `DirectLabels.Groups.equation_twenty_three,
      `DirectLabels.Groups.simultaneous_laws,
      `PairedDensity.kappa_pos,
      `PairedDensity.kappa_formula,
      `PairedDensity.reference_limit,
      `PairedVolume.image,
      `PairedDensity.physical_limit,
      `PairedDensity.compare_at,
      `PairedDensity.equation_twenty,
      `PairedDensity.paired_count,
      `PairedDensity.normalized_count,
      `BBDR.Published.Chart.integralBorel_iff,
      `BBDR.Published.Chart.abs_det_reordered,
      `BBDR.Published.Chart.image_volume_eq,
      `BBDR.Published.diagram_unique,
      `BBDR.Published.source_zagier,
      `GoncharovCut.Presentation.SourceAffine.relations_eq,
      `GoncharovCut.Presentation.SourceAffine.One.equivalence_sym,
      `GoncharovCut.Presentation.SourceAffine.recursive,
      `GoncharovCut.Presentation.SourceAffine.kernel_weight,
      `GoncharovCut.Presentation.SourceAffine.weightEquiv_cor,
      `GoncharovCut.Presentation.SourceAffine.toFull_word,
      `SourceRatios.reverse,
      `SourceRatios.generic,
      `SourceSpanning.distinct_span,
      `SourceCut.transport_distinct_half,
      `SourceCut.transport_distinct_one,
      `SourceCut.extend_distinct,
      `NumberFieldReview.integralDepth_eq,
      `NumberFieldReview.cmrr42_integrals,
      `NumberFieldReview.cmrr44_integrals,
      `NumberFieldReview.cmrr44_graded,
      `NumberFieldAudit.map_weight,
      `NumberFieldAudit.surjective,
      `NumberFieldAudit.Arithmetic.grade,
      `NumberFieldAudit.Arithmetic.primitive_iff,
      `NumberFieldAudit.Arithmetic.inclusion_exact,
      `NumberFieldAudit.window,
      `NumberFieldAudit.depth,
      `NumberFieldAudit.cmrr,
      `NumberFieldAudit.goncharov,
      `NumberFieldAudit.both,
      `NumberFieldAudit.aligned,
      `NumberFieldAudit.from_decomposition,
      `BBDR.Published.comparison_primitive_iff,
      `BBDR.Published.comparison_of_skew,
      `BBDR.Published.comparison_of_modified,
      `BBDR.Published.zagier_of_skew,
      `NumberFieldAudit.fullLi_one,
      `NumberFieldAudit.one_span,
      `NumberFieldAudit.one_whole,
      `NumberFieldAudit.fullLi_high,
      `NumberFieldAudit.span_iff_image,
      `NumberFieldAudit.higher_span_iff,
      `NumberFieldAudit.full_classical,
      `NumberFieldAudit.assemble_graded,
      `NumberFieldAudit.full_results] do
    let expectDef := [`BBDR.normalized,`BBDR.equiv,`GoncharovCut.Shuffle.wordEquiv].contains n
    requireProjectResult env project n expectDef
    IO.println s!"Rechecked {n}"
  -- Check the principal results independently of the larger historical
  -- inventory. All must be local theorem declarations in the replay.
  for n in [`BBDR.Published.integral_zagier_all_weights,
      `GoncharovCut.Presentation.Spec.EdgeRealization.shrinking_window,
      `NumberFieldReview.from_sources,
      `PairedDensity.normalized_count,
      `BBDR.Published.source_zagier,
      `NumberFieldAudit.goncharov,
      `NumberFieldAudit.aligned,
      `NumberFieldAudit.from_decomposition,
      `BBDR.Published.zagier_of_skew,
      `NumberFieldAudit.full_results] do
    requireProjectResult env project n
    IO.println s!"Confirmed project theorem {n}"
  let (_, report) := ((allNames.forM CollectAxioms.collect).run env).run {}
  for n in excluded do
    if report.visited.contains n then throw <| IO.userError s!"dependency on excluded entry {n}"
  for n in report.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains n do
      throw <| IO.userError s!"unexpected axiom {n}"
  IO.println s!"Transitive axioms of all safe project declarations: {report.axioms}."
  IO.println "Lean kernel replay passed against Mathlib."
