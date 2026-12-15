import SourceFullResults
import SourceConvention
import SourceSpanning
import NumberFieldSources
import PairedNormalized


/- Report transitive dependencies, using the declaring module found in
   this import environment. Mathlib and compiler declarations with no
   project source file are excluded from the local size calculation. -/
open Lean
run_cmd do
  let env ← getEnv
  let mut locals : NameSet := {}
  for ent in ← System.FilePath.readDir "." do
    let p := ent.path
    unless p.extension == some "lean" do continue
    let some mod := p.fileStem | throwError "No stem for {p}"
    locals := locals.insert mod.toName
  for (label, n) in [("Zagier", `BBDR.Published.integral_zagier_all_weights),
      ("Goncharov", `GoncharovCut.Presentation.Spec.EdgeRealization.shrinking_window),
      ("Joint", `NumberFieldReview.from_sources),
      ("Paired", `PairedDensity.normalized_count),
      ("Regulator", `BBDR.Published.source_zagier),
      ("Depth", `NumberFieldAudit.goncharov),
      ("Aligned", `NumberFieldAudit.aligned),
      ("Decomposition", `NumberFieldAudit.from_decomposition),
      ("Skew", `BBDR.Published.zagier_of_skew),
      ("Full", `NumberFieldAudit.full_results)] do
    let (_, report) := ((CollectAxioms.collect n).run env).run {}
    for ax in report.axioms do
      unless [`propext,`Quot.sound,`Classical.choice].contains ax do
        throwError "Unexpected axiom {ax}"
    let mut block := ""
    for k in report.visited do
      let some idx := env.getModuleIdxFor? k | throwError "Missing source module for {k}"
      let m := env.header.moduleNames[idx.toNat]!
      if locals.contains m then
        block := block ++ s!"{label}\t{m}\t{k}\n"
    IO.print block
