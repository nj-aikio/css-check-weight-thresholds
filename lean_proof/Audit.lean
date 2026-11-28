import LeanProof
import Lean
import LeanChecker.Replay

/- The audit file runs after the proof library has been built. -/
open Lean Elab Command

/-- Collect the kernel inputs for a fresh replay. Mutual inductives require their
    siblings and constructors even when the target names just one member. -/
private partial def collectForReplay (env : Environment) (todo : List Name)
    (seen : Std.HashMap Name ConstantInfo := {}) : Except String (Std.HashMap Name ConstantInfo) := do
  match todo with
  | [] => return seen
  | name :: rest =>
    if seen.contains name then return ← collectForReplay env rest seen
    let some info := env.checked.get.find? name | throw s!"missing kernel declaration {name}"
    if info.isUnsafe || info.isPartial then throw s!"unsafe or partial dependency {name}"
    let extra := match info with
      | .inductInfo i => i.all ++ i.ctors
      | .ctorInfo c => [c.induct]
      | .quotInfo _ => [`Eq]
      | _ => []
    let deps := info.getUsedConstantsAsSet.toList
    collectForReplay env (extra ++ deps ++ rest) (seen.insert name info)

set_option maxRecDepth 100000 in
run_cmd do
  let env ← getEnv
  let mut names : List Name := []
  let mut theorems := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`LeanProof).isPrefixOf mod do continue
    for name in data.constNames do
      let some info := env.checked.get.find? name | throwError "missing declaration {name}"
      if info.isAxiom then throwError "project declares an axiom: {name}"
      -- Lean generates unsafe executable helpers for safe definitions compiled by
      -- well-founded recursion. They cannot occur in the safe kernel inputs below.
      if info.isUnsafe || info.isPartial then continue
      if let .thmInfo _ := info then theorems := theorems + 1
      names := name :: names
  if theorems == 0 then throwError "no project theorems found"
  -- The same collector used by #print axioms visits both types and proof terms.
  let audit := names.forM CollectAxioms.collect
  let (_, state) := (audit.run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  for moduleName in env.header.moduleNames do
    if (`LeanProof).isPrefixOf moduleName then Lean.logInfo m!"REPLAY_MODULE {moduleName}"
  Lean.logInfo m!"Project safe kernel declarations {names.length}, theorems {theorems}, axioms {state.axioms}"
  let closure ← match collectForReplay env names with
    | .ok value => pure value
    | .error msg => throwError "{msg}"
  for (name, info) in closure do
    if info.isAxiom && !#[`propext, `Classical.choice, `Quot.sound].contains name then
      throwError "fresh replay encountered an unexpected axiom: {name}"
  -- This is the replay implementation distributed with leanchecker 4.28.
  -- Kernel declarations can refer only to names added to this empty environment.
  let replayed ← liftIO ((← mkEmptyEnvironment).replay' closure)
  for name in names do
    unless (replayed.toKernelEnv.find? name).isSome do throwError "fresh replay omitted {name}"
  Lean.logInfo m!"Fresh Lean kernel checked {closure.size} transitive declarations."

#print axioms LeanProof.Counterexample.corrected_nonidentity
#print axioms Aligned.css_aligned_eleven
#print axioms LeanProof.Phase.CSSBridge.corrected_T_logical_eleven
#print axioms LeanProof.Phase.CSSBridge.corrected_CCZ_eleven
#print axioms LeanProof.Phase.CSSBridge.corrected_CCZ_logical_eleven
#print axioms LeanProof.MatchedPhysical.matched_CCZ_identity
#print axioms LeanProof.MatchedPhysical.matched_corrected_action
#print axioms LeanProof.Phase.CSSBridge.uniform_T_sixteen
#print axioms LeanProof.Phase.CSSBridge.uniform_T_logical_sixteen
#print axioms LeanProof.Phase.LevelTwo.exact_S_five
#print axioms LeanProof.Phase.LevelTwo.exact_CZ_five
#print axioms LeanProof.Classification.projective_octad_classification
#print axioms LeanProof.Geometry.rm_duality
#print axioms LeanProof.Matching.local_rank_squeeze
#print axioms LeanProof.Matching.rm13_self_dual
#print axioms LeanProof.Phase.ComplexModel.corrected_T_triple_even
#print axioms LeanProof.Phase.ComplexModel.corrected_CCZ_triple_even
#print axioms LeanProof.Phase.ComplexModel.uniform_divisibility
#print axioms LeanProof.Quadratic.diagonal_clifford_form
#print axioms LeanProof.Phase.LevelTwo.exact_S_five
#print axioms LeanProof.Phase.LevelTwo.exact_CZ_five
#print axioms LeanProof.Phase.LevelTwo.uniform_S_eight
#print axioms LeanProof.DegreeBound.degree_bound
#print axioms LeanProof.Twelve.twelve_point_support
#print axioms LeanProof.Honeycomb.distance_lower
#print axioms LeanProof.Honeycomb.distance_upper
#print axioms LeanProof.Honeycomb.phase_on_cosets
#print axioms LeanProof.Honeycomb.phase_not_additive_on_normalizers
#print axioms LeanProof.LowWeight.low_weight
#print axioms LeanProof.LowWeight.dual_low_weight
#print axioms LeanProof.LowWeight.sharp_threshold
#print axioms LeanProof.LowWeight.min_weight
#print axioms LeanProof.LevelBridge.moment_flat
#print axioms LeanProof.LevelBridge.reduced_row_level
