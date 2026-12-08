import OAI.Hierarchy.PaperBounds
import OAI.Hierarchy.PrimeFlats
import Lean.Util.CollectAxioms

/-! # Transitive axioms of the prime-field existence and all-fields transfer theorems -/

open Lean Elab Command in
run_cmd liftCoreM do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let theorems := #[``OAI.Hierarchy.prime_flats,
      ``OAI.Hierarchy.UnboundedPrimeFieldFlats.all_dimensions]
  for decl in theorems do
    let axioms ← collectAxioms decl
    logInfo m!"{decl} depends on {axioms}"
    for name in axioms do
      unless allowed.contains name do throwError "{decl} uses nonstandard axiom {name}"
