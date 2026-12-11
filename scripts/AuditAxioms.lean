/- CI prepends imports for the library modules in the current shard. -/

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for (name, _) in env.constants do
    if let some index := env.getModuleIdxFor? name then
      if let some owner := env.allImportedModuleNames[index.toNat]? then
        if (`UWCommons).isPrefixOf owner then
          let axs ← collectAxioms name
          for axiomName in axs do
            unless allowed.contains axiomName do
              logError m!"{owner}: {name} depends on the unapproved axiom {axiomName}"
