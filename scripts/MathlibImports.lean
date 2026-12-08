import Cache.IO
import Lean.Elab.ParseImportsFast

open Lean System

/-- Walk outside mathlib until we reach modules covered by its cache.
The cache executable handles the closure within mathlib itself. -/
partial def collectImports (srcPath : Lean.SearchPath) (file : FilePath) :
    StateT (Std.HashSet Name × Std.HashSet Name) IO Unit := do
  let header ← parseImports' (← IO.FS.readFile file) file.toString
  for imp in header.imports do
    let (visited, roots) ← get
    if visited.contains imp.module then
      continue
    set (visited.insert imp.module, roots)
    if Cache.IO.isPartOfMathlibCache imp.module then
      modify fun (visited, roots) => (visited, roots.insert imp.module)
    else if let some source ← srcPath.findWithExt "lean" imp.module then
      collectImports srcPath source

def main (sources : List String) : IO Unit := do
  let srcPath ← getSrcSearchPath
  let (_, (_, roots)) ← (sources.forM fun source => collectImports srcPath ⟨source⟩).run (∅, ∅)
  for name in roots.toArray.qsort Name.quickLt do
    IO.println name
