import Lean.CoreM
import Lean.Environment

open Lean

structure TexDefs where
   defs : Array String := #[]
   labels : NameMap String := Std.TreeMap.empty
deriving Inhabited

initialize texWidgetExt : Lean.EnvExtension TexDefs ←
  Lean.registerEnvExtension (pure $ default)
-- Get the current value

def getTexDefs : Lean.CoreM TexDefs := do
  return texWidgetExt.getState (← getEnv)

-- Set a new value
def setTexDefs (s : TexDefs) : Lean.CoreM Unit := do
  modifyEnv (texWidgetExt.setState · s)

def addTexDef (s : String) : Lean.CoreM Unit := do
  let td ← getTexDefs
  setTexDefs { defs := td.defs.append #[s] }
