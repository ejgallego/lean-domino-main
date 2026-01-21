import Domino.Proof
import Lean

#print Domino.Proof.«the canonical document object name»
#print «block._@.Domino.Proof.4060355395._hygCtx._hyg.17»

def a : Verso.Doc.DocReconstruction

open Lean Meta in
#eval show MetaM Unit from do
  let env ← getEnv
  env.constants.forM fun name info => do
    if name.toString.contains "Domino" then
      IO.println s!"--- {name} ---"

      -- Print the type
      IO.println s!"Type: {info.type}"

      -- Print the value/contents if available
      match info with
      | .defnInfo val =>
        IO.println s!"Definition: {val.value}"
      | .thmInfo val =>
        IO.println s!"Theorem: {val.value}"
      | .axiomInfo _ =>
        IO.println "Axiom (no value)"
      | .opaqueInfo _ =>
        IO.println "Opaque (no value)"
      | .quotInfo _ =>
        IO.println "Quotient (no value)"
      | .inductInfo _ =>
        IO.println "Inductive type"
      | .ctorInfo _ =>
        IO.println "Constructor"
      | .recInfo _ =>
        IO.println "Recursor"
  IO.println ""


open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  env.constants.forM fun name info => do
    if name.toString.contains "Domino" then  -- use contains instead of startsWith
      IO.println s!"{name}"
