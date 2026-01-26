import Std.Data.HashMap
import VersoManual
import Domino.Proof

open Verso Doc
open Verso.Genre Manual

open Std (HashMap)

def config : RenderConfig where
  emitTeX := true
  emitHtmlSingle := .no
  emitHtmlMulti := .immediately
  htmlDepth := 2

def main := manualMain (%doc Domino.Proof) (config := config)
