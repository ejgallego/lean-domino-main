import Verso
import VersoManual
import Verso.Doc.Elab

open Verso.Genre Manual

open Lean Doc.Syntax Elab
open Verso.Doc.Elab

@[block_expander Lean.Doc.Syntax.para]
public meta partial def _expand : BlockExpander
  | `(block| para[ $args:inline* ]) => do
    -- dbg_trace s!"repr for block: {repr (← getRef)}"
    -- dbg_trace s!"repr for block: {(← getRef).formatStx (showInfo := true)}"
    throwUnsupportedSyntax
  | _ =>
    throwUnsupportedSyntax

@[inline_expander Lean.Doc.Syntax.inline_math]
public meta def expand : InlineExpander
  | `(inline| \math code( $s )) => do
    dbg_trace s!"expand_for {s}"
    throwUnsupportedSyntax
  | _ =>
    throwUnsupportedSyntax

#doc (Manual) "Test case" =>

# Title

Assume $`D1` is a cover for $`D2` and...
