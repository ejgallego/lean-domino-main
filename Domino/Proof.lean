import Verso
import VersoManual
import Verso.Doc.Elab
import VersoManual.InlineLean
import ProofWidgets
import Domino.Env

import Mathlib

open Verso.Genre Manual InlineLean

set_option doc.verso true
set_option pp.rawOnError true

-- set_option trace.Elab.info true
-- No warnings for line length
set_option verso.code.warnLineLength 0

/-! Simple TexWidget implementation -/
section TexWidget

open Lean ProofWidgets

structure TexParams where
  /-- Name of a constant to get the type of. -/
  latex : String
  displayMode : Bool
  output : String := "mathml"
  deriving Server.RpcEncodable

set_option linter.unusedVariables false

@[widget_module]
def texWidget : Component TexParams where
  javascript := "
    import katex from 'https://cdn.jsdelivr.net/npm/katex@0.16.27/+esm'
    import * as React from 'react';

    function loadStyle(url) {
      // Create the link element
      const link = document.createElement('link');

      link.rel = 'stylesheet';
      link.type = 'text/css';
      link.href = url;

      // Optional: Log when it's finished loading
      link.onload = () => console.log(`CSS loaded: ${url}`);
      link.onerror = () => console.error(`Error loading CSS: ${url}`);

      // Add it to the head
      document.head.appendChild(link);
    }

    loadStyle('https://cdn.jsdelivr.net/npm/katex@0.16.28/dist/katex.min.css');

    export default function(props) {
      const latex = props.latex || '\\emptyset'
      let output = props.output
      let displayMode = props.displayMode
      let formula = katex.renderToString(latex, {output, displayMode})
      return React.createElement('div', { dangerouslySetInnerHTML: { __html: formula } })
    }"

end TexWidget

#widget texWidget with ( {latex := "\\sum_i x_i + y_i", displayMode := true} : TexParams)

/-! Instrumenting Verso inline math elaboration to call the TexWidget -/
section InlineMath

open Lean Elab Doc.Syntax Verso.Doc.Elab

-- Expander that will override the Verso regular expander for inline math
@[inline_expander Lean.Doc.Syntax.inline_math]
def expand_inline : InlineExpander -- Syntax → DocElabM (TSyntax `term)
  | stx@`(inline| \math code( $s )) => do
    let prevLatex ← getTexDefs
    let latex := String.intercalate "\n" prevLatex.defs.toList ++ s.getString
    let props := Server.rpcEncode ({ latex, displayMode := false } : TexParams)
    Widget.savePanelWidgetInfo texWidget.javascriptHash props (← getRef)
    Lean.Doc.Syntax.inline_math.expand stx
  | _ => throwUnsupportedSyntax

@[inline_expander Lean.Doc.Syntax.display_math]
def expand_display : InlineExpander
  | stx@`(inline| \displaymath code( $s )) => do
    let prevLatex ← getTexDefs
    let latex := s.getString
    if let .some line := latex.lines.toList.get?Internal 0 then
      if String.startsWith line.toString "%label: " then
        let label := line.drop "%label: ".length
        let texenv ← getTexDefs
        let texmap := texenv.labels.insert label.toName latex
        -- IO.println s!"detected label: {label}"
        setTexDefs ⟨texenv.defs, texmap⟩
    let latex := String.intercalate "\n" prevLatex.defs.toList ++ s.getString
    let props := Server.rpcEncode ({ latex, displayMode := true } : TexParams)
    Widget.savePanelWidgetInfo texWidget.javascriptHash props (← getRef)
    Lean.Doc.Syntax.display_math.expand stx
  | _ => throwUnsupportedSyntax

@[code_block]
def tex : CodeBlockExpanderOf Unit
  | _cfg, strLit => do
    addTexDef strLit.getString
    ``(Verso.Doc.Block.code $(quote strLit.getString))
--     Lean.Doc.Syntax.codeblock.expand strLit

-- Hook into variable command elaboration
open Lean Elab Command in
@[command_elab Lean.Parser.Command.variable]
def elabVariableWithWidget : CommandElab := fun stx => do
  -- First, do the normal variable elaboration
  -- logInfo m!"Hello"
  let vars := stx[1].getSepArgs
  let varStx := vars[0]!
  let binderIdent := varStx[1]
  -- logInfo m!"{repr binderIdent}"
  let varName := binderIdent[0].getId
  let texEnv ← liftCoreM getTexDefs
  -- logInfo m!"var name is: {varName}"
  if let .some texCode := texEnv.labels.get? varName then
    -- logInfo m!"label is here!"
    let props := Server.rpcEncode ({ latex := texCode, displayMode := true } : TexParams)
    liftCoreM $ Widget.savePanelWidgetInfo texWidget.javascriptHash props (← getRef)
  -- Continue with standard elaboration
  elabVariable stx

end InlineMath

#doc (Manual) "Domino Proof" =>

# Proof for Yuval's Domino Proof

Puzzle: Can you cover a $10 \times 10$ board with 2 by 1 tiles, such that the
number of horizontal and vertical tiles is the same?

This file explains Filmus's solution and proof to the puzzle, "pen and paper"
style. Spoiler: _You can't!_

(Here are some useful latex shortcuts for our use:)

```tex
\newcommand{\tup}[1]{\left\langle #1 \right\rangle}
\newcommand{\abs}[1]{\left| #1 \right|}
```

## Definitions

$$`
\newcommand{\tup}[1]{\left\langle #1 \right\rangle}
\newcommand{\abs}[1]{\left| #1 \right|}

\begin{align}
H = \set{ \set{ \tup{x, y}, \tup{x + 1, y} } \mid \substack{ x \in 0..8 \\ y \in 0..9 } } \\
V = \set{ \set{ \tup{x, y}, \tup{x, y + 1} } \mid \substack{ x \in 0..9 \\ y \in 0..8 } } \\
D \subseteq H \cup V
\end{align}
`

```lean
set_option synthInstance.maxHeartbeats 20000

instance (m : Nat): Coe (Fin m) (Fin (m + 1)) where
  coe := Fin.castSucc

instance (A B C : Type) [Coe A B] : Coe (A × C) (B × C) where
  coe x := (x.1, x.2)

-- instance (A B C : Type) [Coe A B] : Coe (C × A) (C × B) where
--  coe x := (x.1, x.2)

#check ((fun (x : Fin 2) => x) : Fin 2 → Fin 6)

def Piece := (Fin 9 × Fin 9) × (Fin 9 × Fin 9)
  deriving DecidableEq, Fintype

def H : Finset Piece :=
   { ( (Fin.castSucc x , y), (Fin.succ x, y) ) | (x : Fin 8) (y : Fin 9) }

def V : Finset Piece :=
  { ( (x , Fin.castSucc y), (x, Fin.succ y) ) | (x : Fin 9) (y : Fin 8) }

section D_def

set_option linter.unusedVariables false

-- variable (D : Finset Piece)
set_option autoImplicit true

variable {D} (D_range : D ⊆ H ∪ V)

set_option autoImplicit false
```

## Assumptions

Assume $`D` is a cover of our $`10 \times 10` board:

($`\in^2` is the relation $`a \in^2 c \iff \exists b \in c, a \in b`)

$$`%label: D_disjoint
\begin{align}
& \forall d_1, d_2 \in D.~ d_1 \cap d_2 = \varnothing \\
& \set{p \mid p \in^2 D} = {\color{red} 0..9 \times 0..9}
\end{align}
`

And assume, by contradiction, $`\abs{D \cap H} = \abs{D \cap V}`
-/

```lean
variable
  (D_disjoint : ∀ (d1 d2 : Piece), d1 ∈ D → d2 ∈ D → d1 != d2 → [d1.1, d1.2, d2.1, d2.2].Nodup)

variable
  (D_total : Finset.biUnion {({ p.1, p.2 } : Finset (Fin 9 × Fin 9)) | p ∈ D } id = Finset.univ)

-- Mathcomp? Not sure about the imset, for the bind monad
-- {imset p.1, p.2 | p ∈ D} = {:set 'I_9 x 'I_9}
open Lean Elab Tactic in
elab "texDemo " latex:str : tactic => do
  let latex := latex.getString
  -- logInfo msg.getString
  let props := Server.rpcEncode ({ latex, displayMode := true } : TexParams)
  Widget.savePanelWidgetInfo texWidget.javascriptHash props (← getRef)

theorem foo : ∀ (n : Nat) , n = n := by
  intro
  texDemo "x_i + 2 + 2"
  rfl

end D_def
```
