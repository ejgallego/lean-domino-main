import Verso
import VersoManual
import Verso.Doc.Elab
import VersoManual.InlineLean
import ProofWidgets

open Verso.Genre Manual

set_option doc.verso true
-- set_option pp.rawOnError true
-- set_option trace.Elab.info true
-- No warnings for line length
set_option verso.code.warnLineLength 0

/-! Simple TexWidget implementation -/
section TexWidget

open Lean ProofWidgets

structure TexParams where
  /-- Name of a constant to get the type of. -/
  latex : String
  deriving Server.RpcEncodable

@[widget_module]
def texWidget : Component TexParams where
  javascript := "
    import katex from 'https://cdn.jsdelivr.net/npm/katex@0.16.27/+esm'
    import * as React from 'react';

    export default function(props) {
      const latex = props.latex || '\\emptyset'
      let formula = katex.renderToString(latex, {output: 'mathml'})
      return React.createElement('div', { dangerouslySetInnerHTML: { __html: formula } })
    }"

end TexWidget

#widget texWidget with ( {latex := "\\sum_i x_i + y_i"} : TexParams)

/-! Instrumenting Verso inline math elaboration to call the TexWidget -/
section InlineMath

open Lean Elab Doc.Syntax Verso.Doc.Elab

-- Expander that will override the Verso regular expander for inline math
@[inline_expander Lean.Doc.Syntax.inline_math]
public meta def expand : InlineExpander -- Syntax → DocElabM (TSyntax `term)
  | `(inline| \math code( $s )) => do
    let props := Server.rpcEncode ({ latex := s.getString } : TexParams)
    Widget.savePanelWidgetInfo texWidget.javascriptHash props (← getRef)
    Lean.Doc.Syntax.inline_math.expand (← `(inline| \math code( $s )))
  | _ => throwUnsupportedSyntax

end InlineMath

#doc (Manual) "Domino Proof" =>

# Proof for Yuval's Domino Proof

Puzzle: Can you cover a $10 \times 10$ board with 2 by 1 tiles, such that the
number of horizontal and vertical tiles is the same?

This file explains Filmus's solution and proof to the puzzle, "pen and paper"
style. Spoiler: _You can't!_

(Here are some useful latex shortcuts for our use:)
$$`
\newcommand{\tup}[1]{\left\langle #1 \right\rangle}
\newcommand{\abs}[1]{\left| #1 \right|}
`

## Definitions
$$`
H = \set{ \set{ \tup{x, y}, \tup{x + 1, y} } \mid \substack{ x \in 0..8 \\ y \in 0..9 } } \\
V = \set{ \set{ \tup{x, y}, \tup{x, y + 1} } \mid \substack{ x \in 0..9 \\ y \in 0..8 } } \\
D \subseteq H \cup V
`

## Assumptions

Assume $`D` is a cover of our $10 \times 10$ board:

($`\in^2` is the relation $`a \in^2 c \iff \exists b \in c, a \in b`)

$$`
\begin{align}
& \forall d_1, d_2 \in D.~ d_1 \cap d_2 = \varnothing \\
& \set{p \mid p \in^2 D} = 0..9 \times 0..9
\end{align}
`

And assume, by contradiction, $`\abs{D \cap H} = \abs{D \cap V}`

