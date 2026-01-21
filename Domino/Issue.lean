import Mathlib.Tactic

inductive Truth
| Yes
| No
deriving Repr

def truth : Truth → Prop
| Truth.Yes => True
| Truth.No => False

instance : DecidablePred truth
| Truth.Yes => instDecidableTrue
| Truth.No => instDecidableFalse

#eval Finset.filter truth {Truth.Yes}
