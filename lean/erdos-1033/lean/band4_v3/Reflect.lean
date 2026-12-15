module
public import Std
public meta import Lean.Elab.Tactic.Basic

/- The tactic supplies reflexivity, with the usual kernel check. Checking
   the declaration still requires the ordinary kernel to reduce the Boolean
   on the left to `true`. This avoids asking the elaborator to do it first. -/
public meta section
elab "band4_oct_bool" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``Bool.true))
  Lean.Elab.Tactic.replaceMainGoal []
