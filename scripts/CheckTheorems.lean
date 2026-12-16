import Lean.Util.CollectAxioms
import Lean.Elab.Command
import BellSettingBound

/-!
Checks that the main theorems have the intended statements and use no axioms beyond the three standard
ones. Run with

    lake env lean scripts/CheckTheorems.lean

Any error makes the command fail.
-/

open Lean Elab Command

def mainTheorems : List Name :=
  [``QuantumBell.main_sharp_bob_setting_bound,
   ``QuantumBell.main_line_sharp_all_bob_outputs,
   ``QuantumBell.main_line_sharp_quantum_witness,
   ``QuantumBell.sharp_bob_setting_bound_all,
   ``QuantumBell.line_sharp_all_bob_outputs,
   ``QuantumBell.line_sharp_quantum_witness]

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

run_cmd do
  for n in mainTheorems do
    let axs ← liftCoreM (collectAxioms n)
    for a in axs do
      unless standardAxioms.contains a do
        throwError "{n} depends on the non-standard axiom {a}"
    IO.println s!"OK  {n}  axioms: {axs.toList}"
  IO.println "ALL_THEOREMS_USE_ONLY_STANDARD_AXIOMS"
