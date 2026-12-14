import RfcAcceptanceCore
import RfcRefactorTest.Input

namespace RfcRefactorTest

open Lean Elab Command RfcAcceptance

def movedRule : Option Nat → Nat
  | some 0 => 3
  | some n => n
  | none => 1

def changedRule : Option Nat → Nat
  | some 0 => 4
  | some n => n
  | none => 1

elab "#check_refactor_fixture" : command => do
  let env ← getEnv
  let hashRule := fun rule =>
    (meaning env rule).foldl (fun h e => mixHash h (unfoldMatchAux env e).hash) 7
  unless meaningHash env ``oldRule != meaningHash env ``movedRule do
    throwError "the test did not exercise a generated matcher rename"
  unless hashRule ``oldRule == hashRule ``movedRule do
    throwError "moving a matching definition changed its normalized hash"
  unless hashRule ``oldRule != hashRule ``changedRule do
    throwError "a changed written match result retained its normalized hash"

#check_refactor_fixture

end RfcRefactorTest
