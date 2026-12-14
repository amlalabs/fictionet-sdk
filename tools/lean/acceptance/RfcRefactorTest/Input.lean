namespace RfcRefactorTest

def oldRule : Option Nat → Nat
  | some 0 => 3
  | some n => n
  | none => 1

end RfcRefactorTest
