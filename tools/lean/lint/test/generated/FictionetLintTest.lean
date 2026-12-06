-- A stand-in for the Aeneas translation of a crate, for the lint's tests.
set_option maxHeartbeats 1000000

namespace FictionetLintTest

structure Pair where
  left : Nat
  right : Nat

def double (n : Nat) : Nat := n + n

def count_loop (n : Nat) : Nat := n

def far : Nat := 7

end FictionetLintTest
