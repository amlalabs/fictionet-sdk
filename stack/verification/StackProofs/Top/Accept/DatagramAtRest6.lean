import StackProofs.Top.Accept.DatagramAtRest

/-! # The IPv6 path of the oldest datagram at rest -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll StackAcceptJoin

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p}
  {g : Program} {r : Records} {t : U64} {slot : Usize} {x : Nat × Datagram} {others : List (Nat × Datagram)}

/-- The reason for the IPv6 deferral still holds at rest. -/
theorem StandsWith.datagram_delays6 (stands : StandsWith o s n state m g r)
    (paths : WaitsStand (DatagramsWait p) state.ifaceState.stack state.sockets) (rest : AtRest state t.val)
    (link : LinkStand state m) (small : t.val < U64.max) (waits : waiting r slot = x :: others) :
    DatagramDelays6 state.ifaceState.stack t x.2.source x.2.to_.remote.address := by
  have reached := stands.reached
  obtain ⟨_, routes⟩ := rest.lower_waits reached stands.table.ready link small
  intro source destination from_ to_ named
  exact ((stands.datagram_path_waits paths rest waits).six source destination from_ to_ named).at_rest
    reached.lower.ready rest.clock routes

#print axioms StandsWith.datagram_delays6

end StackAccept
