import StackProofs.Top.Accept.DatagramsLeft4
import StackProofs.Top.Accept.DatagramsLeft6

/-! # The datagrams that a stack at rest still has -/

open Aeneas.Std fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program} {r : Records}
  {clock : Int}

/-- The oldest datagram of a slot waits for the next hop of its path, or for its source. -/
theorem datagrams_at_rest (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock)) :
    ∀ slot x others, waiting r slot = x :: others →
      (∃ from_, GoesFrom s r state.ifaceState.cx.addressing x.2 from_ ∧ WaitsForHop s r (msOf clock)
          (pathOf (RfcFormIpReading.ipAddrOf from_) (RfcFormIpReading.ipAddrOf x.2.to_.remote.address) 0)) ∨
        Tentative s r state.ifaceState.cx.addressing x.2.source ∨
        (isV6 x.2.source = true ∧ Unspecified x.2.source ∧ (heldBy state.ifaceState.cx.addressing true) ≠ [] ∧
          ∀ c ∈ heldBy state.ifaceState.cx.addressing true, NotHeld s r (FictionetSpec.Ip.natBytes 16 c.1)) ∨
        WaitsByAnyIp s r (msOf clock) x.2 := by
  intro slot x others head
  cases family : isV6 x.2.source with
  | true => exact (datagrams_left6 stood rest head family).imp_right .inl
  | false => exact (datagrams_left4 stood rest head family).imp_right (.inr ∘ .inr)

#print axioms datagrams_at_rest

end StackAccept
