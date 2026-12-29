import StackProofs.Top.Glue.PollEgressIpOwesFirstSend
import StackProofs.Top.Glue.PollNetTraceIpStill

/-! # What a transport asks of IP leaves the messages IP owes -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open StackEffect (StackIp)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {rest : List StackBoundary.Frame} {before after : StackIp im}

theorem IpOwesFirst.asked {tick : U64} {calls : List (IpCallAt im)} (first : IpOwesFirst rest before)
    (ran : IpCallsRan calls before after) (asks : ∀ call ∈ calls, call.Asks tick) : IpOwesFirst rest after := by
  induction ran with
  | none => exact first
  | @call op now ip middle _ calls one _ ih =>
    refine ih ?_ fun call here => asks call (List.mem_cons_of_mem _ here)
    obtain ⟨-, kind⟩ := asks _ (List.mem_cons_self ..)
    cases one with
    | header run => exact ip_header_keeps_ip run ▸ first
    | want run => exact first.want run
    | wrap run => exact first.wrap run
    | _ => exact kind.elim

#print axioms IpOwesFirst.asked

end StackGlue.Poll
