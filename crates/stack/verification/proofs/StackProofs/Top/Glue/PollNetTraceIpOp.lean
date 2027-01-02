import StackProofs.Top.Glue.PollNativeIpOp
import RfcFormIpReading

/-! # A list of native calls of IP, one after the other

Listed is every call of a function that may write IP, also when it wrote nothing: an empty
`take_failed_v6`, an idle `lower_progress`. A read of IP that cannot write it (`held`,
`held_refused`, `wake`, `header_for`) is none. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

/-- Each call ran as it is named, and each starts from the very IP the one before it left. -/
inductive IpCallsRan : List (IpCallAt im) → StackEffect.StackIp im → StackEffect.StackIp im → Prop
  | none (ip : StackEffect.StackIp im) : IpCallsRan [] ip ip
  | call {op : IpOp} {now : U64} {ip middle after : StackEffect.StackIp im} {rest : List (IpCallAt im)}
      (ran : IpNativeCall op now ip middle) (then_ : IpCallsRan rest middle after) :
      IpCallsRan (⟨op, now, ip, middle⟩ :: rest) ip after

theorem IpCallsRan.one {op : IpOp} {now : U64} {ip after : StackEffect.StackIp im}
    (ran : IpNativeCall op now ip after) : IpCallsRan [⟨op, now, ip, after⟩] ip after := .call ran (.none _)

theorem IpCallsRan.trans {a b : List (IpCallAt im)} {ip middle after : StackEffect.StackIp im}
    (first : IpCallsRan a ip middle) (then_ : IpCallsRan b middle after) : IpCallsRan (a ++ b) ip after := by
  induction first with
  | none => exact then_
  | call ran _ ih => exact .call ran (ih then_)

theorem IpCallsRan.split {a b : List (IpCallAt im)} {ip after : StackEffect.StackIp im} (ran : IpCallsRan (a ++ b) ip after) :
    ∃ middle, IpCallsRan a ip middle ∧ IpCallsRan b middle after := by
  induction a generalizing ip with
  | nil => exact ⟨ip, .none _, ran⟩
  | cons _ _ ih =>
    cases ran with
    | call one rest => exact have ⟨middle, first, second⟩ := ih rest; ⟨middle, .call one first, second⟩

/-- The calls that ask nothing of IP and send nothing. -/
def IpOp.plain : IpOp → Prop
  | .refused _ | .release _ | .header .. | .want _ | .prepare _ | .unsent _ | .deferredFor _ | .takeFailed6 _
  | .lowerProgress | .unblocked | .settles | .clocks | .pathTooBig _ | .pathMtuClock | .acquiring _ | .configure .. => True
  | _ => False

/-- The owed messages the calls sent: for each `emit` the message its ring offered, as written,
with IP's clock after it. No other call sends one. -/
def ipCallsSent (calls : List (IpCallAt im)) : List (Nat × StackBoundary.Frame) :=
  calls.filterMap fun call => match call.op, (Host.front (ipMem im) call.before.host).match with
    | .emit _ written, .ok (some found) => some (call.after.host.now.val,
        ⟨RfcFormIpReading.ipAddrOf found.requested.next_hop, RfcFormIpReading.ipWire written.val, found.requested.tos.val⟩)
    | _, _ => none

theorem ipCallsSent_append (a b : List (IpCallAt im)) : ipCallsSent (a ++ b) = ipCallsSent a ++ ipCallsSent b :=
  List.filterMap_append

end StackGlue.Poll
