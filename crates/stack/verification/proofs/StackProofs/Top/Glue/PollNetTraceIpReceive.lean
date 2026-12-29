import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollNetTraceIpOp
import StackProofs.Effect.Stack.DrainLinkUpLoop
import StackProofs.Effect.Tx.LinkIpChain

/-! # The calls of IP that an arrival and a pull of Link make

Each definition follows the native function of its name, branch by branch, and lists the calls
of IP in the order they run. The upper layer's answers are those of its own native calls. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip
open StackEffect (linkPull takeResolutionFailure)
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {U : Type} (up : Upper U)

local notation "StackIp" => StackEffect.StackIp im
local notation "Calls" => List (IpCallAt im)

/-- `error_taken`: IP learns a path only when a transport took the error as its own. -/
def errorTakenCalls (ip : StackIp) (u : U) (now : U64) : Result Calls := do
  let (lesson, _) ← up.too_big_taken u
  match lesson with
  | none => ok []
  | some lesson =>
    let after ← Ip.path_too_big (ipMem im) ip now lesson
    ok [⟨.pathTooBig lesson, now, ip, after⟩]

/-- `deliver_ip_held`: the release, which answers a refusal, then the lesson. -/
def heldCalls (ip : StackIp) (u : U) (now : U64) : Result Calls := do
  let record ← (ipTakes im).held ip
  let (u, why) ← match record with
    | none => ok (u, none)
    | some record => do
      let (why, u) ← up.arrive u now record
      let back ← match why with
        | none => ok none
        | some why => do
          let back ← (ipTakes im).held_refused ip why
          ok (some back)
      ok (u, back)
  let after ← (ipTakes im).HoldsInst.release ip now why
  let lesson ← errorTakenCalls up after u now
  ok (⟨.release why, now, ip, after⟩ :: lesson)

/-- `deliver_ip_packet`: the arrival, then what its answer asks. A refusal comes before the
lesson of an error. The upper layer's answers are those it gives after it was told of a route that ends. -/
def packetCalls (ip : StackIp) (u : U) (now : U64) (packet : fictionet_interface_packets.ToIp (Slice U8)) :
    Result Calls := do
  let ends ← Ip.route_ends (ipMem im) ip now
  let u ← if ends then up.unblocked u else ok u
  let (answer, arrived) ← (ipTakes im).arrive ip now packet
  let first : IpCallAt im := ⟨.arrive packet answer, now, ip, arrived⟩
  match answer with
  | .Done => ok [first]
  | .Refused _ => ok [first]
  | .Held => do
    let held ← heldCalls up arrived u now
    ok (first :: held)
  | .Up handed => do
    let error ← is_error handed
    let (why, u) ← up.arrive u now handed
    let answered ← answer_ip_refusal im.mem arrived now why
    let refused : Calls := match why with
      | none => []
      | some why => [⟨.refused why, now, arrived, answered⟩]
    let lesson ← if error then errorTakenCalls up answered u now else ok []
    ok (first :: (refused ++ lesson))

/-- `Stack.deliver_frame`: IP sees the packet Link hands up, or is told that Link took the
frame itself. -/
def frameCalls (s : stackOn! lm im) (u : U) (frame : Slice U8) : Result Calls := do
  let (answer, _) ← lm.takes.arrive s.link s.last_now { bytes := frame }
  match answer with
  | .Up packet => packetCalls up s.ip u s.last_now packet
  | .Done => do
    let after ← (ipTakes im).LayerInst.unblocked s.ip
    ok [⟨.unblocked, s.last_now, s.ip, after⟩]
  | .Held => ok []
  | .Refused _ => ok []

/-- `Stack.drain_link_up`: for each notice of Link its arrival at IP, and then the read of the
next hop that failed, which is made also when none did. -/
inductive DrainCalls (now : U64) : lm.State → StackIp → U → Calls → Prop
  | stop {link last : lm.State} {ip : StackIp} {u : U} (pull : linkPull link now = ok (.Nothing, last)) :
      DrainCalls now link ip u []
  | taken {link next : lm.State} {ip : StackIp} {u told : U} {rest : Calls}
      (pull : linkPull link now = ok (.Taken, next)) (heard : up.unblocked u = ok told)
      (then_ : DrainCalls now next ip told rest) : DrainCalls now link ip u rest
  | notice {link next : lm.State} {ip arrived after : StackIp} {u failed told : U} {rest : Calls}
      {record : fictionet_interface_packets.ToIp (Slice U8)} {hop : Option U128}
      (pull : linkPull link now = ok (.Up record, next))
      (arrive : (ipTakes im).arrive ip now record = ok (.Done, arrived))
      (read : (ipTakes im).LayerInst.take_failed_v6 arrived = ok (hop, after))
      (hears : (match (generalizing := false) hop with
        | none => ok u
        | some hop => up.failed_v6 u now hop) = ok failed)
      (heard : up.unblocked failed = ok told) (then_ : DrainCalls now next after told rest) :
      DrainCalls now link ip u
        (⟨.arrive record .Done, now, ip, arrived⟩ :: ⟨.takeFailed6 hop, now, arrived, after⟩ :: rest)

/-- `Stack.pull`: the drain, when Link owes a notice or its time has come. -/
def PullCalls (s : stackOn! lm im) (u : U) (calls : Calls) : Prop :=
  if (s.link.owed_up_len > 0#usize) || (s.last_now >= s.link_due) then DrainCalls up s.last_now s.link s.ip u calls
  else calls = []

end StackGlue.Poll
