import StackProofs.Top.Glue.PollEntryPrefixPullRuns
import UdpLayer.Inv.Sim

/-! # Every native read of `UdpSockets.pull_all`

`UdpPullAllReads` lists the pulls of one drain in native order, each with its
answer and the state it left, and ends with the read that found nothing. Its
stop rule is the native one: with one row the drain ends at the first
`Nothing`, and with several at the first `Nothing` that leaves `turn` where it
was. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpState" => fictionet_layer_udp.Udp UM U P Rows Addr

/-- The pulls of a drain from `u` to `out` before its last one, with the state
each left. `last` is the read that answered `Nothing`. `single` is whether the
table has one row. -/
inductive UdpPullAllReads (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr) (now : U64)
    (single : Bool) : UdpState → List (layer.Pulled Ab × UdpState) → UdpState → Prop
  | last {u out : UdpState} (read : (udpLayerTakes mem).pull u now = ok (.Nothing, out))
      (stop : single = true ∨ out.turn = u.turn) : UdpPullAllReads mem now single u [] out
  | step {u mid out : UdpState} {p : layer.Pulled Ab} {reads : List (layer.Pulled Ab × UdpState)}
      (read : (udpLayerTakes mem).pull u now = ok (p, mid))
      (more : p ≠ .Nothing ∨ (single = false ∧ mid.turn ≠ u.turn))
      (rest : UdpPullAllReads mem now single mid reads out) :
      UdpPullAllReads mem now single u ((p, mid) :: reads) out

/-- The reports of a list of answers, in order. -/
def udpPullReports (answers : List (layer.Pulled Ab)) : List Ab :=
  answers.filterMap fun p => match p with | .Up report => some report | _ => none

end StackGlue.Poll
