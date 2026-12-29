import StackProofs.Acceptance.OnMemory
import CallTime
import StackProofs.Effect.Tx.Memory
import StackProofs.Top.Glue.PollEgressPhase
import StackProofs.Top.Glue.PollReach

/-! Replay the two steps of poll's own schedule: the transport selected before a joined prepare,
and the end of the reassemblies past their deadline when the device is full. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Layers" => Joined lm R MB TM UM B G C O U P Rows Addr

/-- A transport selection changes the scheduling control alone. -/
def chooseTransport (s : Layers) (turn : layer.Turn) : Layers :=
  { s with upper := { s.upper with turn } }

/-- Use the same selected transport in the proof's concrete view. -/
def EgressState.chooseTransport (s : EgressState lm R MB D TM UM TE UE B G C O U P Rows Addr)
    (turn : layer.Turn) : EgressState lm R MB D TM UM TE UE B G C O U P Rows Addr :=
  { s with ifaceState := { s.ifaceState with stack := { s.ifaceState.stack with turn } } }

/-- The selected point keeps the two views related, including the actual TCP row table. -/
def EgressPoint.chooseTransport (p : EgressPoint lm R MB D TM UM TE UE B G C O U P Rows Addr)
    (turn : layer.Turn) : EgressPoint lm R MB D TM UM TE UE B G C O U P Rows Addr :=
  { p with concrete := p.concrete.chooseTransport turn, joined := StackGlue.Poll.chooseTransport p.joined turn }

/-- The joined layers with IP's part replaced. -/
def joinedWithIp (s : Layers) (ip : StackEffect.StackIp R MB) : Layers :=
  { s with lower := { s.lower with upper := ip } }

/-- The point with IP's part replaced in both views. -/
def EgressPoint.withIp (p : EgressPoint lm R MB D TM UM TE UE B G C O U P Rows Addr)
    (ip : StackEffect.StackIp R MB) : EgressPoint lm R MB D TM UM TE UE B G C O U P Rows Addr :=
  { p with concrete := p.concrete.withIp ip, joined := joinedWithIp p.joined ip }

theorem RelatedByRows.withIp
    {p : EgressPoint lm R MB D TM UM TE UE B G C O U P Rows Addr}
    {rowOps : layer.Rows C (fictionet_layer_tcp.conn.Conn B G)}
    (related : RelatedByRows rowOps p.concrete.ifaceState p.concrete.sockets p.control p.joined)
    (ip : StackEffect.StackIp R MB) :
    RelatedByRows rowOps (p.withIp ip).concrete.ifaceState
      (p.withIp ip).concrete.sockets (p.withIp ip).control (p.withIp ip).joined :=
  ⟨related.1, congrArg (fun point => joinedWithIp point ip) related.2⟩

/-- What poll itself asks of the joined layers between two layer calls. -/
inductive PollScheduleCall where
  /-- The transport whose turn it is. -/
  | turn (turn : layer.Turn)
  /-- The end of the reassemblies past their deadline at `tick`. -/
  | expire (tick : U64)

end StackGlue.Poll
