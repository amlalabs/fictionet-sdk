import StackProofs.Top.Glue.PollLiveEgress
import StackProofs.Top.Glue.PollTransportRows

/-! Transport-independent idle-lower frame extraction and exact-to-row-agreement
replay helpers shared by TCP and UDP turn steps after `LowerCall.idle`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackDriven.Prepare (chainPrepare)
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "rowOps" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- Extract the turn, clock, device, and quiet network prepare equations from a
`LowerCall.idle` step between two `RelatedByRows` points. -/
theorem idle_lower_prepare_receipts {before ready : Point}
    (beforeRelated : RelatedByRows rowOps before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (readyRelated : RelatedByRows rowOps ready.concrete.ifaceState ready.concrete.sockets
      ready.control ready.joined)
    (lower : LowerCall driver now Tcp Udp before .Nothing none ready) :
    ready.concrete.ifaceState.stack.turn = before.concrete.ifaceState.stack.turn ∧
    ready.concrete.ifaceState.stack.last_now = before.concrete.ifaceState.stack.last_now ∧
    ready.concrete.dev = before.concrete.dev ∧
    chainPrepare R MB (joinedView before.concrete.ifaceState before.concrete.sockets before.control).lower
      ready.concrete.ifaceState.stack.last_now =
      ok (none, ⟨ready.concrete.ifaceState.stack.link, ready.concrete.ifaceState.stack.ip,
        ready.control.networkPending⟩) := by
  have clock := lower.idle_keeps_last_now
  cases lower with
  | idle _ prepared upper _ device =>
    have projected := congrArg (fun joined : Layers => joined.lower) beforeRelated.2
    have beforeLower : before.joined.lower =
        (joinedView before.concrete.ifaceState before.concrete.sockets before.control).lower := projected
    have readyLower : ready.joined.lower = ⟨ready.concrete.ifaceState.stack.link,
        ready.concrete.ifaceState.stack.ip, ready.control.networkPending⟩ :=
      congrArg (fun joined : Layers => joined.lower) readyRelated.2
    have beforeTurn : before.joined.upper.turn = before.concrete.ifaceState.stack.turn :=
      congrArg (fun joined : Layers => joined.upper.turn) beforeRelated.2
    have readyTurn : ready.joined.upper.turn = ready.concrete.ifaceState.stack.turn :=
      congrArg (fun joined : Layers => joined.upper.turn) readyRelated.2
    have turn := readyTurn.symm.trans ((congrArg (fun pair => pair.turn) upper).trans beforeTurn)
    rw [beforeLower, readyLower, ← clock] at prepared
    exact ⟨turn, clock, device, prepared⟩

/-- Replay an exact-projection `TurnStepJoined` onto the actual joined TCP row
table carried by `beforeRelated`. -/
theorem replay_turn_step_from_exact
    {before : Point} {out : State} {control : Control} {joined : Layers}
    {went : iface.Went} {frames : List (FrameOp D)}
    (rowsLaw : RowsLawful rowOps)
    (beforeRelated : RelatedByRows rowOps before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (step : TurnStepJoined driver tcp udp now before.concrete.ifaceState before.concrete.dev
      before.concrete.sockets before.control
      (joinedView before.concrete.ifaceState before.concrete.sockets before.control)
      went frames out.ifaceState out.dev out.sockets control joined) :
    ∃ joined',
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went frames
        out.ifaceState out.dev out.sockets control joined' := by
  obtain ⟨written, replayed, _⟩ := step.replayRows rowsLaw beforeRelated.1
  have same : withTcpRows (joinedView before.concrete.ifaceState before.concrete.sockets before.control)
      before.joined.upper.first.rows = before.joined := beforeRelated.2.symm
  rw [same] at replayed
  exact ⟨withTcpRows joined written, replayed⟩

#print axioms idle_lower_prepare_receipts
#print axioms replay_turn_step_from_exact

end StackGlue.Poll
