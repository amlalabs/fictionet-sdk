import LayerJoin.ChainIdle
import StackProofs.Top.Glue.PollEgressUdpLive
import StackProofs.Top.Glue.PollLowerIdle
import StackProofs.Top.Glue.PollEntryLive
import StackProofs.Top.Glue.PollEntryLiveSocket

/-! Run the scheduler's clock write and UDP report drain on the exact
socket state, including a selection carried from an earlier poll. -/

open Aeneas Aeneas.Std Result fictionet_stack
open Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "UdpSockets" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "TcpState" => fictionet_layer_tcp.Tcp TM B G C O
local notation "TcpRows" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "UdpRows" => udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst
private abbrev socketsReady (state : State) : Prop :=
  PrefixSockets tcp udp state.ifaceState.stack.last_now state.sockets

local notation "Ready" => (socketsReady (tcp := tcp) (udp := udp))
local notation "Live" => LiveEgressPoint tcp (Ready)

/-- The entry replay establishes the socket facts before egress starts. -/
theorem egress_socket_replay_of_prefix_live {layers : Layers → Prop} {point : Point}
    (entry : PrefixLive tcp udp layers point.concrete.ifaceState point.concrete.sockets
      point.control point.joined) : Live point :=
  ⟨entry.related.byRows, ⟨entry.cache, entry.udpCount, entry.udpNoNamed⟩⟩

/-- A lower step can update the interface and device while keeping the
socket table and its clock-dependent scheduling facts. -/
theorem egress_lower_step_keeps_socket_ready {state : State} {stack : Stack R MB}
    {deviceOut : D} {answer : iface.Went}
    (ready : Ready state)
    (step : iface.egress.InterfaceOf.lower_step driver state.ifaceState.stack now state.dev =
      ok (answer, stack, deviceOut)) :
    Ready { state with ifaceState := { state.ifaceState with stack }, dev := deviceOut } := by
  have clock := (lower_step_keeps_last_now driver now step).1
  exact ⟨fun tick after legal => ready.cache tick (clock ▸ after) legal, ready.ready⟩

/-- The round's TCP socket clock write changes neither the joined host
nor the cached wake's validity. -/
theorem egress_set_tcp_socket_now {point : Point} (live : Live point) :
    Live { point with concrete := { point.concrete with sockets := { point.concrete.sockets with
      tcp := { point.concrete.sockets.tcp with now := point.concrete.ifaceState.stack.last_now } } } } :=
  ⟨live.1, ⟨live.2.cache, live.2.ready⟩⟩

private theorem udp_pull_keeps_ready {state : State} {next : UdpSockets}
    (rows : RowsLawful UdpRows) (ready : Ready state)
    (pull : sockets.udp.UdpSockets.pull_all udp state.sockets.udp
      state.ifaceState.stack.last_now = ok next) :
    Ready { state with sockets := { state.sockets with udp := next } } :=
  ⟨ready.cache, ready.ready.pull_all_ready rows pull⟩

/-- An addressed drain supplies the exact TCP/UDP writeback and the
scheduler's live socket facts, for every incoming UDP selection. -/
theorem egress_udp_pull_all_with_idle_lower {Q A : Type} {tcpApi : Api TcpState Q A}
    {point : Point} {next : UdpSockets}
    (rows : RowsLawful UdpRows) (live : Live point)
    (pull : sockets.udp.UdpSockets.pull_all udp point.concrete.sockets.udp
      point.concrete.ifaceState.stack.last_now = ok next) :
    ∃ control joined,
      PollReach tcp udp (chainIdleApi (StackDriven.Prepare.networkTakes R MB) (pollUdpCallsApi udp tcpApi))
        point.joined joined ∧
      Live ⟨{ point.concrete with sockets := { point.concrete.sockets with udp := next } }, control, joined⟩ := by
  obtain ⟨reached, related⟩ := egress_udp_pull_all_reaches_addressed (tcpApi := tcpApi) live.1 pull
  exact ⟨_, _, reached.withIdleLower, related, udp_pull_keeps_ready rows live.2 pull⟩

/-- Moving the addressed drain before an idle lower prepare preserves both
exact native points and their live socket facts. -/
theorem egress_udp_pull_after_idle_with_idle_lower {Q A : Type} {tcpApi : Api TcpState Q A}
    {pre post : Point} {next : UdpSockets}
    (rows : RowsLawful UdpRows)
    (idle : LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst pre .Nothing none post)
    (socketsEq : post.concrete.sockets = pre.concrete.sockets)
    (preLive : Live pre) (postLive : Live post)
    (pull : sockets.udp.UdpSockets.pull_all udp post.concrete.sockets.udp
      post.concrete.ifaceState.stack.last_now = ok next) :
    ∃ pre' post',
      PollReach tcp udp (chainIdleApi (StackDriven.Prepare.networkTakes R MB) (pollUdpCallsApi udp tcpApi))
        pre.joined pre'.joined ∧
      LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst pre' .Nothing none post' ∧
      pre'.concrete = { pre.concrete with sockets := { pre.concrete.sockets with udp := next } } ∧
      post'.concrete = { post.concrete with sockets := { post.concrete.sockets with udp := next } } ∧
      post'.concrete.sockets = pre'.concrete.sockets ∧ Live pre' ∧ Live post' := by
  obtain ⟨pre', post', reached, idle', preEq, postEq, same, preRelated, postRelated⟩ :=
    egress_udp_pull_after_idle_addressed (tcpApi := tcpApi) idle socketsEq preLive.1 postLive.1 pull
  have prePull := pull
  rw [socketsEq, idle.idle_keeps_last_now] at prePull
  exact ⟨pre', post', reached.withIdleLower, idle', preEq, postEq, same,
    ⟨preRelated, preEq.symm ▸ udp_pull_keeps_ready rows preLive.2 prePull⟩,
    ⟨postRelated, postEq.symm ▸ udp_pull_keeps_ready rows postLive.2 pull⟩⟩

local notation "ApiWithIdle" api => chainIdleApi (StackDriven.Prepare.networkTakes R MB) (pollUdpCallsApi udp api)

/-- Assemble the scheduler history from its lower and active transport
receipts. The clock write, addressed UDP drains and quiet round follow
from the native egress socket state. -/
theorem egressHistorySpec_of_socket_replay {Q A : Type} {tcpApi : Api TcpState Q A}
    {initial : Layers} {isIp udpEmpty tcpIdle : Bool}
    (rows : RowsLawful UdpRows)
    (lower : ∀ (point : Point) (answer : iface.Went) (stack : Stack R MB) (dev : D),
      Live point →
      iface.egress.InterfaceOf.lower_step driver point.concrete.ifaceState.stack now
        point.concrete.dev = ok (answer, stack, dev) →
      ∃ control joined output,
        let concrete := { point.concrete with ifaceState := { point.concrete.ifaceState with stack }, dev }
        let next : Point := ⟨concrete, control, joined⟩
        LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
          udp.fictionet_layer_udpmemoryMemoryInst point answer output next ∧
        RelatedByRows TcpRows next.concrete.ifaceState next.concrete.sockets next.control next.joined)
    (turn : ∀ {dev0 : D} {ready after : State} {due waits changed marked : Bool} {went : iface.Went},
      EgressCursor driver now tcp udp (ApiWithIdle tcpApi) initial (Live) dev0 ready →
      EgressEligibility tcp udp ready udpEmpty tcpIdle due waits →
      (due || waits) = true →
      iface.egress.InterfaceOf.turn isIp driver tcp udp ready.ifaceState now ready.dev ready.sockets
        (due, waits) changed = ok (went, after.ifaceState, after.dev, after.sockets, marked) →
      TurnHistoryOutcome driver now tcp udp (ApiWithIdle tcpApi) initial (Live) dev0 went after) :
    EgressHistorySpec driver now tcp udp isIp udpEmpty tcpIdle (ApiWithIdle tcpApi) initial (Live) where
  lowerStep point answer stack dev live step := by
    obtain ⟨control, joined, output, call, kept⟩ := lower point answer stack dev live step
    exact ⟨control, joined, output, call, kept, egress_lower_step_keeps_socket_ready live.2 step⟩
  setTcpNow := fun _ => egress_set_tcp_socket_now
  udpPullAll := fun _ _ => egress_udp_pull_all_with_idle_lower rows
  udpPullAfterIdle := fun _ _ _ => egress_udp_pull_after_idle_with_idle_lower rows
  quietRound := fun cursor _ _ => egress_idle_cursor_exact cursor
  turn := turn

#print axioms egress_socket_replay_of_prefix_live
#print axioms egress_lower_step_keeps_socket_ready
#print axioms egress_set_tcp_socket_now
#print axioms egress_udp_pull_all_with_idle_lower
#print axioms egress_udp_pull_after_idle_with_idle_lower
#print axioms egressHistorySpec_of_socket_replay

end StackGlue.Poll
