import StackProofs.Top.Glue.PollTransportChoice
import LayerJoin.ChainIdle
import StackProofs.Top.Glue.PollEgressUdpLive
import StackProofs.Top.Glue.PollLowerIdle
import StackProofs.Top.Glue.PollEntryLive
import StackProofs.Top.Glue.PollEntryLiveSocket
import StackProofs.Top.Glue.PollTextWaits
import StackProofs.Top.Glue.PollTransportIdleSpec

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
/-- The selected TCP host API with the UDP report and joined scheduler calls. -/
abbrev pollSocketReplayApi
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {Q A : Type} (tcpApi : Api TcpState Q A) :=
  chainScheduleApi (StackDriven.Prepare.networkTakes R MB)
    (StackDriven.Prepare.transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst).LayerInst (pollUdpCallsApi udp tcpApi)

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

/-- Either way the scheduler skips TCP, the pair's earlier TCP prepare can
produce no offer and can change only the observationally equal row table. -/
theorem egress_skipped_tcp_prepare {point : Point} {udpEmpty tcpIdle waits : Bool}
    (rows : RowsLawful TcpRows) (live : Live point)
    (legal : point.concrete.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (skipped : tcpIdle = true →
      point.concrete.ifaceState.stack.last_now < point.concrete.sockets.tcp.due_at)
    (eligible : EgressEligibility tcp udp point.concrete udpEmpty tcpIdle false waits) :
    ∃ written,
      (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare point.joined.upper.first
        point.concrete.ifaceState.stack.last_now =
        ok (none, { point.concrete.sockets.tcp.host with rows := written }) ∧
      RowsAgree TcpRows point.concrete.sockets.tcp.host.rows written := by
  have early : point.concrete.ifaceState.stack.last_now < point.concrete.sockets.tcp.due_at := by
    cases tcpIdle with
    | true => exact skipped rfl
    | false =>
      have due := eligible.tcpDue
      simpa only [Bool.false_eq_true, ↓reduceIte, sockets.tcp.TcpSockets.egress_due,
        ok.injEq, decide_eq_false_iff_not, not_le] using due
  rcases live.2.cache _ (Nat.le_refl _) legal with due | ⟨_, reservation, _, reason⟩
  · exact (not_lt_of_ge due early).elim
  have host : point.joined.upper.first =
      { point.concrete.sockets.tcp.host with rows := point.joined.upper.first.rows } :=
    congrArg (fun state : Layers => state.upper.first) live.1.2
  rw [host]
  exact tcp_quiet_reason_prepare_none_related _ rows live.1.1 reservation reason

private theorem udp_pull_keeps_ready {state : State} {next : UdpSockets}
    (rows : RowsLawful UdpRows) (ready : Ready state)
    {handed : Bool} (pull : sockets.udp.UdpSockets.pull_all udp state.sockets.udp
      state.ifaceState.stack.last_now = ok (handed, next)) :
    Ready { state with sockets := { state.sockets with udp := next } } :=
  ⟨ready.cache, ready.ready.pull_all_ready rows pull⟩

/-- An addressed drain supplies the exact TCP/UDP writeback and the
scheduler's live socket facts, for every incoming UDP selection. -/
theorem egress_udp_pull_all_with_idle_lower {Q A : Type} {tcpApi : Api TcpState Q A}
    {point : Point} {next : UdpSockets}
    (rows : RowsLawful UdpRows) (live : Live point)
    {handed : Bool} (pull : sockets.udp.UdpSockets.pull_all udp point.concrete.sockets.udp
      point.concrete.ifaceState.stack.last_now = ok (handed, next)) :
    ∃ control joined,
      PollReach tcp udp (pollSocketReplayApi tcp udp tcpApi)
        point.joined joined ∧
      Live ⟨{ point.concrete with sockets := { point.concrete.sockets with udp := next } }, control, joined⟩ := by
  obtain ⟨reached, related⟩ := egress_udp_pull_all_reaches_addressed (tcpApi := tcpApi) live.1 pull
  exact ⟨_, _, reached.withScheduleCalls, related, udp_pull_keeps_ready rows live.2 pull⟩

/-- Moving the addressed drain before an idle lower prepare preserves both
exact native points and their live socket facts. -/
theorem egress_udp_pull_after_idle_with_idle_lower {Q A : Type} {tcpApi : Api TcpState Q A}
    {pre post : Point} {next : UdpSockets}
    (rows : RowsLawful UdpRows)
    (idle : LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst pre .Nothing none post)
    (socketsEq : post.concrete.sockets = pre.concrete.sockets)
    (preLive : Live pre) (postLive : Live post)
    {handed : Bool} (pull : sockets.udp.UdpSockets.pull_all udp post.concrete.sockets.udp
      post.concrete.ifaceState.stack.last_now = ok (handed, next)) :
    ∃ pre' post',
      PollReach tcp udp (pollSocketReplayApi tcp udp tcpApi)
        pre.joined pre'.joined ∧
      LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst pre' .Nothing none post' ∧
      pre'.concrete = { pre.concrete with sockets := { pre.concrete.sockets with udp := next } } ∧
      post'.concrete = { post.concrete with sockets := { post.concrete.sockets with udp := next } } ∧
      post'.concrete.sockets = pre'.concrete.sockets ∧ Live pre' ∧ Live post' := by
  obtain ⟨pre', post', reached, idle', preEq, postEq, same, preRelated, postRelated, _, _⟩ :=
    egress_udp_pull_after_idle_addressed (tcpApi := tcpApi) idle socketsEq preLive.1 postLive.1 pull
  have prePull := pull
  rw [socketsEq, idle.idle_keeps_last_now] at prePull
  exact ⟨pre', post', reached.withScheduleCalls, idle', preEq, postEq, same,
    ⟨preRelated, preEq.symm ▸ udp_pull_keeps_ready rows preLive.2 prePull⟩,
    ⟨postRelated, postEq.symm ▸ udp_pull_keeps_ready rows postLive.2 pull⟩⟩

/-- Assemble the same native scheduler history in an API with additional addressed calls. -/
theorem egressHistorySpec_of_lifted_socket_replay {Q A Q' A' : Type}
    {tcpApi : Api TcpState Q A} {api : Api Layers Q' A'}
    {initial : Layers} {isIp udpEmpty tcpIdle : Bool}
    (tcpRows : RowsLawful TcpRows) (rows : RowsLawful UdpRows)
    (embed : ∀ {before after}, PollReach tcp udp (pollSocketReplayApi tcp udp tcpApi)
      before after → PollReach tcp udp api before after)
    (textWaits : TextWaitsReaches tcp udp api)
    (runTimers : RunTimersReaches tcp udp api)
    (replays : ReplaysExpire tcp udp api)
    (clock : ∀ point : Point, Live point →
      point.concrete.ifaceState.stack.ip.host.now.val ≤ Machines.callTime point.concrete.ifaceState.stack.last_now)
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
      EgressCursor driver now tcp udp api initial (Live) dev0 ready →
      EgressEligibility tcp udp ready udpEmpty tcpIdle due waits →
      (due || waits) = true →
      iface.egress.InterfaceOf.turn isIp driver tcp udp ready.ifaceState now ready.dev ready.sockets
        (due, waits) changed = ok (went, after.ifaceState, after.dev, after.sockets, marked) →
      TurnHistoryOutcome driver now tcp udp api initial (Live) dev0 went after) :
    EgressHistorySpec driver now tcp udp isIp udpEmpty tcpIdle api initial (Live) where
  lowerStep point answer stack dev live step := by
    obtain ⟨control, joined, output, call, kept⟩ := lower point answer stack dev live step
    exact ⟨control, joined, output, call, kept, egress_lower_step_keeps_socket_ready live.2 step⟩
  lowerExpire point ip live ended :=
    ⟨_, _, lower_expire_history replays live.1 (clock point live) ended, live.1.withIp ip, live.2⟩
  setTcpNow := fun _ => egress_set_tcp_socket_now
  udpPullAll point _ live _ pull := by
    obtain ⟨control, joined, reached, kept⟩ :=
      egress_udp_pull_all_with_idle_lower rows live pull (tcpApi := tcpApi) (point := point)
    exact ⟨control, joined, embed reached, kept⟩
  textWaits _ _ live due run := by
    obtain ⟨_, ran, related⟩ := text_waits_by_rows tcpRows live.1 run
    exact ⟨_, _, textWaits ran, related, fun _ later _ => .inl (due.trans later), live.2.ready⟩
  runTimers _ _ live due run := by
    obtain ⟨_, ran, related⟩ := run_timers_by_rows tcpRows live.1 run
    exact ⟨_, _, runTimers ran, related, fun _ later _ => .inl (due.trans later), live.2.ready⟩
  udpPullAfterIdle _ _ _ idle socketsEq preLive postLive _ pull := by
    obtain ⟨pre, post, reached, receipts⟩ :=
      egress_udp_pull_after_idle_with_idle_lower rows idle socketsEq preLive postLive pull (tcpApi := tcpApi)
    exact ⟨pre, post, embed reached, receipts⟩
  quietRound := fun cursor _ _ => egress_idle_cursor_exact_of_schedule embed cursor
  turn := turn

/-- Assemble the scheduler history from its lower and active transport
receipts. The clock write, addressed UDP drains and quiet round follow
from the native egress socket state. -/
theorem egressHistorySpec_of_socket_replay {Q A : Type} {tcpApi : Api TcpState Q A}
    {initial : Layers} {isIp udpEmpty tcpIdle : Bool}
    (tcpRows : RowsLawful TcpRows) (rows : RowsLawful UdpRows)
    (clock : ∀ point : Point, Live point →
      point.concrete.ifaceState.stack.ip.host.now.val ≤ Machines.callTime point.concrete.ifaceState.stack.last_now)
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
      EgressCursor driver now tcp udp (chainTransportIdleApi tcp udp (pollTransportChoiceApi (pollSocketReplayApi tcp udp tcpApi))) initial (Live) dev0 ready →
      EgressEligibility tcp udp ready udpEmpty tcpIdle due waits →
      (due || waits) = true →
      iface.egress.InterfaceOf.turn isIp driver tcp udp ready.ifaceState now ready.dev ready.sockets
        (due, waits) changed = ok (went, after.ifaceState, after.dev, after.sockets, marked) →
      TurnHistoryOutcome driver now tcp udp (chainTransportIdleApi tcp udp (pollTransportChoiceApi (pollSocketReplayApi tcp udp tcpApi))) initial (Live) dev0 went after) :
    EgressHistorySpec driver now tcp udp isIp udpEmpty tcpIdle (chainTransportIdleApi tcp udp (pollTransportChoiceApi (pollSocketReplayApi tcp udp tcpApi))) initial (Live) :=
  egressHistorySpec_of_lifted_socket_replay tcpRows rows (with_transport_choice · |>.withTransportIdleCalls)
    (tcp_text_waits_reaches .start) (tcp_run_timers_reaches .start)
    (fun clock ended => (transport_choice_replays_expire _ clock ended).withTransportIdleCalls) clock lower turn

/-- The UDP queue facts and row relation needed by addressed egress. -/
abbrev UdpLiveEgressPoint
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (point : Point) : Prop :=
  LiveEgressPoint tcp
    (fun state => PrefixUdp udp.fictionet_layer_udpmemoryMemoryInst state.sockets.udp.count
      state.sockets.udp.udp) point

/-- The UDP socket facts and a history on the current native and joined network states. -/
abbrev UdpNetworkLiveEgressPoint
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (networkLive : Stack R MB → Network R MB → Prop) (point : Point) : Prop :=
  UdpLiveEgressPoint tcp udp point ∧ networkLive point.concrete.ifaceState.stack point.joined.lower

@[simp]
theorem udpNetworkLiveEgressPoint_true :
    UdpNetworkLiveEgressPoint (R := R) (MB := MB) (D := D) tcp udp (fun _ _ => True) =
      UdpLiveEgressPoint tcp udp := by
  funext point
  exact and_true _

/-- At a live point the end of the overdue reassemblies runs at a clock not before IP's own, and
keeps the network history. -/
def NetworkExpires
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (networkLive : Stack R MB → Network R MB → Prop) : Prop :=
  ∀ {point : Point} {ip : StackEffect.StackIp R MB}, UdpNetworkLiveEgressPoint tcp udp networkLive point →
    fictionet_layer_ip.Ip.expire (StackEffect.Tx.ipMem R MB) point.concrete.ifaceState.stack.ip
      point.concrete.ifaceState.stack.last_now = ok ip →
    point.concrete.ifaceState.stack.ip.host.now.val ≤ Machines.callTime point.concrete.ifaceState.stack.last_now ∧
      networkLive { point.concrete.ifaceState.stack with ip } { point.joined.lower with upper := ip }

/-- The socket clock write and the addressed UDP drains preserve a network
history at the same native and joined states. Lower steps and selected
transport turns supply the history for their actual network writebacks. -/
theorem egressHistorySpec_of_udp_network_ready {Q A Q' A' : Type}
    {tcpApi : Api TcpState Q A} {api : Api Layers Q' A'}
    {initial : Layers} {isIp udpEmpty tcpIdle : Bool} {networkLive : Stack R MB → Network R MB → Prop}
    (tcpRows : RowsLawful TcpRows) (rows : RowsLawful UdpRows)
    (embed : ∀ {before after}, PollReach tcp udp (pollSocketReplayApi tcp udp tcpApi)
      before after → PollReach tcp udp api before after)
    (textWaits : TextWaitsReaches tcp udp api)
    (runTimers : RunTimersReaches tcp udp api)
    (replays : ReplaysExpire tcp udp api)
    (expires : NetworkExpires (D := D) tcp udp networkLive)
    (lower : ∀ (point : Point) (answer : iface.Went) (stack : Stack R MB) (dev : D),
      UdpNetworkLiveEgressPoint tcp udp networkLive point →
      iface.egress.InterfaceOf.lower_step driver point.concrete.ifaceState.stack now
        point.concrete.dev = ok (answer, stack, dev) →
      ∃ control joined output,
        let concrete := { point.concrete with ifaceState := { point.concrete.ifaceState with stack }, dev }
        let next : Point := ⟨concrete, control, joined⟩
        LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
          udp.fictionet_layer_udpmemoryMemoryInst point answer output next ∧
        RelatedByRows TcpRows next.concrete.ifaceState next.concrete.sockets next.control next.joined ∧
        networkLive stack joined.lower)
    (turn : ∀ {dev0 : D} {ready after : State} {due waits changed marked : Bool} {went : iface.Went},
      EgressCursor driver now tcp udp api initial (UdpNetworkLiveEgressPoint tcp udp networkLive) dev0 ready →
      EgressEligibility tcp udp ready udpEmpty tcpIdle due waits →
      (due || waits) = true →
      iface.egress.InterfaceOf.turn isIp driver tcp udp ready.ifaceState now ready.dev ready.sockets
        (due, waits) changed = ok (went, after.ifaceState, after.dev, after.sockets, marked) →
      TurnHistoryOutcome driver now tcp udp api initial (UdpNetworkLiveEgressPoint tcp udp networkLive) dev0 went after) :
    EgressHistorySpec driver now tcp udp isIp udpEmpty tcpIdle api initial
      (UdpNetworkLiveEgressPoint tcp udp networkLive) where
  lowerStep point answer stack dev live step := by
    obtain ⟨control, joined, output, call, kept, network⟩ := lower point answer stack dev live step
    exact ⟨control, joined, output, call, ⟨kept, live.1.2⟩, network⟩
  lowerExpire point ip live ended := by
    obtain ⟨clock, network⟩ := expires live ended
    exact ⟨_, _, lower_expire_history replays live.1.1 clock ended, ⟨live.1.1.withIp ip, live.1.2⟩, network⟩
  setTcpNow _ live := ⟨⟨live.1.1, live.1.2⟩, live.2⟩
  udpPullAll point _ live _ pull := by
    obtain ⟨reached, related⟩ := egress_udp_pull_all_reaches_addressed (tcpApi := tcpApi) live.1.1 pull
    exact ⟨_, _, embed reached.withScheduleCalls, ⟨related, live.1.2.pull_all_ready rows pull⟩, live.2⟩
  textWaits _ _ live _ run := by
    obtain ⟨_, ran, related⟩ := text_waits_by_rows tcpRows live.1.1 run
    exact ⟨_, _, textWaits ran, ⟨related, live.1.2⟩, live.2⟩
  runTimers _ _ live _ run := by
    obtain ⟨_, ran, related⟩ := run_timers_by_rows tcpRows live.1.1 run
    exact ⟨_, _, runTimers ran, ⟨related, live.1.2⟩, live.2⟩
  udpPullAfterIdle _ _ _ idle socketsEq preLive postLive _ pull := by
    obtain ⟨pre, post, reached, call, preEq, postEq, same, preRelated, postRelated, preLower, postLower⟩ :=
      egress_udp_pull_after_idle_addressed (tcpApi := tcpApi) idle socketsEq preLive.1.1 postLive.1.1 pull
    have prePull := pull
    rw [socketsEq, idle.idle_keeps_last_now] at prePull
    refine ⟨pre, post, embed reached.withScheduleCalls, call, preEq, postEq, same,
      ⟨⟨preRelated, preEq.symm ▸ preLive.1.2.pull_all_ready rows prePull⟩, ?_⟩,
      ⟨⟨postRelated, postEq.symm ▸ postLive.1.2.pull_all_ready rows pull⟩, ?_⟩⟩
    · simpa only [preEq, preLower] using preLive.2
    · simpa only [postEq, postLower] using postLive.2
  quietRound := fun cursor _ _ => egress_idle_cursor_exact_of_schedule embed cursor
  turn := turn

/-- Replay native egress scheduling with the UDP socket facts.
The selected turn receives the observed scheduling flags directly. -/
theorem egressHistorySpec_of_udp_ready {Q A Q' A' : Type}
    {tcpApi : Api TcpState Q A} {api : Api Layers Q' A'}
    {initial : Layers} {isIp udpEmpty tcpIdle : Bool}
    (tcpRows : RowsLawful TcpRows) (rows : RowsLawful UdpRows)
    (embed : ∀ {before after}, PollReach tcp udp (pollSocketReplayApi tcp udp tcpApi)
      before after → PollReach tcp udp api before after)
    (textWaits : TextWaitsReaches tcp udp api)
    (runTimers : RunTimersReaches tcp udp api)
    (replays : ReplaysExpire tcp udp api)
    (clock : ∀ point : Point, UdpLiveEgressPoint tcp udp point →
      point.concrete.ifaceState.stack.ip.host.now.val ≤ Machines.callTime point.concrete.ifaceState.stack.last_now)
    (lower : ∀ (point : Point) (answer : iface.Went) (stack : Stack R MB) (dev : D),
      UdpLiveEgressPoint tcp udp point →
      iface.egress.InterfaceOf.lower_step driver point.concrete.ifaceState.stack now
        point.concrete.dev = ok (answer, stack, dev) →
      ∃ control joined output,
        let concrete := { point.concrete with ifaceState := { point.concrete.ifaceState with stack }, dev }
        let next : Point := ⟨concrete, control, joined⟩
        LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
          udp.fictionet_layer_udpmemoryMemoryInst point answer output next ∧
        RelatedByRows TcpRows next.concrete.ifaceState next.concrete.sockets next.control next.joined)
    (turn : ∀ {dev0 : D} {ready after : State} {due waits changed marked : Bool} {went : iface.Went},
      EgressCursor driver now tcp udp api initial (UdpLiveEgressPoint tcp udp) dev0 ready →
      EgressEligibility tcp udp ready udpEmpty tcpIdle due waits →
      (due || waits) = true →
      iface.egress.InterfaceOf.turn isIp driver tcp udp ready.ifaceState now ready.dev ready.sockets
        (due, waits) changed = ok (went, after.ifaceState, after.dev, after.sockets, marked) →
      TurnHistoryOutcome driver now tcp udp api initial (UdpLiveEgressPoint tcp udp) dev0 went after) :
    EgressHistorySpec driver now tcp udp isIp udpEmpty tcpIdle api initial (UdpLiveEgressPoint tcp udp) := by
  have history := egressHistorySpec_of_udp_network_ready (driver := driver) (now := now)
    (initial := initial) (isIp := isIp) (udpEmpty := udpEmpty) (tcpIdle := tcpIdle)
    (networkLive := fun _ _ => True) tcpRows rows embed textWaits runTimers replays (fun live _ => ⟨clock _ live.1, trivial⟩) ?_
  · rw [udpNetworkLiveEgressPoint_true] at history
    exact history turn
  · intro point answer stack dev live step
    obtain ⟨control, joined, output, call, kept⟩ := lower point answer stack dev live.1 step
    exact ⟨control, joined, output, call, kept, trivial⟩

#print axioms egress_socket_replay_of_prefix_live
#print axioms egress_lower_step_keeps_socket_ready
#print axioms egress_set_tcp_socket_now
#print axioms egress_skipped_tcp_prepare
#print axioms egress_udp_pull_all_with_idle_lower
#print axioms egress_udp_pull_after_idle_with_idle_lower
#print axioms egressHistorySpec_of_lifted_socket_replay
#print axioms egressHistorySpec_of_socket_replay
#print axioms egressHistorySpec_of_udp_network_ready
#print axioms egressHistorySpec_of_udp_ready

end StackGlue.Poll
