import StackProofs.Top.Glue.PollEntryFrameRows
import StackProofs.Top.Glue.PollEntryLiveArrive

/-! Exact device RX trace and joined ingress over row-agreeing TCP tables. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpRows" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "UdpReady" => PrefixUdp.socketReady udp
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "JoinRx" => JoinArriveRun tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst

/-- Replay each delivered frame from the actual device run. Release events
and the terminal receive are the device's own observations. -/
theorem receive_loop_joined_by_rows
    {isIp acquiring : Bool} {dev : device.Device D} {tick : time.Instant}
    {s : iface.InterfaceOf R MB} {before : Socks} {d : D} {received : Bool} {result}
    (rows : RowsLawful TcpRows) (tcpArrival : TcpArrivalRows tcp)
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (run : ReceiveLoopRun isIp acquiring dev tcp udp tick s d before received result) :
    ∀ {control : Control} {joined : Layers},
    (acquiring = false → (isIp = true → s.stack.link.medium = .Ip) ∧
      (isIp = false → s.stack.link.medium = .Ethernet)) →
    RelatedByRows TcpRows s before control joined →
    (before.tcp.host.too_big = none ∧ before.udp.udp.too_big = none) → UdpReady before →
    s.stack.link_due.val = min s.stack.link.due.val s.stack.link.arp_due.val →
    ∃ frames control' final,
      RxDeviceTrace dev tick d frames result.2.2.1 ∧ result.1 = (received || !frames.isEmpty) ∧
      JoinRx s.stack.last_now joined frames final ∧
      RelatedByRows TcpRows result.2.1 result.2.2.2 control' final ∧
      result.2.2.2.tcp.host.too_big = none ∧ result.2.2.2.udp.udp.too_big = none ∧
      control'.networkPending = control.networkPending ∧
      control'.transportPending = control.transportPending ∧
      result.2.1.now = s.now ∧ result.2.1.cx = s.cx ∧ result.2.1.changed = s.changed ∧
      result.2.1.stack.last_now = s.stack.last_now ∧ result.2.1.stack.turn = s.stack.turn ∧
      result.2.1.stack.link.medium = s.stack.link.medium ∧ UdpReady (result.2.2.2) ∧
      result.2.1.stack.link_due.val = min result.2.1.stack.link.due.val result.2.1.stack.link.arp_due.val := by
  induction run with
  | stop ended =>
    intro control joined _ related quiet ready due
    exact ⟨[], control, joined, .none ended, by simp, .nil, related,
      quiet.1, quiet.2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ready, due⟩
  | @step s next _ _ _ before _ _ frame _ receivedOk delivered released _ ih =>
    intro control joined medium related quiet ready _
    rw [deliver_branch_eq isIp acquiring tcp udp s.stack before frame medium] at delivered
    obtain ⟨_, middle, step, related', quiet'⟩ :=
      deliver_frame_joined_by_rows rows tcpArrival entries related quiet delivered
    have ready' := PrefixUdp.frame_ready udpRows entries ready delivered
    obtain ⟨clock, turn, sameMedium⟩ := deliver_frame_keeps_fields (socketUpper tcp udp) delivered
    have medium' : acquiring = false → (isIp = true → next.link.medium = .Ip) ∧
        (isIp = false → next.link.medium = .Ethernet) := by
      intro h
      obtain ⟨ip, ethernet⟩ := medium h
      exact ⟨fun yes => sameMedium.trans (ip yes), fun no => sameMedium.trans (ethernet no)⟩
    obtain ⟨rest, control', final, trace, flag, joinedRun, relatedAfter, quietTcp, quietUdp,
      networkPending, transportPending, sameNow, sameContext, sameChanged, clockAfter, turnAfter, mediumAfter, readyAfter, dueAfter⟩ :=
      ih medium' related' quiet' ready' (deliver_frame_syncs_link_due (socketUpper tcp udp) delivered)
    rw [clock] at joinedRun
    exact ⟨frame :: rest, control', final, .frame receivedOk released trace, by simp [flag],
      .cons step joinedRun, relatedAfter, quietTcp, quietUdp, networkPending, transportPending,
      sameNow, sameContext, sameChanged, clockAfter.trans clock, turnAfter.trans turn,
      mediumAfter.trans sameMedium, readyAfter, dueAfter⟩

/-- Replay the public receive phase from the device's actual frame sequence. -/
theorem receive_frames_reaches_by_rows
    {Q A : Type} {api : Api Layers Q A} {initial joined : Layers}
    {isIp acquiring : Bool} {dev : device.Device D} {tick : time.Instant}
    {s next : iface.InterfaceOf R MB} {before after : Socks} {d d' : D}
    {received : Bool} {control : Control}
    (rows : RowsLawful TcpRows) (tcpArrival : TcpArrivalRows tcp)
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (prior : PollReach tcp udp api initial joined)
    (medium : acquiring = false → (isIp = true → s.stack.link.medium = .Ip) ∧
      (isIp = false → s.stack.link.medium = .Ethernet))
    (related : RelatedByRows TcpRows s before control joined)
    (quiet : before.tcp.host.too_big = none ∧ before.udp.udp.too_big = none)
    (ready : UdpReady before)
    (due : s.stack.link_due.val = min s.stack.link.due.val s.stack.link.arp_due.val)
    (run : iface.ingress.InterfaceOf.receive_frames isIp acquiring dev tcp udp s tick d before =
      ok (received, next, d', after)) :
    ∃ frames control' final,
      RxDeviceTrace dev tick d frames d' ∧ received = !frames.isEmpty ∧
      PollReach tcp udp api initial final ∧ RelatedByRows TcpRows next after control' final ∧
      after.tcp.host.too_big = none ∧ after.udp.udp.too_big = none ∧
      control'.networkPending = control.networkPending ∧
      control'.transportPending = control.transportPending ∧
      next.now = s.now ∧ next.cx = s.cx ∧ next.changed = s.changed ∧
      next.stack.last_now = s.stack.last_now ∧ next.stack.turn = s.stack.turn ∧
      next.stack.link.medium = s.stack.link.medium ∧ UdpReady after ∧
      next.stack.link_due.val = min next.stack.link.due.val next.stack.link.arp_due.val := by
  unfold iface.ingress.InterfaceOf.receive_frames at run
  have native := (receive_frames_loop_iff isIp acquiring dev tcp udp tick s d before false _).mp run
  obtain ⟨frames, control', final, trace, flag, joinedRun, kept, quietTcp, quietUdp,
    networkPending, transportPending, now, context, changed, clock, turn, mediumAfter, readyAfter, dueAfter⟩ :=
    receive_loop_joined_by_rows rows tcpArrival udpRows entries native medium related quiet ready due
  exact ⟨frames, control', final, trace, by simpa only [Bool.false_or] using flag,
    join_arrive_run_reaches tcp udp prior joinedRun, kept, quietTcp, quietUdp, networkPending,
    transportPending, now, context, changed, clock, turn, mediumAfter, readyAfter, dueAfter⟩

#print axioms receive_loop_joined_by_rows
#print axioms receive_frames_reaches_by_rows

end StackGlue.Poll
