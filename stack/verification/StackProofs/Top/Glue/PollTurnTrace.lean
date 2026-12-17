import StackProofs.Top.Glue.PollTcpTurn
import StackProofs.Top.Glue.PollUdpTurn

/-! # Ordered joined traces for typed TCP and UDP turns

Lifts finite `TcpTurnRun` and `UdpTurnRun` executions to ordered per-iteration
joined witnesses recording each `ifacePrepare`, `ifaceEmit`, `Device.transmit`,
`Device.send`, transmitted frame slice, TX denial (both `none` and short-buffer
denial), and retry `Control` handoff, with `changed` threaded across all exits. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend SendRefusal)
open fictionet_interface_packets (Frame)

set_option autoImplicit false

namespace StackGlue.Poll

open StackDriven.Prepare (ifacePrepare ifaceEmit ipLayer linkTakes networkTakes)
open StackGlue (tcpLayer udpLayer)

section TurnTraces

variable {D : Type} {R MB : Usize}
variable {TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses : Type}

/-- Observable record of one transmitted frame: input device, requested length,
exact granted buffer, emitted wire octets, and post-send device state. -/
structure FrameOp (D : Type) where
  devIn : D
  len : Usize
  grantBuf : Slice U8
  bytes : Slice U8
  devOut : D

/-- Network writes on a transport retry before the shared lower prepare. -/
inductive TransportRetryNetworkWrite (before after : Stack R MB) : Prop
  | unchanged (link : after.link = before.link) (ip : after.ip = before.ip)
  | ipWant (request : IpSend U32 Unit)
      (link : after.link = before.link)
      (run : (ipLayer R MB).want before.ip before.last_now request = ok after.ip)
  | linkWant (request : Frame U32)
      (ip : after.ip = before.ip)
      (run : linkTakes.LayerInst.want before.link before.last_now request = ok after.link)

/-- Waiting and refused Link headers leave the Link state in place. -/
theorem link_prepare_nonready_keeps_link {before after : StackDriven.LinkState}
    {request : Frame U32}
    {answer : layer.Sending (Std.Array U8 6#usize) SendRefusal}
    (quiet : ∀ h, answer ≠ .Now h)
    (returned : fictionet_layer_link.Link.prepare_header StackEffect.Tx.linkMem before request = ok (answer, after)) :
    after = before := by
  unfold fictionet_layer_link.Link.prepare_header at returned
  obtain ⟨decision, _, returned⟩ := Library.bind_ok_inv returned
  cases decision with
  | Later | Never _ =>
    exact (Library.ok_pair_inj returned).2.symm
  | Now header =>
    rcases header with ⟨len, ⟨mac, slot⟩, least⟩
    change (if (slot != core.num.Usize.MAX) = true then _ else _) = _ at returned
    split at returned
    · obtain ⟨_, _, returned⟩ := Library.bind_ok_inv returned
      exact (quiet _ (Library.ok_pair_inj returned).1.symm).elim
    · exact (quiet _ (Library.ok_pair_inj returned).1.symm).elim

abbrev TurnRelation (R MB : Usize) (TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses : Type) :=
  iface.InterfaceOf R MB →
  sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses →
  Control → Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses → Prop

/-- Per-iteration joined transition witness for one `tcp_step` or `udp_step`,
exposing exact `ifacePrepare`, `ifaceEmit`, `Device` I/O, transmitted bytes,
TX denial writebacks, and retry `Control` handoff to `lower_step`. -/
inductive TransportStep
    (driver : device.Device D)
    (tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (ts : time.Instant)
    (relatedState : TurnRelation R MB TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses) :
    iface.InterfaceOf R MB → D →
    sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses →
    Control → Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses →
    iface.Went → List (FrameOp D) →
    iface.InterfaceOf R MB → D →
    sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses →
    Control → Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses → Prop
  | sent
      {s midS s' : iface.InterfaceOf R MB} {dev dev' : D}
      {set midSet set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {control midControl control' : Control}
      {joined midJoined joined' : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
      {header : layer.Header fictionet_interface_frames.Device}
      {buf bytes : Slice U8} {back : Option (Slice U8) → D}
      (preRel : relatedState s set control joined)
      (prep : ifacePrepare tcpMem.fictionet_layer_tcpmemoryMemoryInst
        udpMem.fictionet_layer_udpmemoryMemoryInst R MB joined s.stack.last_now =
        ok (some header, midJoined))
      (midRel : relatedState midS midSet midControl midJoined)
      (clockSame : midS.stack.last_now = s.stack.last_now)
      (transmit : driver.transmit dev ts header.len = ok (some buf, back))
      (exactLen : buf.len = header.len)
      (emit : ifaceEmit tcpMem.fictionet_layer_tcpmemoryMemoryInst
        udpMem.fictionet_layer_udpmemoryMemoryInst R MB midJoined s.stack.last_now buf =
        ok (joined', bytes))
      (send : driver.send (back (some bytes)) = ok dev')
      (postRel : relatedState s' set' control' joined')
      (cleared : control'.transportPending = .Nothing) :
      TransportStep driver tcpMem udpMem ts relatedState s dev set control joined
        .Sent [⟨dev, header.len, buf, bytes, dev'⟩] s' dev' set' control' joined'
  | fullNone
      {s s' : iface.InterfaceOf R MB} {dev dev' : D}
      {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {control control' : Control}
      {joined joined' : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
      {header : layer.Header fictionet_interface_frames.Device}
      {back : Option (Slice U8) → D}
      (preRel : relatedState s set control joined)
      (prep : ifacePrepare tcpMem.fictionet_layer_tcpmemoryMemoryInst
        udpMem.fictionet_layer_udpmemoryMemoryInst R MB joined s.stack.last_now =
        ok (some header, joined'))
      (transmit : driver.transmit dev ts header.len = ok (none, back))
      (devEq : dev' = back none)
      (postRel : relatedState s' set' control' joined')
      (pendingUpper : ∃ off req tot, control'.transportPending = .Upper off req tot) :
      TransportStep driver tcpMem udpMem ts relatedState s dev set control joined
        .Full [] s' dev' set' control' joined'
  | fullShort
      {s s' : iface.InterfaceOf R MB} {dev dev' : D}
      {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {control control' : Control}
      {joined joined' : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
      {header : layer.Header fictionet_interface_frames.Device}
      {buf : Slice U8} {back : Option (Slice U8) → D}
      (preRel : relatedState s set control joined)
      (prep : ifacePrepare tcpMem.fictionet_layer_tcpmemoryMemoryInst
        udpMem.fictionet_layer_udpmemoryMemoryInst R MB joined s.stack.last_now =
        ok (some header, joined'))
      (transmit : driver.transmit dev ts header.len = ok (some buf, back))
      (tooShort : buf.len < header.len)
      (devEq : dev' = back (some buf))
      (postRel : relatedState s' set' control' joined')
      (pendingUpper : ∃ off req tot, control'.transportPending = .Upper off req tot) :
      TransportStep driver tcpMem udpMem ts relatedState s dev set control joined
        .Full [] s' dev' set' control' joined'
  | retry
      {s s' : iface.InterfaceOf R MB} {dev : D}
      {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {control control' : Control}
      {joined joinedPreLower joinedAfterLower :
        Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
      {lowerOffer : Option (layer.Header fictionet_interface_frames.Device)}
      (preRel : relatedState s set control joined)
      (prep : ifacePrepare tcpMem.fictionet_layer_tcpmemoryMemoryInst
        udpMem.fictionet_layer_udpmemoryMemoryInst R MB joined s.stack.last_now =
        ok (lowerOffer, joinedAfterLower))
      (postRel : relatedState s' set' control' joinedPreLower)
      (lowerSplit : (networkTakes R MB).LayerInst.prepare
        ⟨s'.stack.link, s'.stack.ip, control'.networkPending⟩ s.stack.last_now =
        ok (lowerOffer, joinedAfterLower.lower))
      (upperSame : joinedAfterLower.upper = joinedPreLower.upper)
      (pendingAfter : joinedAfterLower.pending = lowerOffer.elim .Nothing (fun _ => .Lower))
      (cleared : control'.transportPending = .Nothing) :
      TransportStep driver tcpMem udpMem ts relatedState s dev set control joined
        .Retry [] s' dev set' control' joinedPreLower
  | nothingJoined
      {s s' : iface.InterfaceOf R MB} {dev : D}
      {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {control control' : Control}
      {joined joined' : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
      (preRel : relatedState s set control joined)
      (prep : ifacePrepare tcpMem.fictionet_layer_tcpmemoryMemoryInst
        udpMem.fictionet_layer_udpmemoryMemoryInst R MB joined s.stack.last_now =
        ok (none, joined'))
      (postRel : relatedState s' set' control' joined')
      (cleared : control'.transportPending = .Nothing) :
      TransportStep driver tcpMem udpMem ts relatedState s dev set control joined
        .Nothing [] s' dev set' control' joined'
  | nothingHalf
      {s : iface.InterfaceOf R MB} {dev : D}
      {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {control : Control}
      {joined joined' : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
      (preRel : relatedState s set control joined)
      (halfIdle :
        ((tcpLayer tcpMem.fictionet_layer_tcpmemoryMemoryInst).prepare set.tcp.host s.stack.last_now =
          ok (none, set'.tcp.host) ∧ set'.udp.udp = set.udp.udp) ∨
        ((udpLayer udpMem.fictionet_layer_udpmemoryMemoryInst).prepare set.udp.udp s.stack.last_now =
          ok (none, set'.udp.udp) ∧ set'.tcp.host = set.tcp.host))
      (postRel : relatedState s set' control joined') :
      TransportStep driver tcpMem udpMem ts relatedState s dev set control joined
        .Nothing [] s dev set' control joined'

abbrev TurnStepJoined
    (driver : device.Device D)
    (tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses) (ts : time.Instant) :=
  TransportStep (R := R) (MB := MB) driver tcpMem udpMem ts Related

abbrev TurnStepJoinedByRows
    (driver : device.Device D)
    (tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses) (ts : time.Instant) :=
  TransportStep (R := R) (MB := MB) driver tcpMem udpMem ts
    (RelatedByRows tcpMem.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)

/-- An exact witness supplies the corresponding row-agreement witness. -/
theorem TurnStepJoined.byRows
    {driver : device.Device D} {ts : time.Instant}
    {tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed}
    {udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {control control' : Control}
    {joined joined' : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {went : iface.Went} {ops : List (FrameOp D)}
    (step : TurnStepJoined driver tcpMem udpMem ts s dev set control joined went ops
      s' dev' set' control' joined') :
    TurnStepJoinedByRows driver tcpMem udpMem ts s dev set control joined went ops
      s' dev' set' control' joined' := by
  cases step with
  | sent pre prepare mid clock transmit size emit send post clear =>
    exact .sent pre.byRows prepare mid.byRows clock transmit size emit send post.byRows clear
  | fullNone pre prepare transmit dev post pending =>
    exact .fullNone pre.byRows prepare transmit dev post.byRows pending
  | fullShort pre prepare transmit short dev post pending =>
    exact .fullShort pre.byRows prepare transmit short dev post.byRows pending
  | retry pre prepare post lower upper pending clear =>
    exact .retry pre.byRows prepare post.byRows lower upper pending clear
  | nothingJoined pre prepare post clear =>
    exact .nothingJoined pre.byRows prepare post.byRows clear
  | nothingHalf pre idle post =>
    exact .nothingHalf pre.byRows idle post.byRows

/-- The step witness carries the relation on its post-state. -/
theorem TransportStep.post_related
    {driver : device.Device D}
    {tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed}
    {udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses}
    {ts : time.Instant}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {control control' : Control}
    {joined joined' : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {went : iface.Went} {ops : List (FrameOp D)}
    {relatedState : TurnRelation R MB TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses}
    (step : TransportStep driver tcpMem udpMem ts relatedState s dev set control joined went ops
      s' dev' set' control' joined') :
    relatedState s' set' control' joined' := by
  cases step with
  | sent _ _ _ _ _ _ _ _ postRel _ => exact postRel
  | fullNone _ _ _ _ postRel _ => exact postRel
  | fullShort _ _ _ _ _ postRel _ => exact postRel
  | retry _ _ postRel _ _ _ _ => exact postRel
  | nothingJoined _ _ postRel _ => exact postRel
  | nothingHalf _ _ postRel => exact postRel

/-- A `TurnStepJoined` witness emits no frames if and only if `went ≠ .Sent`. -/
theorem TurnStepJoined.ops_nil_iff
    {driver : device.Device D}
    {tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed}
    {udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses}
    {ts : time.Instant}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {control control' : Control}
    {joined joined' : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {went : iface.Went} {ops : List (FrameOp D)}
    (step : TurnStepJoined driver tcpMem udpMem ts s dev set control joined went ops
      s' dev' set' control' joined') :
    ops = [] ↔ went ≠ .Sent := by
  cases step <;> simp

/-- Ordered joined trace of `InterfaceOf.tcp_turn_loop`: pairs every concrete
`tcp_step` with its `TurnStepJoined` witness in execution order, recording every
transmitted frame (`ops`), `Control`, `Related`, and `sent` bit. -/
inductive TcpTransportTrace (IS_IP : Bool) (driver : device.Device D)
    (tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (ts : time.Instant) (udpMay : Bool)
    (relatedState : TurnRelation R MB TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses) :
    iface.InterfaceOf R MB → D →
    sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses →
    Control → Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses → Bool →
    iface.InterfaceOf R MB → D →
    sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses →
    Control → Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses → Bool →
    iface.Went → List (FrameOp D) → Prop
  | stop {s s' : iface.InterfaceOf R MB} {dev dev' : D}
      {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {control control' : Control}
      {joined joined' : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
      {sent : Bool} {went : iface.Went}
      (notSent : went ≠ .Sent)
      (step : iface.egress.InterfaceOf.tcp_step IS_IP driver tcpMem udpMem s ts dev set =
        ok (went, s', dev', set'))
      (witness : TransportStep driver tcpMem udpMem ts relatedState s dev set control joined
        went [] s' dev' set' control' joined') :
      TcpTransportTrace IS_IP driver tcpMem udpMem ts udpMay relatedState s dev set control joined sent
        s' dev' set' control' joined' sent went []
  | sentIdle {s s' : iface.InterfaceOf R MB} {dev dev' : D}
      {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {control control' : Control}
      {joined joined' : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
      {sent : Bool} {wake : U64} {op : FrameOp D}
      (step : iface.egress.InterfaceOf.tcp_step IS_IP driver tcpMem udpMem s ts dev set =
        ok (.Sent, s', dev', set'))
      (witness : TransportStep driver tcpMem udpMem ts relatedState s dev set control joined
        .Sent [op] s' dev' set' control' joined')
      (idle : fictionet_layer_tcp.Tcp.single_row_idle_wake
        tcpMem.fictionet_layer_tcpmemoryMemoryInst set'.tcp.host = ok wake)
      (nz : wake ≠ 0#u64) (future : wake > set'.tcp.now) :
      TcpTransportTrace IS_IP driver tcpMem udpMem ts udpMay relatedState s dev set control joined sent
        s' dev' { set' with tcp := { set'.tcp with due_at := wake } } control' joined'
        true .Nothing [op]
  | sentYieldWake {s s' : iface.InterfaceOf R MB} {dev dev' : D}
      {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {control control' : Control}
      {joined joined' : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
      {sent : Bool} {wake : U64} {op : FrameOp D}
      (step : iface.egress.InterfaceOf.tcp_step IS_IP driver tcpMem udpMem s ts dev set =
        ok (.Sent, s', dev', set'))
      (witness : TransportStep driver tcpMem udpMem ts relatedState s dev set control joined
        .Sent [op] s' dev' set' control' joined')
      (idle : fictionet_layer_tcp.Tcp.single_row_idle_wake
        tcpMem.fictionet_layer_tcpmemoryMemoryInst set'.tcp.host = ok wake)
      (nz : wake ≠ 0#u64) (due : ¬ wake > set'.tcp.now) (yield : udpMay = true) :
      TcpTransportTrace IS_IP driver tcpMem udpMem ts udpMay relatedState s dev set control joined sent
        s' dev' { set' with tcp := { set'.tcp with due_at := wake } } control' joined'
        true .Sent [op]
  | sentMoreWake {s mid s' : iface.InterfaceOf R MB} {dev midDev dev' : D}
      {set midSet set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {control midControl control' : Control}
      {joined midJoined joined' : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
      {sent finalSent : Bool} {wake : U64} {went : iface.Went}
      {op : FrameOp D} {restOps : List (FrameOp D)}
      (step : iface.egress.InterfaceOf.tcp_step IS_IP driver tcpMem udpMem s ts dev set =
        ok (.Sent, mid, midDev, midSet))
      (witness : TransportStep driver tcpMem udpMem ts relatedState s dev set control joined
        .Sent [op] mid midDev midSet midControl midJoined)
      (idle : fictionet_layer_tcp.Tcp.single_row_idle_wake
        tcpMem.fictionet_layer_tcpmemoryMemoryInst midSet.tcp.host = ok wake)
      (nz : wake ≠ 0#u64) (due : ¬ wake > midSet.tcp.now) (noYield : udpMay = false)
      (rest : TcpTransportTrace IS_IP driver tcpMem udpMem ts udpMay relatedState mid midDev
        { midSet with tcp := { midSet.tcp with due_at := wake } } midControl midJoined
        true s' dev' set' control' joined' finalSent went restOps) :
      TcpTransportTrace IS_IP driver tcpMem udpMem ts udpMay relatedState s dev set control joined sent
        s' dev' set' control' joined' finalSent went (op :: restOps)
  | sentYield {s s' : iface.InterfaceOf R MB} {dev dev' : D}
      {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {control control' : Control}
      {joined joined' : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
      {sent : Bool} {op : FrameOp D}
      (step : iface.egress.InterfaceOf.tcp_step IS_IP driver tcpMem udpMem s ts dev set =
        ok (.Sent, s', dev', set'))
      (witness : TransportStep driver tcpMem udpMem ts relatedState s dev set control joined
        .Sent [op] s' dev' set' control' joined')
      (idle : fictionet_layer_tcp.Tcp.single_row_idle_wake
        tcpMem.fictionet_layer_tcpmemoryMemoryInst set'.tcp.host = ok 0#u64)
      (yield : udpMay = true) :
      TcpTransportTrace IS_IP driver tcpMem udpMem ts udpMay relatedState s dev set control joined sent
        s' dev' set' control' joined' true .Sent [op]
  | sentMore {s mid s' : iface.InterfaceOf R MB} {dev midDev dev' : D}
      {set midSet set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {control midControl control' : Control}
      {joined midJoined joined' : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
      {sent finalSent : Bool} {went : iface.Went}
      {op : FrameOp D} {restOps : List (FrameOp D)}
      (step : iface.egress.InterfaceOf.tcp_step IS_IP driver tcpMem udpMem s ts dev set =
        ok (.Sent, mid, midDev, midSet))
      (witness : TransportStep driver tcpMem udpMem ts relatedState s dev set control joined
        .Sent [op] mid midDev midSet midControl midJoined)
      (idle : fictionet_layer_tcp.Tcp.single_row_idle_wake
        tcpMem.fictionet_layer_tcpmemoryMemoryInst midSet.tcp.host = ok 0#u64)
      (noYield : udpMay = false)
      (rest : TcpTransportTrace IS_IP driver tcpMem udpMem ts udpMay relatedState mid midDev midSet midControl midJoined
        true s' dev' set' control' joined' finalSent went restOps) :
      TcpTransportTrace IS_IP driver tcpMem udpMem ts udpMay relatedState s dev set control joined sent
        s' dev' set' control' joined' finalSent went (op :: restOps)

abbrev TcpTurnTrace (isIp : Bool) (driver : device.Device D)
    (tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (ts : time.Instant) (udpMay : Bool) :=
  TcpTransportTrace (R := R) (MB := MB) isIp driver tcpMem udpMem ts udpMay Related

abbrev TcpTurnTraceByRows (isIp : Bool) (driver : device.Device D)
    (tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (ts : time.Instant) (udpMay : Bool) :=
  TcpTransportTrace (R := R) (MB := MB) isIp driver tcpMem udpMem ts udpMay
    (RelatedByRows tcpMem.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)

/-- Ordered joined trace of `InterfaceOf.udp_turn_loop`: pairs every concrete
`udp_step` with its `TurnStepJoined` witness in execution order, recording every
transmitted frame (`ops`), `Control`, `Related`, and `sent` bit. -/
inductive UdpTransportTrace (IS_IP : Bool) (driver : device.Device D)
    (tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (ts : time.Instant) (tcpDue : Bool)
    (relatedState : TurnRelation R MB TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses) :
    iface.InterfaceOf R MB → D →
    sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses →
    Control → Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses → Bool →
    iface.InterfaceOf R MB → D →
    sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses →
    Control → Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses → Bool →
    iface.Went → List (FrameOp D) → Prop
  | stop {s s' : iface.InterfaceOf R MB} {dev dev' : D}
      {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {control control' : Control}
      {joined joined' : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
      {sent : Bool} {went : iface.Went}
      (notSent : went ≠ .Sent)
      (step : iface.egress.InterfaceOf.udp_step IS_IP driver tcpMem udpMem s ts dev set =
        ok (went, s', dev', set'))
      (witness : TransportStep driver tcpMem udpMem ts relatedState s dev set control joined
        went [] s' dev' set' control' joined') :
      UdpTransportTrace IS_IP driver tcpMem udpMem ts tcpDue relatedState s dev set control joined sent
        s' dev' set' control' joined' sent went []
  | sentYield {s s' : iface.InterfaceOf R MB} {dev dev' : D}
      {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {control control' : Control}
      {joined joined' : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
      {sent : Bool} {op : FrameOp D}
      (step : iface.egress.InterfaceOf.udp_step IS_IP driver tcpMem udpMem s ts dev set =
        ok (.Sent, s', dev', set'))
      (witness : TransportStep driver tcpMem udpMem ts relatedState s dev set control joined
        .Sent [op] s' dev' set' control' joined')
      (yield : tcpDue = true) :
      UdpTransportTrace IS_IP driver tcpMem udpMem ts tcpDue relatedState s dev set control joined sent
        s' dev' set' control' joined' true .Sent [op]
  | sentMore {s mid s' : iface.InterfaceOf R MB} {dev midDev dev' : D}
      {set midSet set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {control midControl control' : Control}
      {joined midJoined joined' : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
      {sent finalSent : Bool} {went : iface.Went}
      {op : FrameOp D} {restOps : List (FrameOp D)}
      (step : iface.egress.InterfaceOf.udp_step IS_IP driver tcpMem udpMem s ts dev set =
        ok (.Sent, mid, midDev, midSet))
      (witness : TransportStep driver tcpMem udpMem ts relatedState s dev set control joined
        .Sent [op] mid midDev midSet midControl midJoined)
      (noYield : tcpDue = false)
      (rest : UdpTransportTrace IS_IP driver tcpMem udpMem ts tcpDue relatedState mid midDev midSet midControl midJoined
        true s' dev' set' control' joined' finalSent went restOps) :
      UdpTransportTrace IS_IP driver tcpMem udpMem ts tcpDue relatedState s dev set control joined sent
        s' dev' set' control' joined' finalSent went (op :: restOps)

abbrev UdpTurnTrace (isIp : Bool) (driver : device.Device D)
    (tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (ts : time.Instant) (tcpDue : Bool) :=
  UdpTransportTrace (R := R) (MB := MB) isIp driver tcpMem udpMem ts tcpDue Related

abbrev UdpTurnTraceByRows (isIp : Bool) (driver : device.Device D)
    (tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (ts : time.Instant) (tcpDue : Bool) :=
  UdpTransportTrace (R := R) (MB := MB) isIp driver tcpMem udpMem ts tcpDue
    (RelatedByRows tcpMem.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)

/-- Forget the joined witnesses of a `TcpTurnTrace` to obtain its underlying `TcpTurnRun`. -/
theorem tcp_turn_trace_to_run {IS_IP : Bool} {driver : device.Device D}
    {tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed}
    {udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses}
    {ts : time.Instant} {udpMay : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {control control' : Control}
    {joined joined' : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {sent finalSent : Bool} {went : iface.Went} {ops : List (FrameOp D)}
    (trace : TcpTurnTrace IS_IP driver tcpMem udpMem ts udpMay s dev set control joined sent
      s' dev' set' control' joined' finalSent went ops) :
    TcpTurnRun IS_IP driver tcpMem udpMem ts udpMay s dev set sent s' dev' set' finalSent went := by
  induction trace with
  | stop notSent step _ => exact .stop notSent step
  | sentIdle step _ idle nz future => exact .sentIdle step idle nz future
  | sentYieldWake step _ idle nz due yield => exact .sentYieldWake step idle nz due yield
  | sentMoreWake step _ idle nz due noYield _ ih => exact .sentMoreWake step idle nz due noYield ih
  | sentYield step _ idle yield => exact .sentYield step idle yield
  | sentMore step _ idle noYield _ ih => exact .sentMore step idle noYield ih

/-- Forget the joined witnesses of a `UdpTurnTrace` to obtain its underlying `UdpTurnRun`. -/
theorem udp_turn_trace_to_run {IS_IP : Bool} {driver : device.Device D}
    {tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed}
    {udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses}
    {ts : time.Instant} {tcpDue : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {control control' : Control}
    {joined joined' : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {sent finalSent : Bool} {went : iface.Went} {ops : List (FrameOp D)}
    (trace : UdpTurnTrace IS_IP driver tcpMem udpMem ts tcpDue s dev set control joined sent
      s' dev' set' control' joined' finalSent went ops) :
    UdpTurnRun IS_IP driver tcpMem udpMem ts tcpDue s dev set sent s' dev' set' finalSent went := by
  induction trace with
  | stop notSent step _ => exact .stop notSent step
  | sentYield step _ yield => exact .sentYield step yield
  | sentMore step _ noYield _ ih => exact .sentMore step noYield ih

/-- In every `TcpTurnTrace`, `finalSent = (sent || !ops.isEmpty)` regardless of
whether the loop terminates on `Sent`, `Full`, `Nothing`, or `Retry`. -/
theorem tcp_turn_trace_sent_flag {IS_IP : Bool} {driver : device.Device D}
    {tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed}
    {udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses}
    {ts : time.Instant} {udpMay : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {control control' : Control}
    {joined joined' : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {sent finalSent : Bool} {went : iface.Went} {ops : List (FrameOp D)}
    (trace : TcpTurnTrace IS_IP driver tcpMem udpMem ts udpMay s dev set control joined sent
      s' dev' set' control' joined' finalSent went ops) :
    finalSent = (sent || !ops.isEmpty) := by
  induction trace with
  | stop _ _ _ => simp
  | sentIdle _ _ _ _ _ => simp
  | sentYieldWake _ _ _ _ _ _ => simp
  | sentMoreWake _ _ _ _ _ _ _ ih => simp [ih]
  | sentYield _ _ _ _ => simp
  | sentMore _ _ _ _ _ ih => simp [ih]

/-- In every `UdpTurnTrace`, `finalSent = (sent || !ops.isEmpty)` regardless of
whether the loop terminates on `Sent`, `Full`, `Nothing`, or `Retry`. -/
theorem udp_turn_trace_sent_flag {IS_IP : Bool} {driver : device.Device D}
    {tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed}
    {udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses}
    {ts : time.Instant} {tcpDue : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {control control' : Control}
    {joined joined' : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {sent finalSent : Bool} {went : iface.Went} {ops : List (FrameOp D)}
    (trace : UdpTurnTrace IS_IP driver tcpMem udpMem ts tcpDue s dev set control joined sent
      s' dev' set' control' joined' finalSent went ops) :
    finalSent = (sent || !ops.isEmpty) := by
  induction trace with
  | stop _ _ _ => simp
  | sentYield _ _ _ => simp
  | sentMore _ _ _ _ ih => simp [ih]

/-- Every `TcpTurnTrace` preserves `Poll.Related` at its terminal state, including
across the single-row idle `due_at := wake` writebacks. -/
theorem tcp_turn_trace_related {IS_IP : Bool} {driver : device.Device D}
    {tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed}
    {udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses}
    {ts : time.Instant} {udpMay : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {control control' : Control}
    {joined joined' : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {sent finalSent : Bool} {went : iface.Went} {ops : List (FrameOp D)}
    (trace : TcpTurnTrace IS_IP driver tcpMem udpMem ts udpMay s dev set control joined sent
      s' dev' set' control' joined' finalSent went ops) :
    Related s' set' control' joined' := by
  induction trace with
  | stop _ _ witness => exact witness.post_related
  | sentIdle _ witness _ _ _ => exact Related.frame witness.post_related id rfl
  | sentYieldWake _ witness _ _ _ _ => exact Related.frame witness.post_related id rfl
  | sentMoreWake _ _ _ _ _ _ _ ih => exact ih
  | sentYield _ witness _ _ => exact witness.post_related
  | sentMore _ _ _ _ _ ih => exact ih

/-- Every `UdpTurnTrace` preserves `Poll.Related` at its terminal state. -/
theorem udp_turn_trace_related {IS_IP : Bool} {driver : device.Device D}
    {tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed}
    {udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses}
    {ts : time.Instant} {tcpDue : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {control control' : Control}
    {joined joined' : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {sent finalSent : Bool} {went : iface.Went} {ops : List (FrameOp D)}
    (trace : UdpTurnTrace IS_IP driver tcpMem udpMem ts tcpDue s dev set control joined sent
      s' dev' set' control' joined' finalSent went ops) :
    Related s' set' control' joined' := by
  induction trace with
  | stop _ _ witness => exact witness.post_related
  | sentYield _ witness _ => exact witness.post_related
  | sentMore _ _ _ _ ih => exact ih

/-- Lift an ordered `TcpTurnTrace` and `TcpSockets.egress_done` to exact
`InterfaceOf.tcp_turn` execution, `changed || !ops.isEmpty`, and terminal `Related`. -/
theorem tcp_turn_of_trace {IS_IP : Bool} {driver : device.Device D}
    {tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed}
    {udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses}
    {ts : time.Instant} {udpMay changed finalSent : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {control control' : Control}
    {joined joined' : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {went : iface.Went} {ops : List (FrameOp D)}
    {tcpDone : sockets.tcp.TcpSockets TM TE B Runs Rows Owed}
    (trace : TcpTurnTrace IS_IP driver tcpMem udpMem ts udpMay s dev set control joined false
      s' dev' set' control' joined' finalSent went ops)
    (done : sockets.tcp.TcpSockets.egress_done tcpMem set'.tcp
      (finalSent || wentActive went) = ok tcpDone) :
    iface.egress.InterfaceOf.tcp_turn IS_IP driver tcpMem udpMem s ts dev set udpMay changed =
      ok (went, s', dev', { set' with tcp := tcpDone }, changed || !ops.isEmpty) ∧
    Related s' { set' with tcp := tcpDone } control' joined' ∧
    finalSent = !ops.isEmpty := by
  have hFlag := tcp_turn_trace_sent_flag trace
  simp only [Bool.false_or] at hFlag
  have hRun := tcp_turn_of_run (tcp_turn_trace_to_run trace) done (changed := changed)
  rw [hFlag] at hRun
  refine ⟨hRun, ?_, hFlag⟩
  exact (egress_done_frame tcpMem s' set' control' joined' (finalSent || wentActive went)
    tcpDone (tcp_turn_trace_related trace) done).2.2.2

/-- Lift an ordered `UdpTurnTrace` to exact `InterfaceOf.udp_turn` execution,
`changed || !ops.isEmpty`, and terminal `Related`. -/
theorem udp_turn_of_trace {IS_IP : Bool} {driver : device.Device D}
    {tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed}
    {udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses}
    {ts : time.Instant} {tcpDue changed finalSent : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {control control' : Control}
    {joined joined' : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {went : iface.Went} {ops : List (FrameOp D)}
    (trace : UdpTurnTrace IS_IP driver tcpMem udpMem ts tcpDue s dev set control joined false
      s' dev' set' control' joined' finalSent went ops) :
    iface.egress.InterfaceOf.udp_turn IS_IP driver tcpMem udpMem s ts dev set tcpDue changed =
      ok (went, s', dev', set', changed || !ops.isEmpty) ∧
    Related s' set' control' joined' ∧
    finalSent = !ops.isEmpty := by
  have hFlag := udp_turn_trace_sent_flag trace
  simp only [Bool.false_or] at hFlag
  have hRun := udp_turn_of_run (udp_turn_trace_to_run trace) (changed := changed)
  rw [hFlag] at hRun
  exact ⟨hRun, udp_turn_trace_related trace, hFlag⟩

/-- Inductively lift any finite `TcpTurnRun` to an ordered `TcpTurnTrace`, given
a per-step joined lift for each `tcp_step` executed in the run. -/
theorem tcp_turn_run_lift_live {IS_IP : Bool} {driver : device.Device D}
    {tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed}
    {udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses}
    {ts : time.Instant} {udpMay : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {sent finalSent : Bool} {went : iface.Went}
    (run : TcpTurnRun IS_IP driver tcpMem udpMem ts udpMay s dev set sent s' dev' set' finalSent went)
    (live : iface.InterfaceOf R MB → D →
      sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses →
      Control → Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses → Prop)
    (liftStep : ∀ {s0 s1 : iface.InterfaceOf R MB} {dev0 dev1 : D}
      {set0 set1 : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {c0 : Control} {j0 : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
      {w : iface.Went},
      Related s0 set0 c0 j0 → live s0 dev0 set0 c0 j0 →
      iface.egress.InterfaceOf.tcp_step IS_IP driver tcpMem udpMem s0 ts dev0 set0 =
        ok (w, s1, dev1, set1) →
      ∃ c1 j1 ops,
        TurnStepJoined driver tcpMem udpMem ts s0 dev0 set0 c0 j0 w ops s1 dev1 set1 c1 j1 ∧ live s1 dev1 set1 c1 j1)
    (cacheWake : ∀ s d set c j wake, live s d set c j →
      fictionet_layer_tcp.Tcp.single_row_idle_wake tcpMem.fictionet_layer_tcpmemoryMemoryInst
        set.tcp.host = ok wake → wake ≠ 0#u64 →
      live s d { set with tcp := { set.tcp with due_at := wake } } c j) :
    ∀ {control : Control}
      {joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses},
      Related s set control joined → live s dev set control joined →
      ∃ control' joined' ops,
        TcpTurnTrace IS_IP driver tcpMem udpMem ts udpMay s dev set control joined sent
          s' dev' set' control' joined' finalSent went ops ∧ live s' dev' set' control' joined' := by
  induction run with
  | stop notSent step =>
    intro control joined rel stateLive
    obtain ⟨c1, j1, ops, witness, kept⟩ := liftStep rel stateLive step
    have hNil : ops = [] := witness.ops_nil_iff.mpr notSent
    subst hNil
    exact ⟨c1, j1, [], .stop notSent step witness, kept⟩
  | sentIdle step idle nz future =>
    intro control joined rel stateLive
    obtain ⟨c1, j1, ops, witness, kept⟩ := liftStep rel stateLive step
    cases witness with
    | sent preRel prep midRel clockSame transmit exactLen emit send postRel cleared =>
      exact ⟨c1, j1, [_],
        .sentIdle step (.sent preRel prep midRel clockSame transmit exactLen emit send postRel cleared)
          idle nz future, cacheWake _ _ _ _ _ _ kept idle nz⟩
  | sentYieldWake step idle nz due yield =>
    intro control joined rel stateLive
    obtain ⟨c1, j1, ops, witness, kept⟩ := liftStep rel stateLive step
    cases witness with
    | sent preRel prep midRel clockSame transmit exactLen emit send postRel cleared =>
      exact ⟨c1, j1, [_],
        .sentYieldWake step (.sent preRel prep midRel clockSame transmit exactLen emit send postRel cleared)
          idle nz due yield, cacheWake _ _ _ _ _ _ kept idle nz⟩
  | sentMoreWake step idle nz due noYield _ ih =>
    intro control joined rel stateLive
    obtain ⟨c1, j1, ops, witness, kept⟩ := liftStep rel stateLive step
    cases witness with
    | sent preRel prep midRel clockSame transmit exactLen emit send postRel cleared =>
      obtain ⟨c2, j2, restOps, restTrace, preserved⟩ :=
        ih (Related.frame postRel id rfl) (cacheWake _ _ _ _ _ _ kept idle nz)
      exact ⟨c2, j2, _ :: restOps,
        .sentMoreWake step (.sent preRel prep midRel clockSame transmit exactLen emit send postRel cleared)
          idle nz due noYield restTrace, preserved⟩
  | sentYield step idle yield =>
    intro control joined rel stateLive
    obtain ⟨c1, j1, ops, witness, kept⟩ := liftStep rel stateLive step
    cases witness with
    | sent preRel prep midRel clockSame transmit exactLen emit send postRel cleared =>
      exact ⟨c1, j1, [_],
        .sentYield step (.sent preRel prep midRel clockSame transmit exactLen emit send postRel cleared)
          idle yield, kept⟩
  | sentMore step idle noYield _ ih =>
    intro control joined rel stateLive
    obtain ⟨c1, j1, ops, witness, kept⟩ := liftStep rel stateLive step
    cases witness with
    | sent preRel prep midRel clockSame transmit exactLen emit send postRel cleared =>
      obtain ⟨c2, j2, restOps, restTrace, preserved⟩ := ih postRel kept
      exact ⟨c2, j2, _ :: restOps,
        .sentMore step (.sent preRel prep midRel clockSame transmit exactLen emit send postRel cleared)
          idle noYield restTrace, preserved⟩

/-- Inductively lift any finite `UdpTurnRun` to an ordered `UdpTurnTrace`, given
a per-step joined lift for each `udp_step` executed in the run. -/
theorem udp_turn_run_lift_live {IS_IP : Bool} {driver : device.Device D}
    {tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed}
    {udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses}
    {ts : time.Instant} {tcpDue : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {sent finalSent : Bool} {went : iface.Went}
    (run : UdpTurnRun IS_IP driver tcpMem udpMem ts tcpDue s dev set sent s' dev' set' finalSent went)
    (live : iface.InterfaceOf R MB → D →
      sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses →
      Control → Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses → Prop)
    (liftStep : ∀ {s0 s1 : iface.InterfaceOf R MB} {dev0 dev1 : D}
      {set0 set1 : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {c0 : Control} {j0 : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
      {w : iface.Went},
      Related s0 set0 c0 j0 → live s0 dev0 set0 c0 j0 →
      iface.egress.InterfaceOf.udp_step IS_IP driver tcpMem udpMem s0 ts dev0 set0 =
        ok (w, s1, dev1, set1) →
      ∃ c1 j1 ops,
        TurnStepJoined driver tcpMem udpMem ts s0 dev0 set0 c0 j0 w ops s1 dev1 set1 c1 j1 ∧ live s1 dev1 set1 c1 j1) :
    ∀ {control : Control}
      {joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses},
      Related s set control joined → live s dev set control joined →
      ∃ control' joined' ops,
        UdpTurnTrace IS_IP driver tcpMem udpMem ts tcpDue s dev set control joined sent
          s' dev' set' control' joined' finalSent went ops ∧ live s' dev' set' control' joined' := by
  induction run with
  | stop notSent step =>
    intro control joined rel stateLive
    obtain ⟨c1, j1, ops, witness, kept⟩ := liftStep rel stateLive step
    have hNil : ops = [] := witness.ops_nil_iff.mpr notSent
    subst hNil
    exact ⟨c1, j1, [], .stop notSent step witness, kept⟩
  | sentYield step yield =>
    intro control joined rel stateLive
    obtain ⟨c1, j1, ops, witness, kept⟩ := liftStep rel stateLive step
    cases witness with
    | sent preRel prep midRel clockSame transmit exactLen emit send postRel cleared =>
      exact ⟨c1, j1, [_],
        .sentYield step (.sent preRel prep midRel clockSame transmit exactLen emit send postRel cleared)
          yield, kept⟩
  | sentMore step noYield _ ih =>
    intro control joined rel stateLive
    obtain ⟨c1, j1, ops, witness, kept⟩ := liftStep rel stateLive step
    cases witness with
    | sent preRel prep midRel clockSame transmit exactLen emit send postRel cleared =>
      obtain ⟨c2, j2, restOps, restTrace, preserved⟩ := ih postRel kept
      exact ⟨c2, j2, _ :: restOps,
        .sentMore step (.sent preRel prep midRel clockSame transmit exactLen emit send postRel cleared)
          noYield restTrace, preserved⟩

/-- Inductively lift any finite `TcpTurnRun` to an ordered `TcpTurnTrace`, given
a per-step joined lift for each `tcp_step` executed in the run. -/
theorem tcp_turn_run_lift {IS_IP : Bool} {driver : device.Device D}
    {tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed}
    {udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses}
    {ts : time.Instant} {udpMay : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {sent finalSent : Bool} {went : iface.Went}
    (run : TcpTurnRun IS_IP driver tcpMem udpMem ts udpMay s dev set sent s' dev' set' finalSent went)
    (liftStep : ∀ {s0 s1 : iface.InterfaceOf R MB} {dev0 dev1 : D}
      {set0 set1 : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {c0 : Control} {j0 : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
      {w : iface.Went},
      Related s0 set0 c0 j0 →
      iface.egress.InterfaceOf.tcp_step IS_IP driver tcpMem udpMem s0 ts dev0 set0 =
        ok (w, s1, dev1, set1) →
      ∃ c1 j1 ops,
        TurnStepJoined driver tcpMem udpMem ts s0 dev0 set0 c0 j0 w ops s1 dev1 set1 c1 j1) :
    ∀ {control : Control}
      {joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses},
      Related s set control joined →
      ∃ control' joined' ops,
        TcpTurnTrace IS_IP driver tcpMem udpMem ts udpMay s dev set control joined sent
          s' dev' set' control' joined' finalSent went ops := by
  intro control joined related
  obtain ⟨control', joined', ops, trace, _⟩ := tcp_turn_run_lift_live run
    (fun _ _ _ _ _ => True) (fun rel _ step => by
      obtain ⟨c, j, ops, matched⟩ := liftStep rel step
      exact ⟨c, j, ops, matched, True.intro⟩) (fun _ _ _ _ _ _ h _ _ => h) related True.intro
  exact ⟨control', joined', ops, trace⟩

/-- Inductively lift any finite `UdpTurnRun` to an ordered `UdpTurnTrace`, given
a per-step joined lift for each `udp_step` executed in the run. -/
theorem udp_turn_run_lift {IS_IP : Bool} {driver : device.Device D}
    {tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed}
    {udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses}
    {ts : time.Instant} {tcpDue : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {sent finalSent : Bool} {went : iface.Went}
    (run : UdpTurnRun IS_IP driver tcpMem udpMem ts tcpDue s dev set sent s' dev' set' finalSent went)
    (liftStep : ∀ {s0 s1 : iface.InterfaceOf R MB} {dev0 dev1 : D}
      {set0 set1 : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {c0 : Control} {j0 : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
      {w : iface.Went},
      Related s0 set0 c0 j0 →
      iface.egress.InterfaceOf.udp_step IS_IP driver tcpMem udpMem s0 ts dev0 set0 =
        ok (w, s1, dev1, set1) →
      ∃ c1 j1 ops,
        TurnStepJoined driver tcpMem udpMem ts s0 dev0 set0 c0 j0 w ops s1 dev1 set1 c1 j1) :
    ∀ {control : Control}
      {joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses},
      Related s set control joined →
      ∃ control' joined' ops,
        UdpTurnTrace IS_IP driver tcpMem udpMem ts tcpDue s dev set control joined sent
          s' dev' set' control' joined' finalSent went ops := by
  intro control joined related
  obtain ⟨control', joined', ops, trace, _⟩ := udp_turn_run_lift_live run
    (fun _ _ _ _ _ => True) (fun rel _ step => by
      obtain ⟨c, j, ops, matched⟩ := liftStep rel step
      exact ⟨c, j, ops, matched, True.intro⟩) related True.intro
  exact ⟨control', joined', ops, trace⟩

end TurnTraces

#print axioms TransportStep.post_related
#print axioms TurnStepJoined.ops_nil_iff
#print axioms tcp_turn_trace_to_run
#print axioms udp_turn_trace_to_run
#print axioms tcp_turn_trace_sent_flag
#print axioms udp_turn_trace_sent_flag
#print axioms tcp_turn_trace_related
#print axioms udp_turn_trace_related
#print axioms tcp_turn_of_trace
#print axioms udp_turn_of_trace
#print axioms tcp_turn_run_lift_live
#print axioms udp_turn_run_lift_live
#print axioms tcp_turn_run_lift
#print axioms udp_turn_run_lift

end StackGlue.Poll
