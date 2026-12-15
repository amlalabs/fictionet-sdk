import StackProofs.Top.Glue.PollTransportChoice
import StackProofs.Top.Glue.PollTcpEgressConcreteSteps

/-! A prepared TCP segment fixes its turn before any network action. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
open fictionet_interface_packets (Frame)
open StackDriven.Prepare (networkTakes)
open StackGlue (tcpLayer udp_after_preference)
open Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "rowOps" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-- When TCP has an offer, its step has the same output with TCP already selected. -/
theorem tcp_step_with_preferred_turn (isIp : Bool) (driver : device.Device D)
    (s : iface.InterfaceOf R MB) (now : time.Instant) (dev : D)
    (set : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr)
    {offer : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {next : fictionet_layer_tcp.Tcp TM B G C O}
    (ready : (StackGlue.tcpLayer Tcp).prepare set.tcp.host s.stack.last_now =
      ok (some offer, next)) :
    iface.egress.InterfaceOf.tcp_step isIp driver tcp udp
      { s with stack := { s.stack with turn := .First } } now dev set =
    iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev set := by
  have read : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      Tcp set.tcp.host s.stack.last_now = ok (some offer, next) := ready
  have ip : tx.Stack.prepare_tcp_ip Tcp { s.stack with turn := .First } set.tcp.host =
      tx.Stack.prepare_tcp_ip Tcp s.stack set.tcp.host := by
    unfold tx.Stack.prepare_tcp_ip
    dsimp only
    simp only [read, bind_ok, uncurry_apply_pair]
  have eth : tx.Stack.prepare_tcp_eth Tcp { s.stack with turn := .First } set.tcp.host =
      tx.Stack.prepare_tcp_eth Tcp s.stack set.tcp.host := by
    unfold tx.Stack.prepare_tcp_eth
    dsimp only
    simp only [read, bind_ok, uncurry_apply_pair]
  cases s
  cases isIp <;> simp only [iface.egress.InterfaceOf.tcp_step, Bool.false_eq_true, ↓reduceIte, ip, eth]

private theorem tcp_step_nothing_of_prepare (isIp : Bool)
    (s : iface.InterfaceOf R MB) (dev : D)
    (set : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr)
    {next : fictionet_layer_tcp.Tcp TM B G C O}
    (idle : (tcpLayer Tcp).prepare set.tcp.host s.stack.last_now = ok (none, next)) :
    iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev set =
      ok (.Nothing, s, dev, { set with tcp := { set.tcp with host := next } }) := by
  have read : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      Tcp set.tcp.host s.stack.last_now = ok (none, next) := idle
  cases isIp with
  | true =>
    simp only [iface.egress.InterfaceOf.tcp_step, ↓reduceIte, tx.Stack.prepare_tcp_ip,
      read, bind_ok, uncurry_apply_pair]
  | false =>
    simp only [iface.egress.InterfaceOf.tcp_step, Bool.false_eq_true, ↓reduceIte,
      tx.Stack.prepare_tcp_eth, read, bind_ok, uncurry_apply_pair]

/-- The live facts of a TCP step read the component states and device. -/
theorem TcpStepLiveAt.chooseTransport
    {isIp : Bool}
    {tcpLogsTy tcpHistTy ipLogsTy ipHistTy linkLogsTy linkHistTy : Type}
    {tcpRel : fictionet_layer_tcp.Tcp TM B G C O → tcpLogsTy → tcpHistTy → Prop}
    {ipRel : StackDriven.IpState R MB → ipLogsTy → ipHistTy → Prop}
    {linkRel : StackDriven.LinkState → linkLogsTy → linkHistTy → Prop}
    {s : State} (live : TcpStepLiveAt driver now isIp tcpRel ipRel linkRel s)
    (turn : layer.Turn) :
    TcpStepLiveAt driver now isIp tcpRel ipRel linkRel (s.chooseTransport turn) where
  medium := live.medium
  tcpLive := live.tcpLive
  ipLive := live.ipLive
  linkLive := live.linkLive
  bareLive := fun h => by
    obtain ⟨own, ip⟩ := live.bareLive h
    exact ⟨⟨own.link_due, own.link_clock, own.ip_fits_link, own.ip_clock⟩, ip⟩
  ethLive := live.ethLive
  deviceSize := live.deviceSize

/-- Replay active TCP when native poll skipped UDP, framing the exact UDP state. -/
theorem tcp_active_step_after_udp_skip
    {isIp : Bool} {before : Point} {nativeStart out : State} {went : iface.Went}
    {networkPending : layer.Pending (Frame U32)}
    {TEv TF TU TW TN TQ TA : Type} {tcpApi : Api (fictionet_layer_tcp.Tcp TM B G C O) TQ TA}
    {tcpRfc : Machines.Rfc TEv TF TU TW TN}
    {tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSizedDown ipWait ipArrival}
    {LE LF LU LW LN LQ LA : Type} {linkApi : Api StackDriven.LinkState LQ LA}
    {linkRfc : Machines.Rfc LE LF LU LW LN}
    {linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown}
    (specs : TcpStepSpecs (R := R) (MB := MB) tcp isIp tcpApi tcpRfc
      (tcpReading := tcpReading) (tcpBound := tcpBound) (tcpBack := tcpBack)
      (tcpBackUp := tcpBackUp) (tcpRel := tcpRel) (tcpSized := tcpSized)
      (tcpSizedDown := tcpSizedDown) (tcpWait := tcpWait) (tcpArrival := tcpArrival)
      ipApi ipRfc (ipReading := ipReading) (ipBound := ipBound) (ipBack := ipBack)
      (ipBackUp := ipBackUp) (ipRel := ipRel) (ipSizedDown := ipSizedDown)
      (ipWait := ipWait) (ipArrival := ipArrival)
      linkApi linkRfc (linkReading := linkReading) (linkBound := linkBound)
      (linkBack := linkBack) (linkBackUp := linkBackUp) (linkRel := linkRel)
      (linkSized := linkSized) (linkSizedDown := linkSizedDown))
    (live : TcpStepLiveAt driver now isIp tcpRel ipRel linkRel nativeStart)
    (beforeRelated : RelatedByRows rowOps before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (clockEq : nativeStart.ifaceState.stack.last_now = before.concrete.ifaceState.stack.last_now)
    (deviceEq : nativeStart.dev = before.concrete.dev)
    (facadeEq : nativeStart.ifaceState =
      { before.concrete.ifaceState with stack := nativeStart.ifaceState.stack })
    (tcpSame : nativeStart.sockets.tcp.host = before.concrete.sockets.tcp.host)
    (udpSame : nativeStart.sockets.udp.udp = before.concrete.sockets.udp.udp)
    (quiet : (networkTakes R MB).LayerInst.prepare
      (joinedView before.concrete.ifaceState before.concrete.sockets before.control).lower
      nativeStart.ifaceState.stack.last_now =
      ok (none, ⟨nativeStart.ifaceState.stack.link, nativeStart.ifaceState.stack.ip,
        networkPending⟩))
    (active : went ≠ .Nothing)
    (returned : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets = ok (went, out.toTuple)) :
    let selected := before.chooseTransport .First
    ∃ control joined ops,
      TurnStepJoinedByRows driver tcp udp now selected.concrete.ifaceState selected.concrete.dev
        selected.concrete.sockets selected.control selected.joined went ops
        out.ifaceState out.dev out.sockets control joined := by
  obtain ⟨_, _, tcpLive⟩ := live.tcpLive
  obtain ⟨offer, next, _, prepared, _, _, _, _⟩ :=
    specs.tcpSpec.prepare nativeStart.ifaceState.stack.last_now tcpLive
  cases offer with
  | none =>
    have idle := tcp_step_nothing_of_prepare (driver := driver) (now := now) (udp := udp)
      isIp nativeStart.ifaceState nativeStart.dev nativeStart.sockets prepared
    exact (active (congrArg Prod.fst (Library.ok_inj (returned.symm.trans idle)))).elim
  | some offer =>
    have selected := tcp_step_with_preferred_turn (udp := udp) isIp driver
      nativeStart.ifaceState now nativeStart.dev nativeStart.sockets prepared
    have facade : (nativeStart.chooseTransport .First).ifaceState =
        { (before.chooseTransport .First).concrete.ifaceState with
          stack := (nativeStart.chooseTransport .First).ifaceState.stack } := by
      exact congrArg (fun s : iface.InterfaceOf R MB =>
        { s with stack := { nativeStart.ifaceState.stack with turn := .First } }) facadeEq
    exact tcp_active_step_by_rows (before := before.chooseTransport .First)
      (nativeStart := nativeStart.chooseTransport .First)
      (idleUdp := before.concrete.sockets.udp.udp) specs (live.chooseTransport .First)
      (beforeRelated.chooseTransport .First) rfl clockEq deviceEq facade tcpSame
      (fun impossible => nomatch impossible) udpSame quiet active (selected.trans returned)

#print axioms tcp_step_with_preferred_turn
#print axioms tcp_active_step_after_udp_skip

end StackGlue.Poll
