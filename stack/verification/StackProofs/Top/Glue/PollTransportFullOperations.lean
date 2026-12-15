import StackProofs.Top.Glue.PollTcpFullOperations
import StackProofs.Top.Glue.PollUdpFullOperations
import StackProofs.Top.Glue.PollLayerLiveHistoryParametric
import StackProofs.Top.Glue.PollTurnTrace
import StackProofs.Top.Glue.PollUdpFallback

/-! Unified native `.Full` transport operations across TCP and UDP on Bare IP
and Ethernet: device-denial receipts, `DeviceTransmitExact` compatibility,
lower-prepare-free `LayerStatesLive` + `Related` + pending-transport
preservation, and lifting to existing quiet-lower `TransportStep` denial replay. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open fictionet_interface_datagrams (IpSend)
open fictionet_interface_packets (Frame)
open Machines Machines.Calls Machines.Storage
open StackDriven.Prepare (ipLayer ipTakes ipLearns linkTakes linkTold networkTakes transportsTakes ifacePrepare)
open StackEffect.Tx (ipMem linkMem)
open StackGlue (tcpLayer udpLayer)
open StackHeadlineJoin (ipUpRouted ipUpRouted_total)

set_option autoImplicit false

namespace StackGlue.Poll

section UnifiedFullOps

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

/-- Unified native operation decomposition for a `.Full` transport step
(`InterfaceOf.tcp_step` or `InterfaceOf.udp_step`) on Bare IP (`isIp = true`)
or Ethernet (`isIp = false`), with zero extra lower-prepare or quiet premise. -/
inductive TransportFullOps (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s s' : iface.InterfaceOf R MB) (ts : time.Instant) (dev dev' : D)
    (set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) : Prop
  | tcp (ops : TcpFullOps isIp driver tcp s s' ts dev dev' set set') :
      TransportFullOps isIp driver tcp udp s s' ts dev dev' set set'
  | udp (ops : UdpFullOps driver tcp udp isIp s s' ts dev dev' set set') :
      TransportFullOps isIp driver tcp udp s s' ts dev dev' set set'

variable {isIp : Bool} {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
variable {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}

/-- Extract the exact requested transmit length, `TransmitReceipt.denied`,
`LowerDeviceOutcome.denied`, zero-send `TxDeviceTrace`, original buffer return,
and common interface/stack frame from any `TransportFullOps`. -/
theorem transport_step_full_tx_trace_and_outcome
    (ops : TransportFullOps isIp driver tcp udp s s' ts dev dev' set set') :
    ∃ (reqLen : Usize) (lentBack : Option (Slice U8) → D)
      (raw : Option (Slice U8)) (rawBack : Option (Slice U8) → D),
      iface.egress.lent driver dev ts reqLen = ok (none, lentBack) ∧
      TransmitReceipt driver dev ts reqLen none lentBack ∧
      driver.transmit dev ts reqLen = ok (raw, rawBack) ∧
      (raw = none ∨ ∃ buf, raw = some buf ∧ buf.len < reqLen) ∧
      lentBack = (fun _ => rawBack raw) ∧
      dev' = rawBack raw ∧
      LowerDeviceOutcome driver ts dev .Full none dev' ∧
      TxDeviceTrace driver ts dev [] dev' ∧
      s'.now = s.now ∧
      s'.cx = s.cx ∧
      s'.changed = s.changed ∧
      s'.stack.last_now = s.stack.last_now ∧
      s'.stack.ip = s.stack.ip ∧
      s'.stack.link_due = s.stack.link_due := by
  cases ops with
  | tcp hTcp =>
    cases hTcp with
    | bareIp _ _ _ total _ lentBack raw rawBack _ _ _ _ _ _ _ _
        hLent hReceipt hTransmit hUnavailable hBack hDev hOutcome hTxTrace hState _ =>
      subst hState
      exact ⟨total, lentBack, raw, rawBack, hLent, hReceipt, hTransmit, hUnavailable,
        hBack, hDev, hOutcome, hTxTrace, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | ethernet _ _ _ _ _ _ _ _ total _ lentBack raw rawBack _ _ _ _ _ _ _ _ _ _ _ _ _ _
        hLent hReceipt hTransmit hUnavailable hBack hDev hOutcome hTxTrace hState _ =>
      subst hState
      exact ⟨if total < MIN_FRAME then MIN_FRAME else total, lentBack, raw, rawBack,
        hLent, hReceipt, hTransmit, hUnavailable, hBack, hDev, hOutcome, hTxTrace,
        rfl, rfl, rfl, rfl, rfl, rfl⟩
  | udp hUdp =>
    cases hUdp with
    | bareIp _ _ _ total _ lentBack raw rawBack _ _ _ _ _ _ _ _ _
        hLent hReceipt hTransmit hUnavailable hBack hDev hTxTrace hOutcome hState _ =>
      subst hState
      exact ⟨total, lentBack, raw, rawBack, hLent, hReceipt, hTransmit, hUnavailable,
        hBack, hDev, hOutcome, hTxTrace, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | ethernet _ _ _ _ _ _ total _ lentBack raw rawBack _ _ _ _ _ _ _ _ _ _ _ _ _
        hLent hReceipt hTransmit hUnavailable hBack hDev hTxTrace hOutcome hState _ =>
      subst hState
      exact ⟨if total < MIN_FRAME then MIN_FRAME else total, lentBack, raw, rawBack,
        hLent, hReceipt, hTransmit, hUnavailable, hBack, hDev, hOutcome, hTxTrace,
        rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Explicit split of every `.Full` transport step into the two `lent` denial
cases: absent transmit grant (`none`, returning `back none`) or short original
grant (`some buf` with `buf.len < reqLen`, returning `back (some buf)`). -/
theorem transport_full_denial_cases
    (ops : TransportFullOps isIp driver tcp udp s s' ts dev dev' set set') :
    (∃ reqLen back,
      driver.transmit dev ts reqLen = ok (none, back) ∧
      dev' = back none ∧
      TxDeviceTrace driver ts dev [] dev') ∨
    (∃ reqLen buf back,
      driver.transmit dev ts reqLen = ok (some buf, back) ∧
      buf.len < reqLen ∧
      dev' = back (some buf) ∧
      TxDeviceTrace driver ts dev [] dev') := by
  obtain ⟨reqLen, _, raw, rawBack, _, _, hTransmit, hUnavailable, _, hDev, _, hTxTrace, _⟩ :=
    transport_step_full_tx_trace_and_outcome ops
  rcases hUnavailable with rfl | ⟨buf, rfl, hShort⟩
  · exact Or.inl ⟨reqLen, rawBack, hTransmit, hDev, hTxTrace⟩
  · exact Or.inr ⟨reqLen, buf, rawBack, hTransmit, hShort, hDev, hTxTrace⟩

/-- `DeviceTransmitExact` compatibility for `.Full`: an adequate transmit grant
(`reqLen ≤ buf.len`) has exact length `buf.len = reqLen` and cannot produce a
`lent` denial, while both absent (`none`) and short (`buf.len < reqLen`) grants
remain valid `.Full` denials returning the original grant untouched. -/
theorem transport_full_compatible_with_deviceTransmitExact
    (deviceExact : DeviceTransmitExact driver dev ts)
    (ops : TransportFullOps isIp driver tcp udp s s' ts dev dev' set set') :
    (∃ reqLen raw rawBack,
      driver.transmit dev ts reqLen = ok (raw, rawBack) ∧
      (raw = none ∨ ∃ buf, raw = some buf ∧ buf.len < reqLen) ∧
      (∀ buf, raw = some buf → buf.len < reqLen ∧ ¬ reqLen ≤ buf.len) ∧
      dev' = rawBack raw ∧
      TxDeviceTrace driver ts dev [] dev') ∧
    (∀ reqLen buf back lentBack,
      driver.transmit dev ts reqLen = ok (some buf, back) →
      reqLen ≤ buf.len →
      buf.len = reqLen ∧ iface.egress.lent driver dev ts reqLen ≠ ok (none, lentBack)) := by
  obtain ⟨reqLen, _, raw, rawBack, _, _, hTransmit, hUnavailable, _, hDev, _, hTxTrace, _⟩ :=
    transport_step_full_tx_trace_and_outcome ops
  refine ⟨⟨reqLen, raw, rawBack, hTransmit, hUnavailable, ?_, hDev, hTxTrace⟩, ?_⟩
  · intro buf hSome
    rcases hUnavailable with hNone | ⟨buf', hEq, hShort⟩
    · rw [hNone] at hSome; cases hSome
    · rw [hEq] at hSome; cases hSome
      exact ⟨hShort, not_le_of_gt hShort⟩
  · intro len buf back lentBack hGrant hEnough
    refine ⟨deviceExact hGrant hEnough, fun hDenied => ?_⟩
    have hLent := lent_granted driver dev ts len buf back hGrant hEnough
    rw [hDenied] at hLent
    cases (Library.ok_pair_inj hLent).1

end UnifiedFullOps

section LiveHistoryFull

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst

variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ Q₃ A₃ Q₄ A₄ : Type}
variable {a₃ : Api (fictionet_layer_tcp.Tcp TM B G C O) Q₃ A₃}
variable {a₄ : Api (fictionet_layer_udp.Udp UM U P Rows Addr) Q₄ A₄}
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
variable {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
variable {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
variable {bk₂ : fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
variable {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
variable {sz₂ : fictionet_interface_datagrams.IpSend U32 Unit → Nat → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃} {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ Q₃ A₃} {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ → List (PollTcpEv Q₃ A₃) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄} {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ Q₄ A₄} {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List (PollUdpEv Q₄ A₄) → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}
variable {initial : Joined R MB TM UM B G C O U P Rows Addr}
variable {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
  r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
  r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}

private theorem layerStatesLive_of_header_and_upper_prepare
    {before : Layers} {tick : U64}
    {lowerPrepared : Network R MB}
    {upperPrepared : TransportPair TM UM B G C O U P Rows Addr}
    {unit : layer.Header (IpSend U32 Unit)}
    {outer : layer.Header fictionet_interface_frames.Device}
    {pending' : layer.Pending (IpSend U32 Unit)}
    (live : LayerStatesLive bundle before)
    (prepared : (transportsTakes Tcp Udp).LayerInst.prepare before.upper tick =
      ok (some unit, upperPrepared))
    (header : (networkTakes R MB).LayerInst.header before.lower unit.requested =
      ok (.Now outer, lowerPrepared)) :
    LayerStatesLive bundle ⟨lowerPrepared, upperPrepared, pending'⟩ := by
  have networkLaws := chain_lawful bundle.joini.toHeldLessons bundle.insideRetry bundle.resi
    bundle.m₁.lawful bundle.m₁.answers bundle.m₂.lawful bundle.p₂.ofRel
    (Nat.le_trans (Nat.le_add_right _ _) bundle.hb) bundle.hand₁
  have transportLaws := pair_lawful (num := ipUpRouted) bundle.m₃.lawful bundle.m₄.lawful
    (fun _ _ => rfl) (fun _ _ => rfl) ipUpRouted_total
  obtain ⟨H, lowerHistory, upperHistory, lowerLive, upperLive, linked, below, cameEq,
    down, out, above, lost, deferrals⟩ := live.outerInv
  obtain ⟨upperOffer, upperState, upperNext, ranPrepare, grewUpper, upperKept, _⟩ :=
    transportLaws.prepare tick trivial upperLive
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ranPrepare.symm.trans prepared)
  obtain ⟨lowerOffer, lowerState, ranHeader, lowerKept, _⟩ :=
    networkLaws.unlessoned.header unit.requested lowerLive
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ranHeader.symm.trans header)
  obtain ⟨nextHistory, _, linked', below', cameEq', down', out', above', lost', deferrals'⟩ :=
    chain_grown (GrownOnly.refl (P := False) (now := callTime tick) lowerHistory) grewUpper
      linked below cameEq down out above lost deferrals
  exact layerStatesLive_of_outerChainInv
    ⟨nextHistory, lowerHistory, upperNext, lowerKept, upperKept, linked', below', cameEq',
      down', out', above', lost', deferrals'⟩

private theorem tcp_upper_prepare_view {point : Point} {after : State} {control' : Control}
    {prepared : fictionet_layer_tcp.Tcp TM B G C O} {unit : layer.Header (IpSend U32 Unit)}
    (related : point.related) (first : point.concrete.ifaceState.stack.turn = .First)
    (hPrepare : (tcpLayer Tcp).prepare point.concrete.sockets.tcp.host
      point.concrete.ifaceState.stack.last_now = ok (some unit, prepared))
    (hTurn : after.ifaceState.stack.turn = .First)
    (hHolder : control'.holder = point.control.holder)
    (hTcp : after.sockets.tcp.host = prepared)
    (hUdp : after.sockets.udp.udp = point.concrete.sockets.udp.udp) :
    (transportsTakes Tcp Udp).LayerInst.prepare point.joined.upper
      point.concrete.ifaceState.stack.last_now =
      ok (some unit, (joinedView after.ifaceState after.sockets control').upper) := by
  rw [show point.joined = joinedView point.concrete.ifaceState point.concrete.sockets point.control from related]
  have hPair := StackGlue.pair_prepare_tcp_ready Tcp Udp
    point.concrete.sockets.tcp.host prepared point.concrete.sockets.udp.udp
    point.concrete.sockets.udp.udp .First point.control.holder
    point.concrete.ifaceState.stack.last_now unit hPrepare (fun h => by cases h)
  simpa only [joinedView, first, hTurn, hHolder, hTcp, hUdp, StackGlue.udp_after_preference] using hPair

private theorem udp_upper_prepare_view {point : Point} {after : State} {control' : Control}
    {prepared : fictionet_layer_udp.Udp UM U P Rows Addr} {unit : layer.Header (IpSend U32 Unit)}
    (related : point.related) (second : point.concrete.ifaceState.stack.turn = .Second)
    (hPrepare : (udpLayer Udp).prepare point.concrete.sockets.udp.udp
      point.concrete.ifaceState.stack.last_now = ok (some unit, prepared))
    (hTurn : after.ifaceState.stack.turn = .Second)
    (hHolder : control'.holder = point.control.holder)
    (hTcp : after.sockets.tcp.host = point.concrete.sockets.tcp.host)
    (hUdp : after.sockets.udp.udp = prepared) :
    (transportsTakes Tcp Udp).LayerInst.prepare point.joined.upper
      point.concrete.ifaceState.stack.last_now =
      ok (some unit, (joinedView after.ifaceState after.sockets control').upper) := by
  rw [show point.joined = joinedView point.concrete.ifaceState point.concrete.sockets point.control from related]
  have hPair := StackGlue.pair_prepare_udp_ready Tcp Udp
    point.concrete.sockets.tcp.host point.concrete.sockets.tcp.host
    point.concrete.sockets.udp.udp prepared .Second point.control.holder
    point.concrete.ifaceState.stack.last_now unit hPrepare (fun h => by cases h)
  simpa only [joinedView, second, hTurn, hHolder, hTcp, hUdp, StackGlue.tcp_after_preference] using hPair

/-- A bare-IP TCP `.Full` step with TCP selected preserves `LayerStatesLive`,
`Related`, the pending transport offer, and `TxDeviceTrace []` directly from
the native step with zero extra lower-prepare or quiet premise. -/
theorem bare_tcp_full_preserves_layerStatesLive
    {point : Point} {after : State} {ipCfg e4 e6 g4 g6 q}
    (live : LayerStatesLive bundle point.joined)
    (related : point.related)
    (first : point.concrete.ifaceState.stack.turn = .First)
    (medium : point.concrete.ifaceState.stack.link.medium = .Ip)
    (own : StackDriven.Own
      (⟨point.concrete.ifaceState.stack, ⟨point.concrete.sockets.tcp.host, point.concrete.sockets.udp.udp⟩⟩ :
        StackDriven.State R MB TM B G C O UM U P Rows Addr))
    (ipInv : IpLayerSend.IpInv (ipMem R MB) ipCfg e4 e6 g4 g6 point.concrete.ifaceState.stack.ip q)
    (full : iface.egress.InterfaceOf.tcp_step true driver tcp udp point.concrete.ifaceState now
      point.concrete.dev point.concrete.sockets = ok (.Full, after.toTuple)) :
    ∃ (unit : layer.Header (IpSend U32 Unit))
      (header : layer.Header (Frame U32))
      (total : Usize) (lentBack : Option (Slice U8) → D)
      (raw : Option (Slice U8)) (rawBack : Option (Slice U8) → D),
      let control' : Control := { point.control with transportPending := .Upper header.len unit.requested total }
      let joined' : Layers := joinedView after.ifaceState after.sockets control'
      (transportsTakes Tcp Udp).LayerInst.prepare point.joined.upper
        point.concrete.ifaceState.stack.last_now = ok (some unit, joined'.upper) ∧
      (networkTakes R MB).LayerInst.header point.joined.lower unit.requested =
        ok (.Now ⟨header.len, (), 0#usize⟩, joined'.lower) ∧
      header.len + unit.len = ok total ∧
      LayerStatesLive bundle joined' ∧
      Related after.ifaceState after.sockets control' joined' ∧
      TransmitReceipt driver point.concrete.dev now total none lentBack ∧
      driver.transmit point.concrete.dev now total = ok (raw, rawBack) ∧
      (raw = none ∨ ∃ buf, raw = some buf ∧ buf.len < total) ∧
      after.dev = rawBack raw ∧
      TxDeviceTrace driver now point.concrete.dev [] after.dev := by
  obtain ⟨unit, header, total, prepared, lentBack, raw, rawBack,
    hPrepare, _, _, hIpHeader, hIpLeast, hEnabled, hTotal, _, _, hReceipt,
    hTransmit, hUnavailable, _, hDev, _, hTxTrace, hState, hSockets⟩ :=
    tcp_ip_step_full_operations driver tcp udp full
  have hNetHdr := tcp_ip_step_full_network_header point.control.networkPending
    medium hIpHeader hIpLeast hEnabled (bare_ip_offer_fits_link own medium ipInv hIpHeader)
  have hUpperPrep := tcp_upper_prepare_view (udp := udp) (after := after)
    (control' := { point.control with transportPending := .Upper header.len unit.requested total })
    related first hPrepare (by simp only [hState]) rfl (by simp only [hSockets]) (by simp only [hSockets])
  have hLowerHdr : (networkTakes R MB).LayerInst.header point.joined.lower unit.requested =
      ok (.Now ⟨header.len, (), 0#usize⟩, (joinedView after.ifaceState after.sockets
        { point.control with transportPending := .Upper header.len unit.requested total }).lower) := by
    rw [show point.joined = joinedView point.concrete.ifaceState point.concrete.sockets point.control from related]
    simpa only [joinedView, hState] using hNetHdr
  exact ⟨unit, header, total, lentBack, raw, rawBack, hUpperPrep, hLowerHdr, hTotal,
    layerStatesLive_of_header_and_upper_prepare (pending' := .Upper header.len unit.requested total)
      live hUpperPrep hLowerHdr,
    rfl, hReceipt, hTransmit, hUnavailable, hDev, hTxTrace⟩

/-- An Ethernet TCP `.Full` step with TCP selected preserves `LayerStatesLive`,
`Related`, the pending transport offer, and `TxDeviceTrace []` directly from
the native step with zero extra lower-prepare or quiet premise. -/
theorem eth_tcp_full_preserves_layerStatesLive
    {point : Point} {after : State}
    (live : LayerStatesLive bundle point.joined)
    (related : point.related)
    (first : point.concrete.ifaceState.stack.turn = .First)
    (medium : point.concrete.ifaceState.stack.link.medium = .Ethernet)
    (full : iface.egress.InterfaceOf.tcp_step false driver tcp udp point.concrete.ifaceState now
      point.concrete.dev point.concrete.sockets = ok (.Full, after.toTuple)) :
    ∃ (unit : layer.Header (IpSend U32 Unit))
      (header : layer.Header (Frame U32))
      (hdrLen total : Usize) (lentBack : Option (Slice U8) → D)
      (raw : Option (Slice U8)) (rawBack : Option (Slice U8) → D),
      let frameLen := if total < MIN_FRAME then MIN_FRAME else total
      let control' : Control := { point.control with transportPending := .Upper hdrLen unit.requested total }
      let joined' : Layers := joinedView after.ifaceState after.sockets control'
      (transportsTakes Tcp Udp).LayerInst.prepare point.joined.upper
        point.concrete.ifaceState.stack.last_now = ok (some unit, joined'.upper) ∧
      (networkTakes R MB).LayerInst.header point.joined.lower unit.requested =
        ok (.Now ⟨hdrLen, (), MIN_FRAME⟩, joined'.lower) ∧
      HEADER + header.len = ok hdrLen ∧
      hdrLen + unit.len = ok total ∧
      LayerStatesLive bundle joined' ∧
      Related after.ifaceState after.sockets control' joined' ∧
      TransmitReceipt driver point.concrete.dev now frameLen none lentBack ∧
      driver.transmit point.concrete.dev now frameLen = ok (raw, rawBack) ∧
      (raw = none ∨ ∃ buf, raw = some buf ∧ buf.len < frameLen) ∧
      after.dev = rawBack raw ∧
      TxDeviceTrace driver now point.concrete.dev [] after.dev := by
  obtain ⟨unit, header, mac, linkNext, linkLen, linkLeast, hdrLen, total, prepared,
    lentBack, raw, rawBack, hPrepare, _, _, hIpHeader, hIpLeast, _, _, hPrepHdr,
    _, _, _, hHdrLen, hTotal, _, _, hReceipt, hTransmit, hUnavailable, _, hDev, _,
    hTxTrace, hState, hSockets⟩ :=
    tcp_eth_step_full_operations driver tcp udp full
  obtain ⟨_, _, hNetHdr⟩ := tcp_eth_step_full_network_header point.control.networkPending
    medium hIpHeader hIpLeast hPrepHdr hHdrLen
  have hUpperPrep := tcp_upper_prepare_view (udp := udp) (after := after)
    (control' := { point.control with transportPending := .Upper hdrLen unit.requested total })
    related first hPrepare (by simp only [hState]) rfl (by simp only [hSockets]) (by simp only [hSockets])
  have hLowerHdr : (networkTakes R MB).LayerInst.header point.joined.lower unit.requested =
      ok (.Now ⟨hdrLen, (), MIN_FRAME⟩, (joinedView after.ifaceState after.sockets
        { point.control with transportPending := .Upper hdrLen unit.requested total }).lower) := by
    rw [show point.joined = joinedView point.concrete.ifaceState point.concrete.sockets point.control from related]
    simpa only [joinedView, hState] using hNetHdr
  exact ⟨unit, header, hdrLen, total, lentBack, raw, rawBack, hUpperPrep, hLowerHdr, hHdrLen, hTotal,
    layerStatesLive_of_header_and_upper_prepare (pending' := .Upper hdrLen unit.requested total)
      live hUpperPrep hLowerHdr,
    rfl, hReceipt, hTransmit, hUnavailable, hDev, hTxTrace⟩

/-- A bare-IP UDP `.Full` step with UDP selected preserves `LayerStatesLive`,
`Related`, the pending transport offer, and `TxDeviceTrace []` directly from
the native step with zero extra lower-prepare or quiet premise. -/
theorem bare_udp_full_preserves_layerStatesLive
    {point : Point} {after : State} {ipCfg e4 e6 g4 g6 q}
    (live : LayerStatesLive bundle point.joined)
    (related : point.related)
    (second : point.concrete.ifaceState.stack.turn = .Second)
    (medium : point.concrete.ifaceState.stack.link.medium = .Ip)
    (own : StackDriven.Own
      (⟨point.concrete.ifaceState.stack, ⟨point.concrete.sockets.tcp.host, point.concrete.sockets.udp.udp⟩⟩ :
        StackDriven.State R MB TM B G C O UM U P Rows Addr))
    (ipInv : IpLayerSend.IpInv (ipMem R MB) ipCfg e4 e6 g4 g6 point.concrete.ifaceState.stack.ip q)
    (full : iface.egress.InterfaceOf.udp_step true driver tcp udp point.concrete.ifaceState now
      point.concrete.dev point.concrete.sockets = ok (.Full, after.toTuple)) :
    ∃ (unit : layer.Header (IpSend U32 Unit))
      (header : layer.Header (Frame U32))
      (total : Usize) (lentBack : Option (Slice U8) → D)
      (raw : Option (Slice U8)) (rawBack : Option (Slice U8) → D),
      let control' : Control := { point.control with transportPending := .Upper header.len unit.requested total }
      let joined' : Layers := joinedView after.ifaceState after.sockets control'
      (transportsTakes Tcp Udp).LayerInst.prepare point.joined.upper
        point.concrete.ifaceState.stack.last_now = ok (some unit, joined'.upper) ∧
      (networkTakes R MB).LayerInst.header point.joined.lower unit.requested =
        ok (.Now ⟨header.len, (), 0#usize⟩, joined'.lower) ∧
      header.len + unit.len = ok total ∧
      LayerStatesLive bundle joined' ∧
      Related after.ifaceState after.sockets control' joined' ∧
      TransmitReceipt driver point.concrete.dev now total none lentBack ∧
      driver.transmit point.concrete.dev now total = ok (raw, rawBack) ∧
      (raw = none ∨ ∃ buf, raw = some buf ∧ buf.len < total) ∧
      after.dev = rawBack raw ∧
      TxDeviceTrace driver now point.concrete.dev [] after.dev := by
  obtain ⟨unit, header, total, prepared, lentBack, raw, rawBack,
    hPrepare, _, _, _, hIpHeader, hIpLeast, hEnabled, hTotal, _, _, hReceipt,
    hTransmit, hUnavailable, _, hDev, hTxTrace, _, hState, hSockets⟩ :=
    udp_ip_step_full_operations driver tcp udp full
  have hNetHdr := udp_ip_step_full_network_header point.control.networkPending
    medium hIpHeader hIpLeast hEnabled (bare_ip_offer_fits_link own medium ipInv hIpHeader)
  have hUpperPrep := udp_upper_prepare_view (tcp := tcp) (after := after)
    (control' := { point.control with transportPending := .Upper header.len unit.requested total })
    related second hPrepare (by simp only [hState]) rfl (by simp only [hSockets]) (by simp only [hSockets])
  have hLowerHdr : (networkTakes R MB).LayerInst.header point.joined.lower unit.requested =
      ok (.Now ⟨header.len, (), 0#usize⟩, (joinedView after.ifaceState after.sockets
        { point.control with transportPending := .Upper header.len unit.requested total }).lower) := by
    rw [show point.joined = joinedView point.concrete.ifaceState point.concrete.sockets point.control from related]
    simpa only [joinedView, hState] using hNetHdr
  exact ⟨unit, header, total, lentBack, raw, rawBack, hUpperPrep, hLowerHdr, hTotal,
    layerStatesLive_of_header_and_upper_prepare (pending' := .Upper header.len unit.requested total)
      live hUpperPrep hLowerHdr,
    rfl, hReceipt, hTransmit, hUnavailable, hDev, hTxTrace⟩

/-- An Ethernet UDP `.Full` step with UDP selected preserves `LayerStatesLive`,
`Related`, the pending transport offer, and `TxDeviceTrace []` directly from
the native step with zero extra lower-prepare or quiet premise. -/
theorem eth_udp_full_preserves_layerStatesLive
    {point : Point} {after : State}
    (live : LayerStatesLive bundle point.joined)
    (related : point.related)
    (second : point.concrete.ifaceState.stack.turn = .Second)
    (medium : point.concrete.ifaceState.stack.link.medium = .Ethernet)
    (full : iface.egress.InterfaceOf.udp_step false driver tcp udp point.concrete.ifaceState now
      point.concrete.dev point.concrete.sockets = ok (.Full, after.toTuple)) :
    ∃ (unit : layer.Header (IpSend U32 Unit))
      (header : layer.Header (Frame U32))
      (hdrLen total : Usize) (lentBack : Option (Slice U8) → D)
      (raw : Option (Slice U8)) (rawBack : Option (Slice U8) → D),
      let frameLen := if total < MIN_FRAME then MIN_FRAME else total
      let control' : Control := { point.control with transportPending := .Upper hdrLen unit.requested total }
      let joined' : Layers := joinedView after.ifaceState after.sockets control'
      (transportsTakes Tcp Udp).LayerInst.prepare point.joined.upper
        point.concrete.ifaceState.stack.last_now = ok (some unit, joined'.upper) ∧
      (networkTakes R MB).LayerInst.header point.joined.lower unit.requested =
        ok (.Now ⟨hdrLen, (), MIN_FRAME⟩, joined'.lower) ∧
      HEADER + header.len = ok hdrLen ∧
      hdrLen + unit.len = ok total ∧
      LayerStatesLive bundle joined' ∧
      Related after.ifaceState after.sockets control' joined' ∧
      TransmitReceipt driver point.concrete.dev now frameLen none lentBack ∧
      driver.transmit point.concrete.dev now frameLen = ok (raw, rawBack) ∧
      (raw = none ∨ ∃ buf, raw = some buf ∧ buf.len < frameLen) ∧
      after.dev = rawBack raw ∧
      TxDeviceTrace driver now point.concrete.dev [] after.dev := by
  obtain ⟨unit, header, mac, linkNext, hdrLen, total, prepared, lentBack, raw, rawBack,
    linkLen, linkLeast, hPrepare, _, hIpHeader, hIpLeast, _, hPrepHdr, _, _,
    hHdrLen, hTotal, _, _, hReceipt, hTransmit, hUnavailable, _, hDev, hTxTrace, _,
    hState, hSockets⟩ :=
    udp_eth_step_full_operations driver tcp udp full
  obtain ⟨_, _, hNetHdr⟩ := udp_eth_step_full_network_header point.control.networkPending
    medium hIpHeader hIpLeast hPrepHdr hHdrLen
  have hUpperPrep := udp_upper_prepare_view (tcp := tcp) (after := after)
    (control' := { point.control with transportPending := .Upper hdrLen unit.requested total })
    related second hPrepare (by simp only [hState]) rfl (by simp only [hSockets]) (by simp only [hSockets])
  have hLowerHdr : (networkTakes R MB).LayerInst.header point.joined.lower unit.requested =
      ok (.Now ⟨hdrLen, (), MIN_FRAME⟩, (joinedView after.ifaceState after.sockets
        { point.control with transportPending := .Upper hdrLen unit.requested total }).lower) := by
    rw [show point.joined = joinedView point.concrete.ifaceState point.concrete.sockets point.control from related]
    simpa only [joinedView, hState] using hNetHdr
  exact ⟨unit, header, hdrLen, total, lentBack, raw, rawBack, hUpperPrep, hLowerHdr, hHdrLen, hTotal,
    layerStatesLive_of_header_and_upper_prepare (pending' := .Upper hdrLen unit.requested total)
      live hUpperPrep hLowerHdr,
    rfl, hReceipt, hTransmit, hUnavailable, hDev, hTxTrace⟩

end LiveHistoryFull

section QuietDenialReplay

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

private theorem ifacePrepare_upper_of_parts
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {joined : Joined R MB TM UM B G C O U P Rows Addr} {tick : U64}
    {lowerIdle lowerPrepared : Network R MB}
    {upperPrepared : TransportPair TM UM B G C O U P Rows Addr}
    {unit : layer.Header (IpSend U32 Unit)} {outer : layer.Header fictionet_interface_frames.Device}
    {total : Usize}
    (quiet : (networkTakes R MB).LayerInst.prepare joined.lower tick = ok (none, lowerIdle))
    (upperPrep : (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.prepare joined.upper tick =
      ok (some unit, upperPrepared))
    (netHeader : (networkTakes R MB).LayerInst.header lowerIdle unit.requested =
      ok (.Now outer, lowerPrepared))
    (totalAdd : outer.len + unit.len = ok total) :
    ifacePrepare tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst R MB joined tick =
      ok (some ⟨if total < outer.least then outer.least else total, outer.requested, 0#usize⟩,
        ⟨lowerPrepared, upperPrepared, .Upper outer.len unit.requested total⟩) := by
  cases joined with
  | mk jLower jUpper jPending =>
    unfold ifacePrepare layer.Chain.Insts.Fictionet_coreLayerLayer.prepare layer.prepare_through
    rw [quiet, bind_ok, uncurry_apply_pair, upperPrep, bind_ok, uncurry_apply_pair]
    change layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipTakes R MB) (ipLayer R MB)
      linkTakes linkTold (ipLearns R MB) lowerIdle unit.requested = _ at netHeader
    simp only [netHeader, bind_ok, uncurry_apply_pair, totalAdd]
    split <;> simp only [bind_ok, uncurry_apply_pair]

private theorem transportStep_full_of_parts
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {control : Control} {joined : Joined R MB TM UM B G C O U P Rows Addr}
    {nextInner : layer.Pending (Frame U32)} {unit : layer.Header (IpSend U32 Unit)}
    {outer : layer.Header fictionet_interface_frames.Device} {total reqLen : Usize}
    {raw : Option (Slice U8)} {rawBack : Option (Slice U8) → D}
    (related : Related s set control joined)
    (quiet : (networkTakes R MB).LayerInst.prepare
      ⟨s.stack.link, s.stack.ip, control.networkPending⟩ s.stack.last_now =
      ok (none, ⟨s.stack.link, s.stack.ip, nextInner⟩))
    (upperPrep : (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.prepare joined.upper s.stack.last_now =
      ok (some unit, (joinedView s' set' { control with
        networkPending := nextInner
        transportPending := .Upper outer.len unit.requested total }).upper))
    (netHeader : (networkTakes R MB).LayerInst.header
      ⟨s.stack.link, s.stack.ip, nextInner⟩ unit.requested =
      ok (.Now outer, ⟨s'.stack.link, s'.stack.ip, nextInner⟩))
    (totalAdd : outer.len + unit.len = ok total)
    (reqEq : (if total < outer.least then outer.least else total) = reqLen)
    (transmit : driver.transmit dev ts reqLen = ok (raw, rawBack))
    (unavail : raw = none ∨ ∃ buf, raw = some buf ∧ buf.len < reqLen)
    (devEq : dev' = rawBack raw) :
    ∃ control' joined',
      TransportStep driver tcp udp ts Related s dev set control joined
        .Full [] s' dev' set' control' joined' := by
  let control' : Control := { control with
    networkPending := nextInner
    transportPending := .Upper outer.len unit.requested total }
  let joined' : Joined R MB TM UM B G C O U P Rows Addr := joinedView s' set' control'
  have hQuiet : (networkTakes R MB).LayerInst.prepare joined.lower s.stack.last_now =
      ok (none, ⟨s.stack.link, s.stack.ip, nextInner⟩) := by
    rw [show joined = joinedView s set control from related]; exact quiet
  have hPrep := ifacePrepare_upper_of_parts hQuiet upperPrep netHeader totalAdd
  rw [reqEq] at hPrep
  have hJoinedEq : (⟨⟨s'.stack.link, s'.stack.ip, nextInner⟩, joined'.upper,
      .Upper outer.len unit.requested total⟩ : Joined R MB TM UM B G C O U P Rows Addr) = joined' := rfl
  rw [hJoinedEq] at hPrep
  rcases unavail with rfl | ⟨buf, rfl, hShort⟩
  · exact ⟨control', joined', .fullNone related hPrep transmit devEq rfl ⟨_, _, _, rfl⟩⟩
  · exact ⟨control', joined', .fullShort related hPrep transmit hShort devEq rfl ⟨_, _, _, rfl⟩⟩

private theorem tcp_pair_prepare_of_related
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : iface.InterfaceOf R MB}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {control control' : Control} {joined : Joined R MB TM UM B G C O U P Rows Addr}
    {prepared : fictionet_layer_tcp.Tcp TM B G C O} {unit : layer.Header (IpSend U32 Unit)}
    (related : Related s set control joined) (first : s.stack.turn = .First)
    (hPrepare : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare set.tcp.host
      s.stack.last_now = ok (some unit, prepared))
    (hTurn : s'.stack.turn = .First) (hHolder : control'.holder = control.holder)
    (hTcp : set'.tcp.host = prepared) (hUdp : set'.udp.udp = set.udp.udp) :
    (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.prepare joined.upper s.stack.last_now =
      ok (some unit, (joinedView s' set' control').upper) := by
  rw [show joined = joinedView s set control from related]
  have hPair := StackGlue.pair_prepare_tcp_ready tcp.fictionet_layer_tcpmemoryMemoryInst
    udp.fictionet_layer_udpmemoryMemoryInst set.tcp.host prepared set.udp.udp set.udp.udp
    .First control.holder s.stack.last_now unit hPrepare (fun h => by cases h)
  simpa only [joinedView, first, hTurn, hHolder, hTcp, hUdp, StackGlue.udp_after_preference] using hPair

private theorem udp_pair_prepare_of_related
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : iface.InterfaceOf R MB}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {control control' : Control} {joined : Joined R MB TM UM B G C O U P Rows Addr}
    {prepared : fictionet_layer_udp.Udp UM U P Rows Addr} {unit : layer.Header (IpSend U32 Unit)}
    (related : Related s set control joined) (second : s.stack.turn = .Second)
    (hPrepare : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare set.udp.udp
      s.stack.last_now = ok (some unit, prepared))
    (hTurn : s'.stack.turn = .Second) (hHolder : control'.holder = control.holder)
    (hTcp : set'.tcp.host = set.tcp.host) (hUdp : set'.udp.udp = prepared) :
    (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.prepare joined.upper s.stack.last_now =
      ok (some unit, (joinedView s' set' control').upper) := by
  rw [show joined = joinedView s set control from related]
  have hPair := StackGlue.pair_prepare_udp_ready tcp.fictionet_layer_tcpmemoryMemoryInst
    udp.fictionet_layer_udpmemoryMemoryInst set.tcp.host set.tcp.host set.udp.udp prepared
    .Second control.holder s.stack.last_now unit hPrepare (fun h => by cases h)
  simpa only [joinedView, second, hTurn, hHolder, hTcp, hUdp, StackGlue.tcp_after_preference] using hPair

/-- Lift any `.Full` `InterfaceOf.tcp_step` on Bare IP or Ethernet into the
existing `PollTurnTrace.TransportStep.{fullNone,fullShort}` denial replay when
a same-tick idle `networkTakes.prepare` witness is also supplied. -/
theorem tcp_step_full_to_transportStep_of_quiet
    (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {control : Control} {joined : Joined R MB TM UM B G C O U P Rows Addr}
    {nextInner : layer.Pending (Frame U32)}
    (related : Related s set control joined) (first : s.stack.turn = .First)
    (medium : s.stack.link.medium = if isIp then .Ip else .Ethernet)
    (bareFits : isIp = true → ∀ req header,
      (ipLayer R MB).header s.stack.ip req = ok (.Now header, s.stack.ip) →
      ¬ header.requested.bytes > LinkEffect.sendMtu s.stack.link header.requested.next_hop)
    (quiet : (networkTakes R MB).LayerInst.prepare
      ⟨s.stack.link, s.stack.ip, control.networkPending⟩ s.stack.last_now =
      ok (none, ⟨s.stack.link, s.stack.ip, nextInner⟩))
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s ts dev set =
      ok (.Full, s', dev', set')) :
    ∃ control' joined',
      TransportStep driver tcp udp ts Related s dev set control joined
        .Full [] s' dev' set' control' joined' := by
  cases isIp with
  | true =>
    obtain ⟨unit, header, total, prepared, _, raw, rawBack,
      hPrepare, _, _, hIpHeader, hIpLeast, hEnabled, hTotal, _, _, _,
      hTransmit, hUnavailable, _, hDev, _, _, hState, hSockets⟩ :=
      tcp_ip_step_full_operations driver tcp udp step
    have hMed : s.stack.link.medium = .Ip := by simpa only [↓reduceIte] using medium
    have hNetHdr := tcp_ip_step_full_network_header nextInner hMed hIpHeader hIpLeast
      hEnabled (bareFits rfl unit.requested header hIpHeader)
    exact transportStep_full_of_parts related quiet
      (tcp_pair_prepare_of_related related first hPrepare (by simp only [hState]) rfl
        (by simp only [hSockets]) (by simp only [hSockets]))
      (by simpa only [hState] using hNetHdr) hTotal
      (ite_eq_right (by intro h; scalar_tac)) hTransmit hUnavailable hDev
  | false =>
    obtain ⟨unit, header, mac, linkNext, linkLen, linkLeast, hdrLen, total, prepared,
      _, raw, rawBack, hPrepare, _, _, hIpHeader, hIpLeast, _, _, hPrepHdr,
      _, _, _, hHdrLen, hTotal, _, _, _, hTransmit, hUnavailable, _, hDev, _,
      _, hState, hSockets⟩ :=
      tcp_eth_step_full_operations driver tcp udp step
    have hMed : s.stack.link.medium = .Ethernet := by simpa only [Bool.false_eq_true, ↓reduceIte] using medium
    obtain ⟨_, _, hNetHdr⟩ := tcp_eth_step_full_network_header nextInner hMed hIpHeader
      hIpLeast hPrepHdr hHdrLen
    exact transportStep_full_of_parts related quiet
      (tcp_pair_prepare_of_related related first hPrepare (by simp only [hState]) rfl
        (by simp only [hSockets]) (by simp only [hSockets]))
      (by simpa only [hState] using hNetHdr) hTotal rfl hTransmit hUnavailable hDev

/-- Lift any `.Full` `InterfaceOf.udp_step` on Bare IP or Ethernet into the
existing `PollTurnTrace.TransportStep.{fullNone,fullShort}` denial replay when
a same-tick idle `networkTakes.prepare` witness is also supplied. -/
theorem udp_step_full_to_transportStep_of_quiet
    (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {control : Control} {joined : Joined R MB TM UM B G C O U P Rows Addr}
    {nextInner : layer.Pending (Frame U32)}
    (related : Related s set control joined) (second : s.stack.turn = .Second)
    (medium : s.stack.link.medium = if isIp then .Ip else .Ethernet)
    (bareFits : isIp = true → ∀ req header,
      (ipLayer R MB).header s.stack.ip req = ok (.Now header, s.stack.ip) →
      ¬ header.requested.bytes > LinkEffect.sendMtu s.stack.link header.requested.next_hop)
    (quiet : (networkTakes R MB).LayerInst.prepare
      ⟨s.stack.link, s.stack.ip, control.networkPending⟩ s.stack.last_now =
      ok (none, ⟨s.stack.link, s.stack.ip, nextInner⟩))
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s ts dev set =
      ok (.Full, s', dev', set')) :
    ∃ control' joined',
      TransportStep driver tcp udp ts Related s dev set control joined
        .Full [] s' dev' set' control' joined' := by
  cases isIp with
  | true =>
    obtain ⟨unit, header, total, prepared, _, raw, rawBack,
      hPrepare, _, _, _, hIpHeader, hIpLeast, hEnabled, hTotal, _, _, _,
      hTransmit, hUnavailable, _, hDev, _, _, hState, hSockets⟩ :=
      udp_ip_step_full_operations driver tcp udp step
    have hMed : s.stack.link.medium = .Ip := by simpa only [↓reduceIte] using medium
    have hNetHdr := udp_ip_step_full_network_header nextInner hMed hIpHeader hIpLeast
      hEnabled (bareFits rfl unit.requested header hIpHeader)
    exact transportStep_full_of_parts related quiet
      (udp_pair_prepare_of_related related second hPrepare (by simp only [hState]) rfl
        (by simp only [hSockets]) (by simp only [hSockets]))
      (by simpa only [hState] using hNetHdr) hTotal
      (ite_eq_right (by intro h; scalar_tac)) hTransmit hUnavailable hDev
  | false =>
    obtain ⟨unit, header, mac, linkNext, hdrLen, total, prepared, _, raw, rawBack,
      linkLen, linkLeast, hPrepare, _, hIpHeader, hIpLeast, _, hPrepHdr, _, _,
      hHdrLen, hTotal, _, _, _, hTransmit, hUnavailable, _, hDev, _, _,
      hState, hSockets⟩ :=
      udp_eth_step_full_operations driver tcp udp step
    have hMed : s.stack.link.medium = .Ethernet := by simpa only [Bool.false_eq_true, ↓reduceIte] using medium
    obtain ⟨_, _, hNetHdr⟩ := udp_eth_step_full_network_header nextInner hMed hIpHeader
      hIpLeast hPrepHdr hHdrLen
    exact transportStep_full_of_parts related quiet
      (udp_pair_prepare_of_related related second hPrepare (by simp only [hState]) rfl
        (by simp only [hSockets]) (by simp only [hSockets]))
      (by simpa only [hState] using hNetHdr) hTotal rfl hTransmit hUnavailable hDev

end QuietDenialReplay

#print axioms transport_step_full_tx_trace_and_outcome
#print axioms transport_full_denial_cases
#print axioms transport_full_compatible_with_deviceTransmitExact
#print axioms bare_tcp_full_preserves_layerStatesLive
#print axioms eth_tcp_full_preserves_layerStatesLive
#print axioms bare_udp_full_preserves_layerStatesLive
#print axioms eth_udp_full_preserves_layerStatesLive
#print axioms tcp_step_full_to_transportStep_of_quiet
#print axioms udp_step_full_to_transportStep_of_quiet

end StackGlue.Poll
