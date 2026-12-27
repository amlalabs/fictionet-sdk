import StackProofs.Top.Glue.BareNetwork
import LinkLayer.Effect.Header
import FictionetStack.Groups.tx_Stack_defer_tcp_eth
import FictionetStack.Groups.tx_transport_refusal
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.PrepareTcpEth
import FictionetStack.Groups.tx_Stack_prepare_tcp_eth

/-! # Preparing a TCP send
The pair takes TCP's offer directly on TCP's turn and after UDP's idle
writeback on UDP's turn. Ready Link/IP headers determine the device grant. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_link
open fictionet_interface_datagrams (IpSend)
open fictionet_interface_packets (Frame)

set_option autoImplicit false

namespace StackGlue

open StackDriven.Prepare (transportsTakes networkTakes ifacePrepare ipLayer ipTakes ipLearns linkTakes linkTold)
open StackEffect.Tx (ipMem linkMem)

variable {R MB : Usize} {T B G C O X U P D A : Type}

abbrev tcpLayer (tcp : fictionet_layer_tcp.memory.Memory T B G C O) :=
  fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal tcp

abbrev udpLayer (udp : fictionet_layer_udp.memory.Memory X U P D A) :=
  fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal udp

def udp_after_preference (turn : layer.Turn) (u idle : fictionet_layer_udp.Udp X U P D A) :
    fictionet_layer_udp.Udp X U P D A :=
  match turn with
  | .First => u
  | .Second => idle

variable (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
variable (udp : fictionet_layer_udp.memory.Memory X U P D A)

/-- The ready TCP offer selects TCP and retains UDP's idle writeback when UDP went first. -/
theorem pair_prepare_tcp_ready (t next : fictionet_layer_tcp.Tcp T B G C O)
    (u uIdle : fictionet_layer_udp.Udp X U P D A) (turn holder : layer.Turn) (now : U64)
    (offer : layer.Header (IpSend U32 Unit))
    (tcpReady : (tcpLayer tcp).prepare t now = ok (some offer, next))
    (udpIdle : turn = .Second → (udpLayer udp).prepare u now = ok (none, uIdle)) :
    (transportsTakes tcp udp).LayerInst.prepare
      ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL, turn, holder⟩ now =
      ok (some offer, ⟨next, fictionet_layer_tcp.PROTOCOL,
        (udp_after_preference turn u uIdle), fictionet_layer_udp.PROTOCOL, .First, holder⟩) := by
  unfold transportsTakes
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable]
  unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.prepare
  change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    tcp t now = _ at tcpReady
  cases turn
  · simp only [tcpReady, bind_ok, uncurry_apply_pair, ↓reduceIte, udp_after_preference]
  · have idle := udpIdle rfl
    change fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      udp u now = _ at idle
    simp only [idle, tcpReady, bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true, udp_after_preference]

/-- The fast path checks the destination family before accepting a ready IP header. -/
theorem tx_ip_header_from_ready (s : Stack R MB) (request : IpSend U32 Unit)
    (header : layer.Header (Frame U32)) (supported : Bool)
    (carried : Link.supports_family linkMem s.link request.destination = ok supported)
    (ipReady : (ipLayer R MB).header s.ip request = ok (.Now header, s.ip)) :
    tx.Stack.tx_ip_header { s with turn := .First } request =
      ok (if supported then .Now header else .Never .LocalNetwork) := by
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
    (ipMem R MB) s.ip request = _ at ipReady
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header at ipReady
  obtain ⟨_, read, equal⟩ := Library.bind_ok_inv ipReady
  obtain ⟨rfl, -⟩ := Library.ok_pair_inj equal
  have sameRequest : { request with options := () } = request := by
    have options : request.options = () := Subsingleton.elim _ _
    cases request
    cases options
    rfl
  unfold tx.Stack.tx_ip_header ipMem linkMem at *
  cases supported <;> simp only [carried, bind_ok, ↓reduceIte, sameRequest, read, Bool.false_eq_true]

/-- A ready IP answer on a supported family is the fast path's answer. -/
theorem tx_ip_header_now (s : Stack R MB) (request : IpSend U32 Unit)
    (header : layer.Header (Frame U32))
    (carried : Link.supports_family linkMem s.link request.destination = ok true)
    (ipReady : (ipLayer R MB).header s.ip request = ok (.Now header, s.ip)) :
    tx.Stack.tx_ip_header { s with turn := .First } request = ok (.Now header) := by
  exact tx_ip_header_from_ready s request header true carried ipReady

/-- The join offers the selected TCP packet with the network offset and grant length. -/
private theorem iface_prepare_tcp_ready_after_lower (s : Stack R MB)
    (t next : fictionet_layer_tcp.Tcp T B G C O) (u uIdle : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (startNetwork : _) (outer : layer.Pending (IpSend U32 Unit))
    (nextNetwork readyNetwork : _) (offer : layer.Header (IpSend U32 Unit))
    (header : layer.Header fictionet_interface_frames.Device) (total : Usize)
    (tcpReady : (tcpLayer tcp).prepare t s.last_now = ok (some offer, next))
    (udpIdle : s.turn = .Second → (udpLayer udp).prepare u s.last_now = ok (none, uIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare startNetwork s.last_now = ok (none, nextNetwork))
    (networkReady : (networkTakes R MB).LayerInst.header nextNetwork offer.requested =
      ok (.Now header, readyNetwork))
    (size : header.len + offer.len = ok total) :
    ifacePrepare tcp udp R MB
      ⟨startNetwork, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
        s.turn, holder⟩, outer⟩ s.last_now =
      ok (some ⟨(if total < header.least then header.least else total), header.requested, 0#usize⟩,
        ⟨readyNetwork, ⟨next, fictionet_layer_tcp.PROTOCOL, (udp_after_preference s.turn u uIdle),
          fictionet_layer_udp.PROTOCOL, .First, holder⟩, .Upper header.len offer.requested total⟩) := by
  have selected := pair_prepare_tcp_ready tcp udp t next u uIdle s.turn holder s.last_now offer tcpReady udpIdle
  unfold ifacePrepare layer.Chain.Insts.Fictionet_coreLayerLayer.prepare layer.prepare_through
  rw [quiet, bind_ok, uncurry_apply_pair, selected, bind_ok, uncurry_apply_pair]
  change layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipTakes R MB) (ipLayer R MB)
    linkTakes linkTold (ipLearns R MB) nextNetwork offer.requested = _ at networkReady
  simp only [networkReady, bind_ok, uncurry_apply_pair, size]
  split <;> simp only [bind_ok, uncurry_apply_pair]

/-- Bare IP uses the joined TCP choice, payload offset, and device grant. -/
theorem prepare_tcp_ip_ready_after_lower (s : Stack R MB)
    (t next : fictionet_layer_tcp.Tcp T B G C O) (u uIdle : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (startNetwork : _) (nextInner : layer.Pending (Frame U32))
    (outer : layer.Pending (IpSend U32 Unit)) (offer : layer.Header (IpSend U32 Unit))
    (header : layer.Header (Frame U32)) (total : Usize)
    (tcpReady : (tcpLayer tcp).prepare t s.last_now = ok (some offer, next))
    (udpIdle : s.turn = .Second → (udpLayer udp).prepare u s.last_now = ok (none, uIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare startNetwork s.last_now =
      ok (none, ⟨s.link, s.ip, nextInner⟩))
    (medium : s.link.medium = .Ip)
    (carried : Link.supports_family linkMem s.link offer.requested.destination = ok true)
    (ipReady : (ipLayer R MB).header s.ip offer.requested = ok (.Now header, s.ip))
    (enabled : ¬ LinkEffect.v6DisabledHop s.link header.requested.next_hop)
    (fits : ¬ header.requested.bytes > LinkEffect.sendMtu s.link header.requested.next_hop)
    (size : header.len + offer.len = ok total) (noPad : ¬ total < header.least) :
    tx.Stack.prepare_tcp_ip tcp s t =
      ok (.Emit ⟨header.len, total, offer.requested⟩, { s with turn := .First }, next) ∧
    ifacePrepare tcp udp R MB
      ⟨startNetwork, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
        s.turn, holder⟩, outer⟩ s.last_now =
      ok (some ⟨total, (), 0#usize⟩,
        ⟨⟨s.link, s.ip, nextInner⟩, ⟨next, fictionet_layer_tcp.PROTOCOL, (udp_after_preference s.turn u uIdle),
          fictionet_layer_udp.PROTOCOL, .First, holder⟩, .Upper header.len offer.requested total⟩) := by
  constructor
  · have answer := tx_ip_header_now s offer.requested header carried ipReady
    change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      tcp t s.last_now = _ at tcpReady
    exact (StackEffect.Tx.PrepareTcpIp.emit tcpReady ((StackEffect.Tx.tx_ip_header_turn _ .First _).symm.trans answer) size).run
  · have ready := bare_network_header s nextInner offer.requested header medium ipReady enabled fits
    have joined := iface_prepare_tcp_ready_after_lower tcp udp s t next u uIdle holder startNetwork outer _ _ offer _ total
      tcpReady udpIdle quiet ready size
    simpa only [noPad, ↓reduceIte] using joined

/-- Bare IP uses the joined TCP choice, payload offset, and device grant. -/
theorem prepare_tcp_ip_ready_eq (s : Stack R MB)
    (t next : fictionet_layer_tcp.Tcp T B G C O) (u uIdle : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (inner nextInner : layer.Pending (Frame U32))
    (outer : layer.Pending (IpSend U32 Unit)) (offer : layer.Header (IpSend U32 Unit))
    (header : layer.Header (Frame U32)) (total : Usize)
    (tcpReady : (tcpLayer tcp).prepare t s.last_now = ok (some offer, next))
    (udpIdle : s.turn = .Second → (udpLayer udp).prepare u s.last_now = ok (none, uIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare ⟨s.link, s.ip, inner⟩ s.last_now =
      ok (none, ⟨s.link, s.ip, nextInner⟩))
    (medium : s.link.medium = .Ip)
    (carried : Link.supports_family linkMem s.link offer.requested.destination = ok true)
    (ipReady : (ipLayer R MB).header s.ip offer.requested = ok (.Now header, s.ip))
    (enabled : ¬ LinkEffect.v6DisabledHop s.link header.requested.next_hop)
    (fits : ¬ header.requested.bytes > LinkEffect.sendMtu s.link header.requested.next_hop)
    (size : header.len + offer.len = ok total) (noPad : ¬ total < header.least) :
    tx.Stack.prepare_tcp_ip tcp s t =
      ok (.Emit ⟨header.len, total, offer.requested⟩, { s with turn := .First }, next) ∧
    ifacePrepare tcp udp R MB
      ⟨⟨s.link, s.ip, inner⟩, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
        s.turn, holder⟩, outer⟩ s.last_now =
      ok (some ⟨total, (), 0#usize⟩,
        ⟨⟨s.link, s.ip, nextInner⟩, ⟨next, fictionet_layer_tcp.PROTOCOL, (udp_after_preference s.turn u uIdle),
          fictionet_layer_udp.PROTOCOL, .First, holder⟩, .Upper header.len offer.requested total⟩) :=
  prepare_tcp_ip_ready_after_lower tcp udp s t next u uIdle holder ⟨s.link, s.ip, inner⟩ nextInner
    outer offer header total tcpReady udpIdle quiet medium carried ipReady enabled fits size noPad

/-- The ready Ethernet and IP headers determine the joined header and the
prepared network state while retaining the pending network reservation. -/
theorem ethernet_network_header (s : Stack R MB)
    (pending : layer.Pending (Frame U32)) (request : IpSend U32 Unit)
    (header : layer.Header (Frame U32)) (link ip : _) (offset : Usize)
    (ipReady : (ipLayer R MB).header s.ip request = ok (.Now header, ip))
    (linkReady : linkTakes.LayerInst.header s.link header.requested =
      ok (.Now ⟨HEADER, (), MIN_FRAME⟩, link))
    (minFits : ¬ MIN_FRAME < HEADER) (ipLeast : HEADER + header.least = ok HEADER)
    (offsetSize : HEADER + header.len = ok offset) :
    (networkTakes R MB).LayerInst.header ⟨s.link, s.ip, pending⟩ request =
      ok (.Now ⟨offset, (), MIN_FRAME⟩, ⟨link, ip, pending⟩) := by
  change layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipTakes R MB) (ipLayer R MB)
    linkTakes linkTold (ipLearns R MB) ⟨s.link, s.ip, pending⟩ request = _
  unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
  rw [ipReady, bind_ok]
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
    linkMem s.link header.requested = _ at linkReady
  simp only [linkReady, ipLeast, offsetSize, minFits, ↓reduceIte, bind_ok, uncurry_apply_pair]

/-- Ethernet uses the joined TCP choice and Link writeback, with the same padding. -/
theorem prepare_tcp_eth_ready_after_lower (s : Stack R MB)
    (t next : fictionet_layer_tcp.Tcp T B G C O) (u uIdle : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (startNetwork : _) (nextInner : layer.Pending (Frame U32))
    (outer : layer.Pending (IpSend U32 Unit)) (offer : layer.Header (IpSend U32 Unit))
    (header : layer.Header (Frame U32)) (link : _)
    (mac : Std.Array U8 6#usize) (offset total : Usize)
    (tcpReady : (tcpLayer tcp).prepare t s.last_now = ok (some offer, next))
    (udpIdle : s.turn = .Second → (udpLayer udp).prepare u s.last_now = ok (none, uIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare startNetwork s.last_now =
      ok (none, ⟨s.link, s.ip, nextInner⟩))
    (carried : Link.supports_family linkMem s.link offer.requested.destination = ok true)
    (ipReady : (ipLayer R MB).header s.ip offer.requested = ok (.Now header, s.ip))
    (linkReady : Link.prepare_header linkMem s.link header.requested =
      ok (.Now ⟨HEADER, mac, MIN_FRAME⟩, link))
    (minFits : ¬ MIN_FRAME < HEADER) (ipLeast : HEADER + header.least = ok HEADER)
    (headerLength : HEADER + header.len = ok offset) (totalLength : offset + offer.len = ok total) :
    let frameLen := if total < MIN_FRAME then MIN_FRAME else total
    tx.Stack.prepare_tcp_eth tcp s t =
      ok (.Emit ⟨offset, total, frameLen, mac, offer.requested, header.requested⟩,
        { s with link, turn := .First }, next) ∧
    ifacePrepare tcp udp R MB
      ⟨startNetwork, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
        s.turn, holder⟩, outer⟩ s.last_now =
      ok (some ⟨frameLen, (), 0#usize⟩,
        ⟨⟨link, s.ip, nextInner⟩, ⟨next, fictionet_layer_tcp.PROTOCOL, (udp_after_preference s.turn u uIdle),
          fictionet_layer_udp.PROTOCOL, .First, holder⟩, .Upper offset offer.requested total⟩) := by
  dsimp only []
  obtain ⟨sendTo, linkHeader⟩ := LinkEffect.send_to_header_now linkMem s.link link header.requested
    HEADER MIN_FRAME mac linkReady
  have ready := ethernet_network_header s nextInner offer.requested header link s.ip offset
    ipReady linkHeader minFits ipLeast headerLength
  constructor
  · have answer := tx_ip_header_now s offer.requested header carried ipReady
    unfold linkMem at sendTo
    change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      tcp t s.last_now = _ at tcpReady
    exact (StackEffect.Tx.PrepareTcpEth.emit tcpReady ((StackEffect.Tx.tx_ip_header_turn _ .First _).symm.trans answer)
      sendTo headerLength totalLength).run
  · exact iface_prepare_tcp_ready_after_lower tcp udp s t next u uIdle holder startNetwork outer _ _ offer _ total
      tcpReady udpIdle quiet ready totalLength

/-- Ethernet uses the joined TCP choice and Link writeback, with the same padding. -/
theorem prepare_tcp_eth_ready_eq (s : Stack R MB)
    (t next : fictionet_layer_tcp.Tcp T B G C O) (u uIdle : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (inner nextInner : layer.Pending (Frame U32))
    (outer : layer.Pending (IpSend U32 Unit)) (offer : layer.Header (IpSend U32 Unit))
    (header : layer.Header (Frame U32)) (link : _)
    (mac : Std.Array U8 6#usize) (offset total : Usize)
    (tcpReady : (tcpLayer tcp).prepare t s.last_now = ok (some offer, next))
    (udpIdle : s.turn = .Second → (udpLayer udp).prepare u s.last_now = ok (none, uIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare ⟨s.link, s.ip, inner⟩ s.last_now =
      ok (none, ⟨s.link, s.ip, nextInner⟩))
    (carried : Link.supports_family linkMem s.link offer.requested.destination = ok true)
    (ipReady : (ipLayer R MB).header s.ip offer.requested = ok (.Now header, s.ip))
    (linkReady : Link.prepare_header linkMem s.link header.requested =
      ok (.Now ⟨HEADER, mac, MIN_FRAME⟩, link))
    (minFits : ¬ MIN_FRAME < HEADER) (ipLeast : HEADER + header.least = ok HEADER)
    (headerLength : HEADER + header.len = ok offset) (totalLength : offset + offer.len = ok total) :
    let frameLen := if total < MIN_FRAME then MIN_FRAME else total
    tx.Stack.prepare_tcp_eth tcp s t =
      ok (.Emit ⟨offset, total, frameLen, mac, offer.requested, header.requested⟩,
        { s with link, turn := .First }, next) ∧
    ifacePrepare tcp udp R MB
      ⟨⟨s.link, s.ip, inner⟩, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
        s.turn, holder⟩, outer⟩ s.last_now =
      ok (some ⟨frameLen, (), 0#usize⟩,
        ⟨⟨link, s.ip, nextInner⟩, ⟨next, fictionet_layer_tcp.PROTOCOL, (udp_after_preference s.turn u uIdle),
          fictionet_layer_udp.PROTOCOL, .First, holder⟩, .Upper offset offer.requested total⟩) :=
  prepare_tcp_eth_ready_after_lower tcp udp s t next u uIdle holder ⟨s.link, s.ip, inner⟩ nextInner
    outer offer header link mac offset total tcpReady udpIdle quiet carried ipReady linkReady
    minFits ipLeast headerLength totalLength

/-- A rejected TCP offer is dropped before the second lower preparation.
That preparation can return a network frame and leaves the transport state alone. -/
theorem iface_prepare_tcp_refused_after_lower (s : Stack R MB)
    (t offered next : fictionet_layer_tcp.Tcp T B G C O) (u uIdle : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (startNetwork : _)
    (outer : layer.Pending (IpSend U32 Unit))
    (offer : layer.Header (IpSend U32 Unit)) (why : fictionet_interface_datagrams.SendRefusal)
    (initial headerState finalNetwork : _) (lowerOffer : Option (layer.Header fictionet_interface_frames.Device))
    (tcpReady : (tcpLayer tcp).prepare t s.last_now = ok (some offer, offered))
    (udpIdle : s.turn = .Second → (udpLayer udp).prepare u s.last_now = ok (none, uIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare startNetwork s.last_now = ok (none, initial))
    (refused : (networkTakes R MB).LayerInst.header initial offer.requested = ok (.Never why, headerState))
    (unsent : (tcpLayer tcp).unsent offered s.last_now why = ok next)
    (lower : (networkTakes R MB).LayerInst.prepare headerState s.last_now = ok (lowerOffer, finalNetwork)) :
    ifacePrepare tcp udp R MB
      ⟨startNetwork, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
        s.turn, holder⟩, outer⟩ s.last_now =
      ok (lowerOffer, ⟨finalNetwork, ⟨next, fictionet_layer_tcp.PROTOCOL,
        udp_after_preference s.turn u uIdle, fictionet_layer_udp.PROTOCOL, .Second, holder⟩,
        lowerOffer.elim .Nothing (fun _ => .Lower)⟩) := by
  have selected := pair_prepare_tcp_ready tcp udp t offered u uIdle s.turn holder s.last_now offer tcpReady udpIdle
  have unsentPair : (transportsTakes tcp udp).LayerInst.unsent
      ⟨offered, fictionet_layer_tcp.PROTOCOL, udp_after_preference s.turn u uIdle,
        fictionet_layer_udp.PROTOCOL, .First, holder⟩ s.last_now why =
      ok ⟨next, fictionet_layer_tcp.PROTOCOL, udp_after_preference s.turn u uIdle,
        fictionet_layer_udp.PROTOCOL, .Second, holder⟩ := by
    unfold transportsTakes
    dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
      layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable]
    unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.unsent
    change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
      tcp offered s.last_now why = _ at unsent
    simp only [unsent, ↓reduceIte, bind_ok]
  unfold ifacePrepare layer.Chain.Insts.Fictionet_coreLayerLayer.prepare layer.prepare_through
  rw [quiet, bind_ok, uncurry_apply_pair, selected, bind_ok, uncurry_apply_pair]
  dsimp only
  dsimp only [networkTakes, layer.Chain.Insts.Fictionet_coreLayerTakes,
    layer.Chain.Insts.Fictionet_coreLayerLayer] at refused lower
  dsimp only [transportsTakes,
    layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable]
    at unsentPair
  cases lowerOffer <;>
    simp only [refused, unsentPair, layer.prepare_lower, lower, bind_ok, uncurry_apply_pair, Option.elim]

/-- A rejected TCP offer is dropped before the second lower preparation.
That preparation can return a network frame and leaves the transport state alone. -/
theorem iface_prepare_tcp_refused (s : Stack R MB)
    (t offered next : fictionet_layer_tcp.Tcp T B G C O) (u uIdle : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (inner : layer.Pending (Frame U32))
    (outer : layer.Pending (IpSend U32 Unit))
    (offer : layer.Header (IpSend U32 Unit)) (why : fictionet_interface_datagrams.SendRefusal)
    (initial headerState finalNetwork : _) (lowerOffer : Option (layer.Header fictionet_interface_frames.Device))
    (tcpReady : (tcpLayer tcp).prepare t s.last_now = ok (some offer, offered))
    (udpIdle : s.turn = .Second → (udpLayer udp).prepare u s.last_now = ok (none, uIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare ⟨s.link, s.ip, inner⟩ s.last_now = ok (none, initial))
    (refused : (networkTakes R MB).LayerInst.header initial offer.requested = ok (.Never why, headerState))
    (unsent : (tcpLayer tcp).unsent offered s.last_now why = ok next)
    (lower : (networkTakes R MB).LayerInst.prepare headerState s.last_now = ok (lowerOffer, finalNetwork)) :
    ifacePrepare tcp udp R MB
      ⟨⟨s.link, s.ip, inner⟩, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
        s.turn, holder⟩, outer⟩ s.last_now =
      ok (lowerOffer, ⟨finalNetwork, ⟨next, fictionet_layer_tcp.PROTOCOL,
        udp_after_preference s.turn u uIdle, fictionet_layer_udp.PROTOCOL, .Second, holder⟩,
        lowerOffer.elim .Nothing (fun _ => .Lower)⟩) :=
  iface_prepare_tcp_refused_after_lower tcp udp s t offered next u uIdle holder ⟨s.link, s.ip, inner⟩ outer
    offer why initial headerState finalNetwork lowerOffer tcpReady udpIdle quiet refused unsent lower

/-- Both media pass an IP refusal to the selected TCP sender and hand the
transport turn to UDP. Lower preparation is idle before and after that refusal. -/
theorem prepare_tcp_ip_refused_after_lower (s : Stack R MB)
    (t offered next : fictionet_layer_tcp.Tcp T B G C O) (u uIdle : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (startNetwork : _) (nextInner : layer.Pending (Frame U32))
    (outer : layer.Pending (IpSend U32 Unit))
    (offer : layer.Header (IpSend U32 Unit)) (why : fictionet_interface_datagrams.SendRefusal)
    (finalNetwork : _) (lowerOffer : Option (layer.Header fictionet_interface_frames.Device))
    (tcpReady : (tcpLayer tcp).prepare t s.last_now = ok (some offer, offered))
    (udpIdle : s.turn = .Second → (udpLayer udp).prepare u s.last_now = ok (none, uIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare startNetwork s.last_now =
      ok (none, ⟨s.link, s.ip, nextInner⟩))
    (refused : (ipLayer R MB).header s.ip offer.requested = ok (.Never why, s.ip))
    (unsent : (tcpLayer tcp).unsent offered s.last_now why = ok next)
    (lower : (networkTakes R MB).LayerInst.prepare ⟨s.link, s.ip, nextInner⟩ s.last_now =
      ok (lowerOffer, finalNetwork)) :
    tx.Stack.prepare_tcp_ip tcp s t = ok (.Retry, { s with turn := .Second }, next) ∧
    tx.Stack.prepare_tcp_eth tcp s t = ok (.Retry, { s with turn := .Second }, next) ∧
    ifacePrepare tcp udp R MB
      ⟨startNetwork, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
        s.turn, holder⟩, outer⟩ s.last_now =
      ok (lowerOffer, ⟨finalNetwork, ⟨next, fictionet_layer_tcp.PROTOCOL,
        udp_after_preference s.turn u uIdle, fictionet_layer_udp.PROTOCOL, .Second, holder⟩, lowerOffer.elim .Nothing (fun _ => .Lower)⟩) := by
  have header := tx_ip_header_nonready_eq s .First offer.requested (.Never why) refused
    (fun _ impossible => by cases impossible)
  have networkRefused :
      (networkTakes R MB).LayerInst.header ⟨s.link, s.ip, nextInner⟩ offer.requested =
        ok (.Never why, ⟨s.link, s.ip, nextInner⟩) := by
    change layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipTakes R MB) (ipLayer R MB)
      linkTakes linkTold (ipLearns R MB) ⟨s.link, s.ip, nextInner⟩ offer.requested = _
    unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
    rw [refused, bind_ok]
    simp only [uncurry_apply_pair, bind_ok]
  change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    tcp t s.last_now = _ at tcpReady
  change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
    tcp offered s.last_now why = _ at unsent
  exact ⟨(StackEffect.Tx.PrepareTcpIp.never tcpReady ((StackEffect.Tx.tx_ip_header_turn _ .First _).symm.trans header) unsent).run,
    (StackEffect.Tx.PrepareTcpEth.never tcpReady ((StackEffect.Tx.tx_ip_header_turn _ .First _).symm.trans header) unsent).run,
    iface_prepare_tcp_refused_after_lower tcp udp s t offered next u uIdle holder startNetwork outer offer why _ _ _ lowerOffer
      tcpReady udpIdle quiet networkRefused unsent lower⟩

theorem prepare_tcp_ip_refused_eq (s : Stack R MB)
    (t offered next : fictionet_layer_tcp.Tcp T B G C O) (u uIdle : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (outer : layer.Pending (IpSend U32 Unit))
    (offer : layer.Header (IpSend U32 Unit)) (why : fictionet_interface_datagrams.SendRefusal)
    (tcpReady : (tcpLayer tcp).prepare t s.last_now = ok (some offer, offered))
    (udpIdle : s.turn = .Second → (udpLayer udp).prepare u s.last_now = ok (none, uIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare ⟨s.link, s.ip, .Nothing⟩ s.last_now =
      ok (none, ⟨s.link, s.ip, .Nothing⟩))
    (refused : (ipLayer R MB).header s.ip offer.requested = ok (.Never why, s.ip))
    (unsent : (tcpLayer tcp).unsent offered s.last_now why = ok next) :
    tx.Stack.prepare_tcp_ip tcp s t = ok (.Retry, { s with turn := .Second }, next) ∧
    tx.Stack.prepare_tcp_eth tcp s t = ok (.Retry, { s with turn := .Second }, next) ∧
    ifacePrepare tcp udp R MB
      ⟨⟨s.link, s.ip, .Nothing⟩, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
        s.turn, holder⟩, outer⟩ s.last_now =
      ok (none, ⟨⟨s.link, s.ip, .Nothing⟩, ⟨next, fictionet_layer_tcp.PROTOCOL,
        udp_after_preference s.turn u uIdle, fictionet_layer_udp.PROTOCOL, .Second, holder⟩, .Nothing⟩) :=
  prepare_tcp_ip_refused_after_lower tcp udp s t offered next u uIdle holder ⟨s.link, s.ip, .Nothing⟩ .Nothing
    outer offer why _ none tcpReady udpIdle quiet refused unsent quiet

#print axioms prepare_tcp_ip_refused_eq
#print axioms prepare_tcp_ip_ready_eq
#print axioms prepare_tcp_eth_ready_eq

end StackGlue
