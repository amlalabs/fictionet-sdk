import StackProofs.Top.Glue.TcpPrepare
import FictionetStack.Groups.tx_UdpIpStep
import FictionetStack.Groups.tx_UdpIpStep_Insts_CoreCloneClone_clone
import FictionetStack.Groups.tx_Stack_prepare_udp_unresolved_eth
import FictionetStack.Groups.tx_UdpEthStep
import FictionetStack.Groups.tx_UdpEthStep_Insts_CoreCloneClone_clone

/-! # Preparing a UDP send on either pair turn

The pair takes UDP's offer directly on UDP's turn and after TCP's idle
writeback on TCP's turn. These equations generalize UDP's ready, wait, and
refusal cases across both turns, general Link header writebacks, and
post-retry lower preparation. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_link
open fictionet_interface_datagrams (IpSend SendRefusal)
open fictionet_interface_packets (Frame)

set_option autoImplicit false

namespace StackGlue

open StackDriven.Prepare (transportsTakes networkTakes ifacePrepare ipLayer ipTakes ipLearns linkTakes linkTold)
open StackEffect.Tx (ipMem linkMem)

variable {R MB : Usize} {T B G C O X U P D A : Type}

/-- TCP state kept after pair turn preference when UDP supplies the offer. -/
def tcp_after_preference (turn : layer.Turn) (t idle : fictionet_layer_tcp.Tcp T B G C O) :
    fictionet_layer_tcp.Tcp T B G C O :=
  match turn with
  | .First => idle
  | .Second => t

variable (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
variable (udp : fictionet_layer_udp.memory.Memory X U P D A)

/-- The ready UDP offer selects UDP and retains TCP's idle writeback when TCP went first. -/
theorem pair_prepare_udp_ready (t tIdle : fictionet_layer_tcp.Tcp T B G C O)
    (u next : fictionet_layer_udp.Udp X U P D A) (turn holder : layer.Turn) (now : U64)
    (offer : layer.Header (IpSend U32 Unit))
    (udpReady : (udpLayer udp).prepare u now = ok (some offer, next))
    (tcpIdle : turn = .First → (tcpLayer tcp).prepare t now = ok (none, tIdle)) :
    (transportsTakes tcp udp).LayerInst.prepare
      ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL, turn, holder⟩ now =
      ok (some offer, ⟨tcp_after_preference turn t tIdle, fictionet_layer_tcp.PROTOCOL,
        next, fictionet_layer_udp.PROTOCOL, .Second, holder⟩) := by
  unfold transportsTakes
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable]
  unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.prepare
  change fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    udp u now = _ at udpReady
  cases turn
  · have idle := tcpIdle rfl
    change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      tcp t now = _ at idle
    simp only [idle, udpReady, bind_ok, uncurry_apply_pair, ↓reduceIte, tcp_after_preference]
  · simp only [udpReady, bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true, tcp_after_preference]

/-- The fast IP header check depends only on Link and IP, not on the updated turn. -/
theorem tx_ip_header_from_ready_turn (s : Stack R MB) (nextTurn : layer.Turn)
    (request : IpSend U32 Unit) (header : layer.Header (Frame U32)) (supported : Bool)
    (carried : Link.supports_family linkMem s.link request.destination = ok supported)
    (ipReady : (ipLayer R MB).header s.ip request = ok (.Now header, s.ip)) :
    tx.Stack.tx_ip_header { s with turn := nextTurn } request =
      ok (if supported then .Now header else .Never .LocalNetwork) := by
  have same := tx_ip_header_from_ready s request header supported carried ipReady
  unfold tx.Stack.tx_ip_header at same ⊢
  exact same

/-- A ready IP answer on a supported family is the fast path's answer for any turn. -/
theorem tx_ip_header_now_turn (s : Stack R MB) (nextTurn : layer.Turn)
    (request : IpSend U32 Unit) (header : layer.Header (Frame U32))
    (carried : Link.supports_family linkMem s.link request.destination = ok true)
    (ipReady : (ipLayer R MB).header s.ip request = ok (.Now header, s.ip)) :
    tx.Stack.tx_ip_header { s with turn := nextTurn } request = ok (.Now header) :=
  tx_ip_header_from_ready_turn s nextTurn request header true carried ipReady

/-- The join offers the selected UDP packet with the network offset and grant length. -/
theorem iface_prepare_udp_ready_after_lower (s : Stack R MB)
    (t tIdle : fictionet_layer_tcp.Tcp T B G C O) (u next : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (startNetwork : _) (outer : layer.Pending (IpSend U32 Unit))
    (nextNetwork readyNetwork : _) (offer : layer.Header (IpSend U32 Unit))
    (header : layer.Header fictionet_interface_frames.Device) (total : Usize)
    (udpReady : (udpLayer udp).prepare u s.last_now = ok (some offer, next))
    (tcpIdle : s.turn = .First → (tcpLayer tcp).prepare t s.last_now = ok (none, tIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare startNetwork s.last_now = ok (none, nextNetwork))
    (networkReady : (networkTakes R MB).LayerInst.header nextNetwork offer.requested =
      ok (.Now header, readyNetwork))
    (size : header.len + offer.len = ok total) :
    ifacePrepare tcp udp R MB
      ⟨startNetwork, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
        s.turn, holder⟩, outer⟩ s.last_now =
      ok (some ⟨(if total < header.least then header.least else total), header.requested, 0#usize⟩,
        ⟨readyNetwork, ⟨tcp_after_preference s.turn t tIdle, fictionet_layer_tcp.PROTOCOL,
          next, fictionet_layer_udp.PROTOCOL, .Second, holder⟩, .Upper header.len offer.requested total⟩) := by
  have selected := pair_prepare_udp_ready tcp udp t tIdle u next s.turn holder s.last_now offer udpReady tcpIdle
  unfold ifacePrepare layer.Chain.Insts.Fictionet_coreLayerLayer.prepare layer.prepare_through
  rw [quiet, bind_ok, uncurry_apply_pair, selected, bind_ok, uncurry_apply_pair]
  change layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipTakes R MB) (ipLayer R MB)
    linkTakes linkTold (ipLearns R MB) nextNetwork offer.requested = _ at networkReady
  simp only [networkReady, bind_ok, uncurry_apply_pair, size]
  split <;> simp only [bind_ok, uncurry_apply_pair]

/-- The join offers the selected UDP packet with the network offset and grant length. -/
theorem iface_prepare_udp_ready (s : Stack R MB)
    (t tIdle : fictionet_layer_tcp.Tcp T B G C O) (u next : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (inner : layer.Pending (Frame U32)) (outer : layer.Pending (IpSend U32 Unit))
    (nextNetwork readyNetwork : _) (offer : layer.Header (IpSend U32 Unit))
    (header : layer.Header fictionet_interface_frames.Device) (total : Usize)
    (udpReady : (udpLayer udp).prepare u s.last_now = ok (some offer, next))
    (tcpIdle : s.turn = .First → (tcpLayer tcp).prepare t s.last_now = ok (none, tIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare ⟨s.link, s.ip, inner⟩ s.last_now = ok (none, nextNetwork))
    (networkReady : (networkTakes R MB).LayerInst.header nextNetwork offer.requested =
      ok (.Now header, readyNetwork))
    (size : header.len + offer.len = ok total) :
    ifacePrepare tcp udp R MB
      ⟨⟨s.link, s.ip, inner⟩, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
        s.turn, holder⟩, outer⟩ s.last_now =
      ok (some ⟨(if total < header.least then header.least else total), header.requested, 0#usize⟩,
        ⟨readyNetwork, ⟨tcp_after_preference s.turn t tIdle, fictionet_layer_tcp.PROTOCOL,
          next, fictionet_layer_udp.PROTOCOL, .Second, holder⟩, .Upper header.len offer.requested total⟩) :=
  iface_prepare_udp_ready_after_lower tcp udp s t tIdle u next holder ⟨s.link, s.ip, inner⟩ outer
    nextNetwork readyNetwork offer header total udpReady tcpIdle quiet networkReady size

/-- Bare IP uses the joined UDP choice, payload offset, and device grant on either turn. -/
theorem prepare_udp_ip_ready_after_lower (s : Stack R MB)
    (t tIdle : fictionet_layer_tcp.Tcp T B G C O) (u next : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (startNetwork : _) (nextInner : layer.Pending (Frame U32))
    (outer : layer.Pending (IpSend U32 Unit)) (offer : layer.Header (IpSend U32 Unit))
    (header : layer.Header (Frame U32)) (total : Usize)
    (udpReady : (udpLayer udp).prepare u s.last_now = ok (some offer, next))
    (tcpIdle : s.turn = .First → (tcpLayer tcp).prepare t s.last_now = ok (none, tIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare startNetwork s.last_now =
      ok (none, ⟨s.link, s.ip, nextInner⟩))
    (medium : s.link.medium = .Ip)
    (carried : Link.supports_family linkMem s.link offer.requested.destination = ok true)
    (ipReady : (ipLayer R MB).header s.ip offer.requested = ok (.Now header, s.ip))
    (enabled : ¬ LinkEffect.v6DisabledHop s.link header.requested.next_hop)
    (fits : ¬ header.requested.bytes > LinkEffect.sendMtu s.link header.requested.next_hop)
    (size : header.len + offer.len = ok total) (noPad : ¬ total < header.least) :
    tx.Stack.prepare_udp_ip udp s u =
      ok (.Emit ⟨header.len, total, offer.requested⟩, { s with turn := .Second }, next) ∧
    ifacePrepare tcp udp R MB
      ⟨startNetwork, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
        s.turn, holder⟩, outer⟩ s.last_now =
      ok (some ⟨total, (), 0#usize⟩,
        ⟨⟨s.link, s.ip, nextInner⟩, ⟨tcp_after_preference s.turn t tIdle, fictionet_layer_tcp.PROTOCOL,
          next, fictionet_layer_udp.PROTOCOL, .Second, holder⟩, .Upper header.len offer.requested total⟩) := by
  constructor
  · have answer := tx_ip_header_now_turn s .Second offer.requested header carried ipReady
    change fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      udp u s.last_now = _ at udpReady
    simp only [tx.Stack.prepare_udp_ip, udpReady, bind_ok, uncurry_apply_pair, answer, size]
  · have ready := bare_network_header s nextInner offer.requested header medium ipReady enabled fits
    have joined := iface_prepare_udp_ready_after_lower tcp udp s t tIdle u next holder startNetwork outer _ _ offer _ total
      udpReady tcpIdle quiet ready size
    simpa only [noPad, ↓reduceIte] using joined

/-- Bare IP uses the joined UDP choice, payload offset, and device grant on either turn. -/
theorem prepare_udp_ip_ready_any_eq (s : Stack R MB)
    (t tIdle : fictionet_layer_tcp.Tcp T B G C O) (u next : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (inner nextInner : layer.Pending (Frame U32))
    (outer : layer.Pending (IpSend U32 Unit)) (offer : layer.Header (IpSend U32 Unit))
    (header : layer.Header (Frame U32)) (total : Usize)
    (udpReady : (udpLayer udp).prepare u s.last_now = ok (some offer, next))
    (tcpIdle : s.turn = .First → (tcpLayer tcp).prepare t s.last_now = ok (none, tIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare ⟨s.link, s.ip, inner⟩ s.last_now =
      ok (none, ⟨s.link, s.ip, nextInner⟩))
    (medium : s.link.medium = .Ip)
    (carried : Link.supports_family linkMem s.link offer.requested.destination = ok true)
    (ipReady : (ipLayer R MB).header s.ip offer.requested = ok (.Now header, s.ip))
    (enabled : ¬ LinkEffect.v6DisabledHop s.link header.requested.next_hop)
    (fits : ¬ header.requested.bytes > LinkEffect.sendMtu s.link header.requested.next_hop)
    (size : header.len + offer.len = ok total) (noPad : ¬ total < header.least) :
    tx.Stack.prepare_udp_ip udp s u =
      ok (.Emit ⟨header.len, total, offer.requested⟩, { s with turn := .Second }, next) ∧
    ifacePrepare tcp udp R MB
      ⟨⟨s.link, s.ip, inner⟩, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
        s.turn, holder⟩, outer⟩ s.last_now =
      ok (some ⟨total, (), 0#usize⟩,
        ⟨⟨s.link, s.ip, nextInner⟩, ⟨tcp_after_preference s.turn t tIdle, fictionet_layer_tcp.PROTOCOL,
          next, fictionet_layer_udp.PROTOCOL, .Second, holder⟩, .Upper header.len offer.requested total⟩) :=
  prepare_udp_ip_ready_after_lower tcp udp s t tIdle u next holder ⟨s.link, s.ip, inner⟩ nextInner
    outer offer header total udpReady tcpIdle quiet medium carried ipReady enabled fits size noPad

/-- Ethernet uses the joined UDP choice and Link writeback on either turn, with the same padding. -/
theorem prepare_udp_eth_ready_after_lower (s : Stack R MB)
    (t tIdle : fictionet_layer_tcp.Tcp T B G C O) (u next : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (startNetwork : _) (nextInner : layer.Pending (Frame U32))
    (outer : layer.Pending (IpSend U32 Unit)) (offer : layer.Header (IpSend U32 Unit))
    (ipHeader : layer.Header (Frame U32)) (link ip : _)
    (mac : Std.Array U8 6#usize) (offset total : Usize)
    (udpReady : (udpLayer udp).prepare u s.last_now = ok (some offer, next))
    (tcpIdle : s.turn = .First → (tcpLayer tcp).prepare t s.last_now = ok (none, tIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare startNetwork s.last_now =
      ok (none, ⟨s.link, s.ip, nextInner⟩))
    (ipReady : (ipLayer R MB).header s.ip offer.requested = ok (.Now ipHeader, ip))
    (linkReady : Link.prepare_header linkMem s.link ipHeader.requested =
      ok (.Now ⟨HEADER, mac, MIN_FRAME⟩, link))
    (minFits : ¬ MIN_FRAME < HEADER) (ipLeast : HEADER + ipHeader.least = ok HEADER)
    (headerLength : HEADER + ipHeader.len = ok offset) (totalLength : offset + offer.len = ok total) :
    let frameLen := if total < MIN_FRAME then MIN_FRAME else total
    tx.Stack.prepare_udp_eth udp s u =
      ok (.Emit ⟨offset, total, frameLen, mac, offer.requested, ipHeader.requested⟩,
        { s with link, ip, turn := .Second }, next) ∧
    ifacePrepare tcp udp R MB
      ⟨startNetwork, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
        s.turn, holder⟩, outer⟩ s.last_now =
      ok (some ⟨frameLen, (), 0#usize⟩,
        ⟨⟨link, ip, nextInner⟩, ⟨tcp_after_preference s.turn t tIdle, fictionet_layer_tcp.PROTOCOL,
          next, fictionet_layer_udp.PROTOCOL, .Second, holder⟩, .Upper offset offer.requested total⟩) := by
  dsimp only []
  obtain ⟨sendTo, linkHeader⟩ := LinkEffect.send_to_header_now linkMem s.link link ipHeader.requested
    HEADER MIN_FRAME mac linkReady
  have ready : (networkTakes R MB).LayerInst.header ⟨s.link, s.ip, nextInner⟩ offer.requested =
      ok (.Now ⟨offset, (), MIN_FRAME⟩, ⟨link, ip, nextInner⟩) := by
    change layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipTakes R MB) (ipLayer R MB)
      linkTakes linkTold (ipLearns R MB) ⟨s.link, s.ip, nextInner⟩ offer.requested = _
    unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
    rw [ipReady, bind_ok]
    simp only [linkHeader, ipLeast, headerLength, minFits, ↓reduceIte, bind_ok, uncurry_apply_pair]
  constructor
  · change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      (ipMem R MB) s.ip offer.requested = _ at ipReady
    unfold ipMem at ipReady
    unfold linkMem at sendTo
    change fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      udp u s.last_now = _ at udpReady
    unfold tx.Stack.prepare_udp_eth tx.Stack.prepare_udp_eth_unit
    simp only [udpReady, ipReady, sendTo, headerLength, totalLength, bind_ok, uncurry_apply_pair]
    split <;> rfl
  · exact iface_prepare_udp_ready_after_lower tcp udp s t tIdle u next holder startNetwork outer _ _ offer _ total
      udpReady tcpIdle quiet ready totalLength

/-- Ethernet uses the joined UDP choice and Link writeback on either turn, with the same padding. -/
theorem prepare_udp_eth_ready_any_eq (s : Stack R MB)
    (t tIdle : fictionet_layer_tcp.Tcp T B G C O) (u next : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (inner nextInner : layer.Pending (Frame U32))
    (outer : layer.Pending (IpSend U32 Unit)) (offer : layer.Header (IpSend U32 Unit))
    (ipHeader : layer.Header (Frame U32)) (link ip : _)
    (mac : Std.Array U8 6#usize) (offset total : Usize)
    (udpReady : (udpLayer udp).prepare u s.last_now = ok (some offer, next))
    (tcpIdle : s.turn = .First → (tcpLayer tcp).prepare t s.last_now = ok (none, tIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare ⟨s.link, s.ip, inner⟩ s.last_now =
      ok (none, ⟨s.link, s.ip, nextInner⟩))
    (ipReady : (ipLayer R MB).header s.ip offer.requested = ok (.Now ipHeader, ip))
    (linkReady : Link.prepare_header linkMem s.link ipHeader.requested =
      ok (.Now ⟨HEADER, mac, MIN_FRAME⟩, link))
    (minFits : ¬ MIN_FRAME < HEADER) (ipLeast : HEADER + ipHeader.least = ok HEADER)
    (headerLength : HEADER + ipHeader.len = ok offset) (totalLength : offset + offer.len = ok total) :
    let frameLen := if total < MIN_FRAME then MIN_FRAME else total
    tx.Stack.prepare_udp_eth udp s u =
      ok (.Emit ⟨offset, total, frameLen, mac, offer.requested, ipHeader.requested⟩,
        { s with link, ip, turn := .Second }, next) ∧
    ifacePrepare tcp udp R MB
      ⟨⟨s.link, s.ip, inner⟩, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
        s.turn, holder⟩, outer⟩ s.last_now =
      ok (some ⟨frameLen, (), 0#usize⟩,
        ⟨⟨link, ip, nextInner⟩, ⟨tcp_after_preference s.turn t tIdle, fictionet_layer_tcp.PROTOCOL,
          next, fictionet_layer_udp.PROTOCOL, .Second, holder⟩, .Upper offset offer.requested total⟩) :=
  prepare_udp_eth_ready_after_lower tcp udp s t tIdle u next holder ⟨s.link, s.ip, inner⟩ nextInner
    outer offer ipHeader link ip mac offset total udpReady tcpIdle quiet ipReady linkReady
    minFits ipLeast headerLength totalLength

/-- A rejected UDP offer is dropped before the second lower preparation on either turn. -/
theorem iface_prepare_udp_refused_after_lower (s : Stack R MB)
    (t tIdle : fictionet_layer_tcp.Tcp T B G C O) (u offered next : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (startNetwork : _)
    (outer : layer.Pending (IpSend U32 Unit))
    (offer : layer.Header (IpSend U32 Unit)) (why : SendRefusal)
    (initial headerState finalNetwork : _) (lowerOffer : Option (layer.Header fictionet_interface_frames.Device))
    (udpReady : (udpLayer udp).prepare u s.last_now = ok (some offer, offered))
    (tcpIdle : s.turn = .First → (tcpLayer tcp).prepare t s.last_now = ok (none, tIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare startNetwork s.last_now = ok (none, initial))
    (refused : (networkTakes R MB).LayerInst.header initial offer.requested = ok (.Never why, headerState))
    (unsent : (udpLayer udp).unsent offered s.last_now why = ok next)
    (lower : (networkTakes R MB).LayerInst.prepare headerState s.last_now = ok (lowerOffer, finalNetwork)) :
    ifacePrepare tcp udp R MB
      ⟨startNetwork, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
        s.turn, holder⟩, outer⟩ s.last_now =
      ok (lowerOffer, ⟨finalNetwork, ⟨tcp_after_preference s.turn t tIdle, fictionet_layer_tcp.PROTOCOL,
        next, fictionet_layer_udp.PROTOCOL, .First, holder⟩,
        lowerOffer.elim .Nothing (fun _ => .Lower)⟩) := by
  have selected := pair_prepare_udp_ready tcp udp t tIdle u offered s.turn holder s.last_now offer udpReady tcpIdle
  have unsentPair : (transportsTakes tcp udp).LayerInst.unsent
      ⟨tcp_after_preference s.turn t tIdle, fictionet_layer_tcp.PROTOCOL, offered,
        fictionet_layer_udp.PROTOCOL, .Second, holder⟩ s.last_now why =
      ok ⟨tcp_after_preference s.turn t tIdle, fictionet_layer_tcp.PROTOCOL, next,
        fictionet_layer_udp.PROTOCOL, .First, holder⟩ := by
    unfold transportsTakes
    dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
      layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable]
    unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.unsent
    change fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
      udp offered s.last_now why = _ at unsent
    simp only [unsent, Bool.false_eq_true, ↓reduceIte, bind_ok]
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

/-- A rejected UDP offer is dropped before the second lower preparation on either turn. -/
theorem iface_prepare_udp_refused (s : Stack R MB)
    (t tIdle : fictionet_layer_tcp.Tcp T B G C O) (u offered next : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (inner : layer.Pending (Frame U32))
    (outer : layer.Pending (IpSend U32 Unit))
    (offer : layer.Header (IpSend U32 Unit)) (why : SendRefusal)
    (initial headerState finalNetwork : _) (lowerOffer : Option (layer.Header fictionet_interface_frames.Device))
    (udpReady : (udpLayer udp).prepare u s.last_now = ok (some offer, offered))
    (tcpIdle : s.turn = .First → (tcpLayer tcp).prepare t s.last_now = ok (none, tIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare ⟨s.link, s.ip, inner⟩ s.last_now = ok (none, initial))
    (refused : (networkTakes R MB).LayerInst.header initial offer.requested = ok (.Never why, headerState))
    (unsent : (udpLayer udp).unsent offered s.last_now why = ok next)
    (lower : (networkTakes R MB).LayerInst.prepare headerState s.last_now = ok (lowerOffer, finalNetwork)) :
    ifacePrepare tcp udp R MB
      ⟨⟨s.link, s.ip, inner⟩, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
        s.turn, holder⟩, outer⟩ s.last_now =
      ok (lowerOffer, ⟨finalNetwork, ⟨tcp_after_preference s.turn t tIdle, fictionet_layer_tcp.PROTOCOL,
        next, fictionet_layer_udp.PROTOCOL, .First, holder⟩,
        lowerOffer.elim .Nothing (fun _ => .Lower)⟩) :=
  iface_prepare_udp_refused_after_lower tcp udp s t tIdle u offered next holder ⟨s.link, s.ip, inner⟩ outer
    offer why initial headerState finalNetwork lowerOffer udpReady tcpIdle quiet refused unsent lower

/-- The joined wait defers UDP and keeps the lower prepare's entire answer on either turn. -/
theorem iface_prepare_udp_wait_after_lower (s : Stack R MB)
    (t tIdle : fictionet_layer_tcp.Tcp T B G C O) (u offered marked next : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (startNetwork : _) (outer : layer.Pending (IpSend U32 Unit))
    (offer : layer.Header (IpSend U32 Unit))
    (initial headerState waiting finalNetwork : _) (lowerOffer : Option (layer.Header fictionet_interface_frames.Device))
    (udpReady : (udpLayer udp).prepare u s.last_now = ok (some offer, offered))
    (tcpIdle : s.turn = .First → (tcpLayer tcp).prepare t s.last_now = ok (none, tIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare startNetwork s.last_now = ok (none, initial))
    (header : (networkTakes R MB).LayerInst.header initial offer.requested = ok (.Later, headerState))
    (want : (networkTakes R MB).LayerInst.want headerState s.last_now offer.requested = ok waiting)
    (token : Option U64)
    (resolving : (networkTakes R MB).LayerInst.resolving_v6 waiting offer.requested = ok (token, waiting))
    (recorded : (match (generalizing := false) token with
      | none => ok offered
      | some resolution => (udpLayer udp).waiting_for_v6 offered resolution) = ok marked)
    (deferred : (udpLayer udp).deferred marked s.last_now = ok next)
    (lower : (networkTakes R MB).LayerInst.prepare waiting s.last_now = ok (lowerOffer, finalNetwork)) :
    ifacePrepare tcp udp R MB
      ⟨startNetwork, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
        s.turn, holder⟩, outer⟩ s.last_now =
      ok (lowerOffer, ⟨finalNetwork, ⟨tcp_after_preference s.turn t tIdle, fictionet_layer_tcp.PROTOCOL,
        next, fictionet_layer_udp.PROTOCOL, .First, holder⟩,
        lowerOffer.elim .Nothing (fun _ => .Lower)⟩) := by
  have selected := pair_prepare_udp_ready tcp udp t tIdle u offered s.turn holder s.last_now offer udpReady tcpIdle
  have pairWait : (match (generalizing := false) token with
      | none => ok ⟨tcp_after_preference s.turn t tIdle, fictionet_layer_tcp.PROTOCOL, offered,
          fictionet_layer_udp.PROTOCOL, .Second, holder⟩
      | some resolution => (transportsTakes tcp udp).LayerInst.waiting_for_v6
          ⟨tcp_after_preference s.turn t tIdle, fictionet_layer_tcp.PROTOCOL, offered,
            fictionet_layer_udp.PROTOCOL, .Second, holder⟩ resolution) =
      ok ⟨tcp_after_preference s.turn t tIdle, fictionet_layer_tcp.PROTOCOL, marked,
        fictionet_layer_udp.PROTOCOL, .Second, holder⟩ := by
    cases token with
    | none =>
      obtain rfl := (Library.ok_inj recorded).symm
      rfl
    | some token =>
      unfold transportsTakes
      dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
        layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable]
      unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.waiting_for_v6
      change fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6
        udp offered token = ok marked at recorded
      simp only [recorded, bind_ok]
  have pairDeferred : (transportsTakes tcp udp).LayerInst.deferred
      ⟨tcp_after_preference s.turn t tIdle, fictionet_layer_tcp.PROTOCOL, marked,
        fictionet_layer_udp.PROTOCOL, .Second, holder⟩ s.last_now =
      ok ⟨tcp_after_preference s.turn t tIdle, fictionet_layer_tcp.PROTOCOL, next,
        fictionet_layer_udp.PROTOCOL, .First, holder⟩ := by
    unfold transportsTakes
    dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
      layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable]
    unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.deferred
    change fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
      udp marked s.last_now = _ at deferred
    simp only [deferred, Bool.false_eq_true, ↓reduceIte, bind_ok]
  unfold ifacePrepare layer.Chain.Insts.Fictionet_coreLayerLayer.prepare layer.prepare_through
  rw [quiet, bind_ok, uncurry_apply_pair, selected, bind_ok, uncurry_apply_pair]
  dsimp only
  dsimp only [networkTakes, layer.Chain.Insts.Fictionet_coreLayerTakes,
    layer.Chain.Insts.Fictionet_coreLayerLayer] at header want resolving lower
  dsimp only [transportsTakes,
    layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable]
    at pairWait pairDeferred
  simp only [header, want, resolving, layer.prepare_lower, lower, bind_ok, uncurry_apply_pair]
  cases token <;> dsimp only at pairWait ⊢ <;> rw [pairWait, bind_ok, pairDeferred] <;>
    cases lowerOffer <;> simp only [bind_ok, uncurry_apply_pair, Option.elim]

/-- The joined wait defers UDP and keeps the lower prepare's entire answer on either turn. -/
theorem iface_prepare_udp_wait (s : Stack R MB)
    (t tIdle : fictionet_layer_tcp.Tcp T B G C O) (u offered marked next : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (inner : layer.Pending (Frame U32)) (outer : layer.Pending (IpSend U32 Unit))
    (offer : layer.Header (IpSend U32 Unit))
    (initial headerState waiting finalNetwork : _) (lowerOffer : Option (layer.Header fictionet_interface_frames.Device))
    (udpReady : (udpLayer udp).prepare u s.last_now = ok (some offer, offered))
    (tcpIdle : s.turn = .First → (tcpLayer tcp).prepare t s.last_now = ok (none, tIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare ⟨s.link, s.ip, inner⟩ s.last_now = ok (none, initial))
    (header : (networkTakes R MB).LayerInst.header initial offer.requested = ok (.Later, headerState))
    (want : (networkTakes R MB).LayerInst.want headerState s.last_now offer.requested = ok waiting)
    (token : Option U64)
    (resolving : (networkTakes R MB).LayerInst.resolving_v6 waiting offer.requested = ok (token, waiting))
    (recorded : (match (generalizing := false) token with
      | none => ok offered
      | some resolution => (udpLayer udp).waiting_for_v6 offered resolution) = ok marked)
    (deferred : (udpLayer udp).deferred marked s.last_now = ok next)
    (lower : (networkTakes R MB).LayerInst.prepare waiting s.last_now = ok (lowerOffer, finalNetwork)) :
    ifacePrepare tcp udp R MB
      ⟨⟨s.link, s.ip, inner⟩, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
        s.turn, holder⟩, outer⟩ s.last_now =
      ok (lowerOffer, ⟨finalNetwork, ⟨tcp_after_preference s.turn t tIdle, fictionet_layer_tcp.PROTOCOL,
        next, fictionet_layer_udp.PROTOCOL, .First, holder⟩,
        lowerOffer.elim .Nothing (fun _ => .Lower)⟩) :=
  iface_prepare_udp_wait_after_lower tcp udp s t tIdle u offered marked next holder ⟨s.link, s.ip, inner⟩ outer
    offer initial headerState waiting finalNetwork lowerOffer udpReady tcpIdle quiet header want token resolving
    recorded deferred lower

/-- Both media pass an IP refusal to the selected UDP sender on either turn. -/
theorem prepare_udp_ip_refused_after_lower (s : Stack R MB)
    (t tIdle : fictionet_layer_tcp.Tcp T B G C O) (u offered next : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (startNetwork : _) (nextInner : layer.Pending (Frame U32))
    (outer : layer.Pending (IpSend U32 Unit))
    (offer : layer.Header (IpSend U32 Unit)) (why : SendRefusal) (finalNetwork : _)
    (lowerOffer : Option (layer.Header fictionet_interface_frames.Device))
    (udpReady : (udpLayer udp).prepare u s.last_now = ok (some offer, offered))
    (tcpIdle : s.turn = .First → (tcpLayer tcp).prepare t s.last_now = ok (none, tIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare startNetwork s.last_now =
      ok (none, ⟨s.link, s.ip, nextInner⟩))
    (refused : (ipLayer R MB).header s.ip offer.requested = ok (.Never why, s.ip))
    (unsent : (udpLayer udp).unsent offered s.last_now why = ok next)
    (lower : (networkTakes R MB).LayerInst.prepare ⟨s.link, s.ip, nextInner⟩ s.last_now =
      ok (lowerOffer, finalNetwork)) :
    tx.Stack.prepare_udp_ip udp s u = ok (.Retry, { s with turn := .First }, next) ∧
    tx.Stack.prepare_udp_eth udp s u = ok (.Retry, { s with turn := .First }, next) ∧
    ifacePrepare tcp udp R MB
      ⟨startNetwork, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
        s.turn, holder⟩, outer⟩ s.last_now =
      ok (lowerOffer, ⟨finalNetwork, ⟨tcp_after_preference s.turn t tIdle, fictionet_layer_tcp.PROTOCOL,
        next, fictionet_layer_udp.PROTOCOL, .First, holder⟩,
        lowerOffer.elim .Nothing (fun _ => .Lower)⟩) := by
  have fastHeader := tx_ip_header_nonready_eq s .Second offer.requested (.Never why) refused
    (fun _ impossible => by cases impossible)
  have networkRefused :
      (networkTakes R MB).LayerInst.header ⟨s.link, s.ip, nextInner⟩ offer.requested =
        ok (.Never why, ⟨s.link, s.ip, nextInner⟩) := by
    change layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipTakes R MB) (ipLayer R MB)
      linkTakes linkTold (ipLearns R MB) ⟨s.link, s.ip, nextInner⟩ offer.requested = _
    unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
    rw [refused, bind_ok]
    simp only [uncurry_apply_pair, bind_ok]
  have ipRefused : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      (ipMem R MB) s.ip offer.requested = ok (.Never why, s.ip) := refused
  unfold ipMem at ipRefused
  change fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    udp u s.last_now = _ at udpReady
  change fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
    udp offered s.last_now why = _ at unsent
  exact ⟨by simp only [tx.Stack.prepare_udp_ip, udpReady, fastHeader, unsent, bind_ok, uncurry_apply_pair],
    by unfold tx.Stack.prepare_udp_eth tx.Stack.prepare_udp_eth_unit
       simp only [udpReady, ipRefused, unsent, bind_ok, uncurry_apply_pair],
    iface_prepare_udp_refused_after_lower tcp udp s t tIdle u offered next holder startNetwork outer offer why _ _ _ lowerOffer
      udpReady tcpIdle quiet networkRefused unsent lower⟩

theorem prepare_udp_ip_refused_any_eq (s : Stack R MB)
    (t tIdle : fictionet_layer_tcp.Tcp T B G C O) (u offered next : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (inner nextInner : layer.Pending (Frame U32))
    (outer : layer.Pending (IpSend U32 Unit))
    (offer : layer.Header (IpSend U32 Unit)) (why : SendRefusal) (finalNetwork : _)
    (lowerOffer : Option (layer.Header fictionet_interface_frames.Device))
    (udpReady : (udpLayer udp).prepare u s.last_now = ok (some offer, offered))
    (tcpIdle : s.turn = .First → (tcpLayer tcp).prepare t s.last_now = ok (none, tIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare ⟨s.link, s.ip, inner⟩ s.last_now =
      ok (none, ⟨s.link, s.ip, nextInner⟩))
    (refused : (ipLayer R MB).header s.ip offer.requested = ok (.Never why, s.ip))
    (unsent : (udpLayer udp).unsent offered s.last_now why = ok next)
    (lower : (networkTakes R MB).LayerInst.prepare ⟨s.link, s.ip, nextInner⟩ s.last_now =
      ok (lowerOffer, finalNetwork)) :
    tx.Stack.prepare_udp_ip udp s u = ok (.Retry, { s with turn := .First }, next) ∧
    tx.Stack.prepare_udp_eth udp s u = ok (.Retry, { s with turn := .First }, next) ∧
    ifacePrepare tcp udp R MB
      ⟨⟨s.link, s.ip, inner⟩, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
        s.turn, holder⟩, outer⟩ s.last_now =
      ok (lowerOffer, ⟨finalNetwork, ⟨tcp_after_preference s.turn t tIdle, fictionet_layer_tcp.PROTOCOL,
        next, fictionet_layer_udp.PROTOCOL, .First, holder⟩,
        lowerOffer.elim .Nothing (fun _ => .Lower)⟩) :=
  prepare_udp_ip_refused_after_lower tcp udp s t tIdle u offered next holder ⟨s.link, s.ip, inner⟩ nextInner
    outer offer why finalNetwork lowerOffer udpReady tcpIdle quiet refused unsent lower

/-- On either medium and either turn, if the destination and next hop are
disabled on the link, the fused check and joined refusal report the same
local-network error for UDP. -/
theorem prepare_udp_ip_link_disabled_after_lower (s : Stack R MB)
    (t tIdle : fictionet_layer_tcp.Tcp T B G C O) (u offered next : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (startNetwork : _) (nextInner : layer.Pending (Frame U32))
    (outer : layer.Pending (IpSend U32 Unit))
    (offer : layer.Header (IpSend U32 Unit)) (header : layer.Header (Frame U32)) (finalNetwork : _)
    (lowerOffer : Option (layer.Header fictionet_interface_frames.Device))
    (udpReady : (udpLayer udp).prepare u s.last_now = ok (some offer, offered))
    (tcpIdle : s.turn = .First → (tcpLayer tcp).prepare t s.last_now = ok (none, tIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare startNetwork s.last_now =
      ok (none, ⟨s.link, s.ip, nextInner⟩))
    (ipReady : (ipLayer R MB).header s.ip offer.requested = ok (.Now header, s.ip))
    (destination : LinkEffect.v6DisabledHop s.link offer.requested.destination)
    (nextHop : LinkEffect.v6DisabledHop s.link header.requested.next_hop)
    (headerBound : header.len.val ≤ U32.max)
    (unsent : (udpLayer udp).unsent offered s.last_now .LocalNetwork = ok next)
    (lower : (networkTakes R MB).LayerInst.prepare ⟨s.link, s.ip, nextInner⟩ s.last_now =
      ok (lowerOffer, finalNetwork)) :
    tx.Stack.prepare_udp_ip udp s u = ok (.Retry, { s with turn := .First }, next) ∧
    tx.Stack.prepare_udp_eth udp s u = ok (.Retry, { s with turn := .First }, next) ∧
    ifacePrepare tcp udp R MB
      ⟨startNetwork, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
        s.turn, holder⟩, outer⟩ s.last_now =
      ok (lowerOffer, ⟨finalNetwork, ⟨tcp_after_preference s.turn t tIdle, fictionet_layer_tcp.PROTOCOL,
        next, fictionet_layer_udp.PROTOCOL, .First, holder⟩,
        lowerOffer.elim .Nothing (fun _ => .Lower)⟩) := by
  have noFamily := LinkEffect.unsupported_family linkMem s.link offer.requested.destination destination
  have fast : tx.Stack.tx_ip_header { s with turn := .Second } offer.requested = ok (.Never .LocalNetwork) :=
    tx_ip_header_from_ready_turn s .Second offer.requested header false noFamily ipReady
  obtain ⟨_, _, decision⟩ := LinkEffect.decide_of_header linkMem (.disabledV6 nextHop)
  have preparedLink : Link.prepare_header linkMem s.link header.requested = ok (.Never .LocalNetwork, s.link) := by
    unfold Link.prepare_header
    rw [LinkEffect.decide_of_run linkMem decision, bind_ok]
    rfl
  obtain ⟨fastLink, joinedLink⟩ := LinkEffect.send_to_header linkMem s.link header.requested
    (.Never .LocalNetwork) s.link preparedLink
  have converts := ip_prepared_refusal_eq s.ip .LocalNetwork header.len headerBound
  have localRefusal : tx.transport_refusal .LocalNetwork header.len = ok .LocalNetwork := rfl
  rw [localRefusal] at converts
  have networkRefused : (networkTakes R MB).LayerInst.header ⟨s.link, s.ip, nextInner⟩ offer.requested =
      ok (.Never .LocalNetwork, ⟨s.link, s.ip, nextInner⟩) := by
    change layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipTakes R MB) (ipLayer R MB)
      linkTakes linkTold (ipLearns R MB) ⟨s.link, s.ip, nextInner⟩ offer.requested = _
    unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
    rw [ipReady, bind_ok]
    change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header linkMem s.link header.requested =
      ok (.Never .LocalNetwork, s.link) at joinedLink
    simp only [joinedLink, converts, bind_ok, uncurry_apply_pair]
  have joined := iface_prepare_udp_refused_after_lower tcp udp s t tIdle u offered next holder startNetwork outer offer
    .LocalNetwork _ _ _ lowerOffer udpReady tcpIdle quiet networkRefused unsent lower
  have ipRaw : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      (ipMem R MB) s.ip offer.requested = ok (.Now header, s.ip) := ipReady
  unfold ipMem at ipRaw
  change Link.send_to linkMem s.link header.requested = ok (.Never .LocalNetwork, s.link) at fastLink
  unfold linkMem at fastLink
  change fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    udp u s.last_now = _ at udpReady
  change fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
    udp offered s.last_now .LocalNetwork = _ at unsent
  exact ⟨by simp only [tx.Stack.prepare_udp_ip, udpReady, fast, unsent, bind_ok, uncurry_apply_pair],
    by unfold tx.Stack.prepare_udp_eth tx.Stack.prepare_udp_eth_unit
       simp only [udpReady, ipRaw, fastLink, localRefusal, unsent, bind_ok, uncurry_apply_pair],
    joined⟩

theorem prepare_udp_ip_link_disabled_eq (s : Stack R MB)
    (t tIdle : fictionet_layer_tcp.Tcp T B G C O) (u offered next : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (inner nextInner : layer.Pending (Frame U32))
    (outer : layer.Pending (IpSend U32 Unit))
    (offer : layer.Header (IpSend U32 Unit)) (header : layer.Header (Frame U32)) (finalNetwork : _)
    (lowerOffer : Option (layer.Header fictionet_interface_frames.Device))
    (udpReady : (udpLayer udp).prepare u s.last_now = ok (some offer, offered))
    (tcpIdle : s.turn = .First → (tcpLayer tcp).prepare t s.last_now = ok (none, tIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare ⟨s.link, s.ip, inner⟩ s.last_now =
      ok (none, ⟨s.link, s.ip, nextInner⟩))
    (ipReady : (ipLayer R MB).header s.ip offer.requested = ok (.Now header, s.ip))
    (destination : LinkEffect.v6DisabledHop s.link offer.requested.destination)
    (nextHop : LinkEffect.v6DisabledHop s.link header.requested.next_hop)
    (headerBound : header.len.val ≤ U32.max)
    (unsent : (udpLayer udp).unsent offered s.last_now .LocalNetwork = ok next)
    (lower : (networkTakes R MB).LayerInst.prepare ⟨s.link, s.ip, nextInner⟩ s.last_now =
      ok (lowerOffer, finalNetwork)) :
    tx.Stack.prepare_udp_ip udp s u = ok (.Retry, { s with turn := .First }, next) ∧
    tx.Stack.prepare_udp_eth udp s u = ok (.Retry, { s with turn := .First }, next) ∧
    ifacePrepare tcp udp R MB
      ⟨⟨s.link, s.ip, inner⟩, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
        s.turn, holder⟩, outer⟩ s.last_now =
      ok (lowerOffer, ⟨finalNetwork, ⟨tcp_after_preference s.turn t tIdle, fictionet_layer_tcp.PROTOCOL,
        next, fictionet_layer_udp.PROTOCOL, .First, holder⟩,
        lowerOffer.elim .Nothing (fun _ => .Lower)⟩) :=
  prepare_udp_ip_link_disabled_after_lower tcp udp s t tIdle u offered next holder
    ⟨s.link, s.ip, inner⟩ nextInner outer offer header finalNetwork lowerOffer
    udpReady tcpIdle quiet ipReady destination nextHop headerBound unsent lower

/-- IP's wait for UDP and its resulting requests are identical on both media and both turns. -/
theorem prepare_udp_ip_wait_after_lower (s : Stack R MB)
    (t tIdle : fictionet_layer_tcp.Tcp T B G C O) (u offered next : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (startNetwork : _) (nextInner : layer.Pending (Frame U32))
    (outer : layer.Pending (IpSend U32 Unit))
    (offer : layer.Header (IpSend U32 Unit)) (ip finalNetwork : _)
    (lowerOffer : Option (layer.Header fictionet_interface_frames.Device))
    (udpReady : (udpLayer udp).prepare u s.last_now = ok (some offer, offered))
    (tcpIdle : s.turn = .First → (tcpLayer tcp).prepare t s.last_now = ok (none, tIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare startNetwork s.last_now =
      ok (none, ⟨s.link, s.ip, nextInner⟩))
    (waiting : (ipLayer R MB).header s.ip offer.requested = ok (.Later, s.ip))
    (want : (ipLayer R MB).want s.ip s.last_now offer.requested = ok ip)
    (noResolution : (networkTakes R MB).LayerInst.resolving_v6 ⟨s.link, ip, nextInner⟩ offer.requested =
      ok (none, ⟨s.link, ip, nextInner⟩))
    (deferred : (udpLayer udp).deferred offered s.last_now = ok next)
    (lower : (networkTakes R MB).LayerInst.prepare ⟨s.link, ip, nextInner⟩ s.last_now =
      ok (lowerOffer, finalNetwork)) :
    tx.Stack.prepare_udp_ip udp s u = ok (.Retry, { s with ip, turn := .First }, next) ∧
    tx.Stack.prepare_udp_eth udp s u = ok (.Retry, { s with ip, turn := .First }, next) ∧
    ifacePrepare tcp udp R MB
      ⟨startNetwork, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
        s.turn, holder⟩, outer⟩ s.last_now =
      ok (lowerOffer, ⟨finalNetwork, ⟨tcp_after_preference s.turn t tIdle, fictionet_layer_tcp.PROTOCOL,
        next, fictionet_layer_udp.PROTOCOL, .First, holder⟩,
        lowerOffer.elim .Nothing (fun _ => .Lower)⟩) := by
  have fastHeader := tx_ip_header_nonready_eq s .Second offer.requested .Later waiting
    (fun _ impossible => by cases impossible)
  have networkHeader : (networkTakes R MB).LayerInst.header ⟨s.link, s.ip, nextInner⟩ offer.requested =
      ok (.Later, ⟨s.link, s.ip, nextInner⟩) := by
    change layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipTakes R MB) (ipLayer R MB)
      linkTakes linkTold (ipLearns R MB) ⟨s.link, s.ip, nextInner⟩ offer.requested = _
    unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
    rw [waiting, bind_ok]
    simp only [uncurry_apply_pair, bind_ok]
  have networkWant : (networkTakes R MB).LayerInst.want ⟨s.link, s.ip, nextInner⟩ s.last_now offer.requested =
      ok ⟨s.link, ip, nextInner⟩ := by
    change layer.Chain.Insts.Fictionet_coreLayerLayer.want (ipTakes R MB) (ipLayer R MB)
      linkTakes linkTold (ipLearns R MB) ⟨s.link, s.ip, nextInner⟩ s.last_now offer.requested = _
    unfold layer.Chain.Insts.Fictionet_coreLayerLayer.want
    rw [waiting, bind_ok]
    change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
      (ipMem R MB) s.ip s.last_now offer.requested = _ at want
    simp only [uncurry_apply_pair, want, bind_ok]
  have joined := iface_prepare_udp_wait_after_lower tcp udp s t tIdle u offered offered next holder startNetwork outer offer
    _ _ _ _ lowerOffer udpReady tcpIdle quiet networkHeader networkWant none noResolution rfl deferred lower
  have ipWait : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      (ipMem R MB) s.ip offer.requested = ok (.Later, s.ip) := waiting
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
    (ipMem R MB) s.ip s.last_now offer.requested = _ at want
  unfold ipMem at ipWait want
  change fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    udp u s.last_now = _ at udpReady
  change fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
    udp offered s.last_now = _ at deferred
  exact ⟨by simp only [tx.Stack.prepare_udp_ip, udpReady, fastHeader, want, deferred, bind_ok, uncurry_apply_pair],
    by unfold tx.Stack.prepare_udp_eth tx.Stack.prepare_udp_eth_unit
       simp only [udpReady, ipWait, want, deferred, bind_ok, uncurry_apply_pair],
    joined⟩

/-- IP's wait for UDP and its resulting requests are identical on both media and both turns. -/
theorem prepare_udp_ip_wait_any_eq (s : Stack R MB)
    (t tIdle : fictionet_layer_tcp.Tcp T B G C O) (u offered next : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (inner nextInner : layer.Pending (Frame U32))
    (outer : layer.Pending (IpSend U32 Unit))
    (offer : layer.Header (IpSend U32 Unit)) (ip finalNetwork : _)
    (lowerOffer : Option (layer.Header fictionet_interface_frames.Device))
    (udpReady : (udpLayer udp).prepare u s.last_now = ok (some offer, offered))
    (tcpIdle : s.turn = .First → (tcpLayer tcp).prepare t s.last_now = ok (none, tIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare ⟨s.link, s.ip, inner⟩ s.last_now =
      ok (none, ⟨s.link, s.ip, nextInner⟩))
    (waiting : (ipLayer R MB).header s.ip offer.requested = ok (.Later, s.ip))
    (want : (ipLayer R MB).want s.ip s.last_now offer.requested = ok ip)
    (noResolution : (networkTakes R MB).LayerInst.resolving_v6 ⟨s.link, ip, nextInner⟩ offer.requested =
      ok (none, ⟨s.link, ip, nextInner⟩))
    (deferred : (udpLayer udp).deferred offered s.last_now = ok next)
    (lower : (networkTakes R MB).LayerInst.prepare ⟨s.link, ip, nextInner⟩ s.last_now =
      ok (lowerOffer, finalNetwork)) :
    tx.Stack.prepare_udp_ip udp s u = ok (.Retry, { s with ip, turn := .First }, next) ∧
    tx.Stack.prepare_udp_eth udp s u = ok (.Retry, { s with ip, turn := .First }, next) ∧
    ifacePrepare tcp udp R MB
      ⟨⟨s.link, s.ip, inner⟩, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
        s.turn, holder⟩, outer⟩ s.last_now =
      ok (lowerOffer, ⟨finalNetwork, ⟨tcp_after_preference s.turn t tIdle, fictionet_layer_tcp.PROTOCOL,
        next, fictionet_layer_udp.PROTOCOL, .First, holder⟩,
        lowerOffer.elim .Nothing (fun _ => .Lower)⟩) :=
  prepare_udp_ip_wait_after_lower tcp udp s t tIdle u offered next holder ⟨s.link, s.ip, inner⟩ nextInner
    outer offer ip finalNetwork lowerOffer udpReady tcpIdle quiet waiting want noResolution deferred lower

/-- The Ethernet wait for UDP retains the Link header writeback, asks that
same Link to resolve the next hop, defers UDP, and passes its turn on either
starting turn. -/
theorem prepare_udp_eth_link_wait_after_lower (s : Stack R MB)
    (t tIdle : fictionet_layer_tcp.Tcp T B G C O) (u offered marked next : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (startNetwork : _) (nextInner : layer.Pending (Frame U32))
    (outer : layer.Pending (IpSend U32 Unit))
    (offer : layer.Header (IpSend U32 Unit)) (header : layer.Header (Frame U32))
    (link waiting finalNetwork : _) (lowerOffer : Option (layer.Header fictionet_interface_frames.Device))
    (udpReady : (udpLayer udp).prepare u s.last_now = ok (some offer, offered))
    (tcpIdle : s.turn = .First → (tcpLayer tcp).prepare t s.last_now = ok (none, tIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare startNetwork s.last_now =
      ok (none, ⟨s.link, s.ip, nextInner⟩))
    (ready : (ipLayer R MB).header s.ip offer.requested = ok (.Now header, s.ip))
    (unresolved : Link.prepare_header linkMem s.link header.requested = ok (.Later, link))
    (want : linkTakes.LayerInst.want link s.last_now header.requested = ok waiting)
    (token : Option U64)
    (resolving : linkTakes.LayerInst.resolving_v6 waiting header.requested = ok (token, waiting))
    (recorded : (match (generalizing := false) token with
      | none => ok offered
      | some resolution => (udpLayer udp).waiting_for_v6 offered resolution) = ok marked)
    (deferred : (udpLayer udp).deferred marked s.last_now = ok next)
    (lower : (networkTakes R MB).LayerInst.prepare ⟨waiting, s.ip, nextInner⟩ s.last_now =
      ok (lowerOffer, finalNetwork)) :
    tx.Stack.prepare_udp_eth udp s u =
      ok (.Retry, { s with
        link := waiting
        link_due := if waiting.due < waiting.arp_due then waiting.due else waiting.arp_due
        turn := .First }, next) ∧
    ifacePrepare tcp udp R MB
      ⟨startNetwork, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
        s.turn, holder⟩, outer⟩ s.last_now =
      ok (lowerOffer, ⟨finalNetwork, ⟨tcp_after_preference s.turn t tIdle, fictionet_layer_tcp.PROTOCOL,
        next, fictionet_layer_udp.PROTOCOL, .First, holder⟩,
        lowerOffer.elim .Nothing (fun _ => .Lower)⟩) := by
  obtain ⟨fastLink, joinedLink⟩ := LinkEffect.send_to_header linkMem s.link header.requested .Later link unresolved
  have networkHeader : (networkTakes R MB).LayerInst.header ⟨s.link, s.ip, nextInner⟩ offer.requested =
      ok (.Later, ⟨link, s.ip, nextInner⟩) := by
    change layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipTakes R MB) (ipLayer R MB)
      linkTakes linkTold (ipLearns R MB) ⟨s.link, s.ip, nextInner⟩ offer.requested = _
    unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
    rw [ready, bind_ok]
    change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header linkMem s.link header.requested =
      ok (.Later, link) at joinedLink
    simp only [joinedLink, uncurry_apply_pair, bind_ok]
  have networkWant : (networkTakes R MB).LayerInst.want ⟨link, s.ip, nextInner⟩ s.last_now offer.requested =
      ok ⟨waiting, s.ip, nextInner⟩ := by
    change layer.Chain.Insts.Fictionet_coreLayerLayer.want (ipTakes R MB) (ipLayer R MB)
      linkTakes linkTold (ipLearns R MB) ⟨link, s.ip, nextInner⟩ s.last_now offer.requested = _
    unfold layer.Chain.Insts.Fictionet_coreLayerLayer.want
    rw [ready, bind_ok, uncurry_apply_pair]
    change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
      linkMem link s.last_now header.requested = _ at want
    simp only [want, bind_ok]
  have networkResolving :
      layer.Chain.Insts.Fictionet_coreLayerLayer.resolving_v6 (ipTakes R MB) (ipLayer R MB)
        linkTakes linkTold (ipLearns R MB) ⟨waiting, s.ip, nextInner⟩ offer.requested =
      ok (token, ⟨waiting, s.ip, nextInner⟩) := by
    unfold layer.Chain.Insts.Fictionet_coreLayerLayer.resolving_v6
    rw [ready, bind_ok]
    change (do
      let (token, link) ← linkTakes.LayerInst.resolving_v6 waiting header.requested
      ok (token, (⟨link, s.ip, nextInner⟩ : layer.Chain _ _ (IpSend U32 Unit) (Frame U32) SendRefusal))) =
        ok (token, ⟨waiting, s.ip, nextInner⟩)
    rw [resolving, bind_ok]
    rfl
  refine ⟨?_, iface_prepare_udp_wait_after_lower tcp udp s t tIdle u offered marked next holder startNetwork outer offer
    _ _ _ _ lowerOffer udpReady tcpIdle quiet networkHeader networkWant token networkResolving recorded deferred lower⟩
  have ipRaw : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      (ipMem R MB) s.ip offer.requested = ok (.Now header, s.ip) := ready
  unfold ipMem at ipRaw
  change Link.send_to linkMem s.link header.requested = ok (.Later, link) at fastLink
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want linkMem link s.last_now header.requested = _ at want
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6
    linkMem waiting header.requested = _ at resolving
  unfold linkMem at fastLink want resolving
  change fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    udp u s.last_now = _ at udpReady
  change fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
    udp marked s.last_now = _ at deferred
  unfold tx.Stack.prepare_udp_eth tx.Stack.prepare_udp_eth_unit tx.Stack.prepare_udp_unresolved_eth
  simp only [udpReady, ipRaw, fastLink, want, resolving, bind_ok, uncurry_apply_pair]
  cases token <;> dsimp only at recorded ⊢ <;> rw [recorded, bind_ok] <;>
    (by_cases due : waiting.due < waiting.arp_due <;>
      simp only [deferred, Stack.sync_link_due, due, ↓reduceIte, bind_ok, uncurry_apply_pair])

theorem prepare_udp_eth_link_wait_any_eq (s : Stack R MB)
    (t tIdle : fictionet_layer_tcp.Tcp T B G C O) (u offered marked next : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (inner nextInner : layer.Pending (Frame U32))
    (outer : layer.Pending (IpSend U32 Unit))
    (offer : layer.Header (IpSend U32 Unit)) (header : layer.Header (Frame U32))
    (link waiting finalNetwork : _) (lowerOffer : Option (layer.Header fictionet_interface_frames.Device))
    (udpReady : (udpLayer udp).prepare u s.last_now = ok (some offer, offered))
    (tcpIdle : s.turn = .First → (tcpLayer tcp).prepare t s.last_now = ok (none, tIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare ⟨s.link, s.ip, inner⟩ s.last_now =
      ok (none, ⟨s.link, s.ip, nextInner⟩))
    (ready : (ipLayer R MB).header s.ip offer.requested = ok (.Now header, s.ip))
    (unresolved : Link.prepare_header linkMem s.link header.requested = ok (.Later, link))
    (want : linkTakes.LayerInst.want link s.last_now header.requested = ok waiting)
    (token : Option U64)
    (resolving : linkTakes.LayerInst.resolving_v6 waiting header.requested = ok (token, waiting))
    (recorded : (match (generalizing := false) token with
      | none => ok offered
      | some resolution => (udpLayer udp).waiting_for_v6 offered resolution) = ok marked)
    (deferred : (udpLayer udp).deferred marked s.last_now = ok next)
    (lower : (networkTakes R MB).LayerInst.prepare ⟨waiting, s.ip, nextInner⟩ s.last_now =
      ok (lowerOffer, finalNetwork)) :
    tx.Stack.prepare_udp_eth udp s u =
      ok (.Retry, { s with
        link := waiting
        link_due := if waiting.due < waiting.arp_due then waiting.due else waiting.arp_due
        turn := .First }, next) ∧
    ifacePrepare tcp udp R MB
      ⟨⟨s.link, s.ip, inner⟩, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
        s.turn, holder⟩, outer⟩ s.last_now =
      ok (lowerOffer, ⟨finalNetwork, ⟨tcp_after_preference s.turn t tIdle, fictionet_layer_tcp.PROTOCOL,
        next, fictionet_layer_udp.PROTOCOL, .First, holder⟩,
        lowerOffer.elim .Nothing (fun _ => .Lower)⟩) :=
  prepare_udp_eth_link_wait_after_lower tcp udp s t tIdle u offered marked next holder ⟨s.link, s.ip, inner⟩ nextInner
    outer offer header link waiting finalNetwork lowerOffer udpReady tcpIdle quiet ready unresolved want token
    resolving recorded deferred lower

/-- Both Ethernet preparations forward the Link refusal in UDP payload units
and retain the Link header writeback on either starting turn. -/
theorem prepare_udp_eth_link_refused_after_lower (s : Stack R MB)
    (t tIdle : fictionet_layer_tcp.Tcp T B G C O) (u offered next : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (startNetwork : _) (nextInner : layer.Pending (Frame U32))
    (outer : layer.Pending (IpSend U32 Unit))
    (offer : layer.Header (IpSend U32 Unit)) (header : layer.Header (Frame U32)) (why reported : SendRefusal)
    (link finalNetwork : _) (lowerOffer : Option (layer.Header fictionet_interface_frames.Device))
    (udpReady : (udpLayer udp).prepare u s.last_now = ok (some offer, offered))
    (tcpIdle : s.turn = .First → (tcpLayer tcp).prepare t s.last_now = ok (none, tIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare startNetwork s.last_now =
      ok (none, ⟨s.link, s.ip, nextInner⟩))
    (ready : (ipLayer R MB).header s.ip offer.requested = ok (.Now header, s.ip))
    (refused : Link.prepare_header linkMem s.link header.requested = ok (.Never why, link))
    (headerBound : header.len.val ≤ U32.max)
    (refusal : tx.transport_refusal why header.len = ok reported)
    (unsent : (udpLayer udp).unsent offered s.last_now reported = ok next)
    (lower : (networkTakes R MB).LayerInst.prepare ⟨link, s.ip, nextInner⟩ s.last_now =
      ok (lowerOffer, finalNetwork)) :
    tx.Stack.prepare_udp_eth udp s u = ok (.Retry, { s with link, turn := .First }, next) ∧
    ifacePrepare tcp udp R MB
      ⟨startNetwork, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
        s.turn, holder⟩, outer⟩ s.last_now =
      ok (lowerOffer, ⟨finalNetwork, ⟨tcp_after_preference s.turn t tIdle, fictionet_layer_tcp.PROTOCOL,
        next, fictionet_layer_udp.PROTOCOL, .First, holder⟩,
        lowerOffer.elim .Nothing (fun _ => .Lower)⟩) := by
  obtain ⟨fastLink, joinedLink⟩ :=
    LinkEffect.send_to_header linkMem s.link header.requested (.Never why) link refused
  have networkHeader : (networkTakes R MB).LayerInst.header ⟨s.link, s.ip, nextInner⟩ offer.requested =
      ok (.Never reported, ⟨link, s.ip, nextInner⟩) := by
    change layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipTakes R MB) (ipLayer R MB)
      linkTakes linkTold (ipLearns R MB) ⟨s.link, s.ip, nextInner⟩ offer.requested = _
    unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
    rw [ready, bind_ok]
    change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header linkMem s.link header.requested =
      ok (.Never why, link) at joinedLink
    have converts := ip_prepared_refusal_eq s.ip why header.len headerBound
    rw [refusal] at converts
    simp only [joinedLink, converts, uncurry_apply_pair, bind_ok]
  refine ⟨?_, iface_prepare_udp_refused_after_lower tcp udp s t tIdle u offered next holder startNetwork outer offer reported
    _ _ _ lowerOffer udpReady tcpIdle quiet networkHeader unsent lower⟩
  have ipRaw : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      (ipMem R MB) s.ip offer.requested = ok (.Now header, s.ip) := ready
  unfold ipMem at ipRaw
  change Link.send_to linkMem s.link header.requested = ok (.Never why, link) at fastLink
  unfold linkMem at fastLink
  change fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    udp u s.last_now = _ at udpReady
  change fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
    udp offered s.last_now reported = _ at unsent
  unfold tx.Stack.prepare_udp_eth tx.Stack.prepare_udp_eth_unit
  simp only [udpReady, ipRaw, fastLink, refusal, unsent, bind_ok, uncurry_apply_pair]

theorem prepare_udp_eth_link_refused_any_eq (s : Stack R MB)
    (t tIdle : fictionet_layer_tcp.Tcp T B G C O) (u offered next : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (inner nextInner : layer.Pending (Frame U32))
    (outer : layer.Pending (IpSend U32 Unit))
    (offer : layer.Header (IpSend U32 Unit)) (header : layer.Header (Frame U32)) (why reported : SendRefusal)
    (link finalNetwork : _) (lowerOffer : Option (layer.Header fictionet_interface_frames.Device))
    (udpReady : (udpLayer udp).prepare u s.last_now = ok (some offer, offered))
    (tcpIdle : s.turn = .First → (tcpLayer tcp).prepare t s.last_now = ok (none, tIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare ⟨s.link, s.ip, inner⟩ s.last_now =
      ok (none, ⟨s.link, s.ip, nextInner⟩))
    (ready : (ipLayer R MB).header s.ip offer.requested = ok (.Now header, s.ip))
    (refused : Link.prepare_header linkMem s.link header.requested = ok (.Never why, link))
    (headerBound : header.len.val ≤ U32.max)
    (refusal : tx.transport_refusal why header.len = ok reported)
    (unsent : (udpLayer udp).unsent offered s.last_now reported = ok next)
    (lower : (networkTakes R MB).LayerInst.prepare ⟨link, s.ip, nextInner⟩ s.last_now =
      ok (lowerOffer, finalNetwork)) :
    tx.Stack.prepare_udp_eth udp s u = ok (.Retry, { s with link, turn := .First }, next) ∧
    ifacePrepare tcp udp R MB
      ⟨⟨s.link, s.ip, inner⟩, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
        s.turn, holder⟩, outer⟩ s.last_now =
      ok (lowerOffer, ⟨finalNetwork, ⟨tcp_after_preference s.turn t tIdle, fictionet_layer_tcp.PROTOCOL,
        next, fictionet_layer_udp.PROTOCOL, .First, holder⟩,
        lowerOffer.elim .Nothing (fun _ => .Lower)⟩) :=
  prepare_udp_eth_link_refused_after_lower tcp udp s t tIdle u offered next holder ⟨s.link, s.ip, inner⟩ nextInner
    outer offer header why reported link finalNetwork lowerOffer udpReady tcpIdle quiet ready refused
    headerBound refusal unsent lower

#print axioms pair_prepare_udp_ready
#print axioms prepare_udp_ip_ready_any_eq
#print axioms prepare_udp_eth_ready_any_eq
#print axioms prepare_udp_ip_refused_any_eq
#print axioms prepare_udp_ip_link_disabled_eq
#print axioms prepare_udp_ip_wait_any_eq
#print axioms prepare_udp_eth_link_wait_any_eq
#print axioms prepare_udp_eth_link_refused_any_eq

end StackGlue
