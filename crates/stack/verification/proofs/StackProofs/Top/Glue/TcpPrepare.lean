import StackProofs.Acceptance.OnMemory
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
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_link
open fictionet_interface_datagrams (IpSend)
open fictionet_interface_packets (Frame)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue

open StackDriven.Prepare (transportsTakes networkTakes ipLayer ipTakes ipLearns linkTold)
open StackEffect.Tx (ipMem)

variable {im : IpMemory} {T B G C O X U P D A : Type}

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
theorem tx_ip_header_from_ready (s : stackOn! lm im) (request : IpSend U32 Unit)
    (header : layer.Header (Frame U32)) (supported : Bool)
    (carried : Link.supports_family lm.mem s.link request.destination = ok supported)
    (ipReady : (ipLayer im).header s.ip request = ok (.Now header, s.ip)) :
    tx.Stack.tx_ip_header lm.mem im.mem { s with turn := .First } request =
      ok (if supported then .Now header else .Never .LocalNetwork) := by
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
    (ipMem im) s.ip request = _ at ipReady
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header at ipReady
  obtain ⟨_, read, equal⟩ := Library.bind_ok_inv ipReady
  obtain ⟨rfl, -⟩ := Library.ok_pair_inj equal
  have sameRequest : { request with options := () } = request := by
    have options : request.options = () := Subsingleton.elim _ _
    cases request
    cases options
    rfl
  unfold tx.Stack.tx_ip_header ipMem at *
  cases supported <;> simp only [carried, bind_ok, ↓reduceIte, sameRequest, read, Bool.false_eq_true]

/-- A ready IP answer on a supported family is the fast path's answer. -/
theorem tx_ip_header_now (s : stackOn! lm im) (request : IpSend U32 Unit)
    (header : layer.Header (Frame U32))
    (carried : Link.supports_family lm.mem s.link request.destination = ok true)
    (ipReady : (ipLayer im).header s.ip request = ok (.Now header, s.ip)) :
    tx.Stack.tx_ip_header lm.mem im.mem { s with turn := .First } request = ok (.Now header) := by
  exact tx_ip_header_from_ready s request header true carried ipReady

/-- The ready Ethernet and IP headers determine the joined header and the
prepared network state while retaining the pending network reservation. -/
theorem ethernet_network_header (s : stackOn! lm im)
    (pending : layer.Pending (Frame U32)) (request : IpSend U32 Unit)
    (header : layer.Header (Frame U32)) (link ip : _) (offset : Usize)
    (ipReady : (ipLayer im).header s.ip request = ok (.Now header, ip))
    (linkReady : lm.takes.LayerInst.header s.link header.requested =
      ok (.Now ⟨HEADER, (), MIN_FRAME⟩, link))
    (minFits : ¬ MIN_FRAME < HEADER) (ipLeast : HEADER + header.least = ok HEADER)
    (offsetSize : HEADER + header.len = ok offset) :
    (networkTakes lm im).LayerInst.header ⟨s.link, s.ip, pending⟩ request =
      ok (.Now ⟨offset, (), MIN_FRAME⟩, ⟨link, ip, pending⟩) := by
  change layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipTakes im) (ipLayer im)
    lm.takes linkTold (ipLearns im) ⟨s.link, s.ip, pending⟩ request = _
  unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
  rw [ipReady, bind_ok]
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
    lm.mem s.link header.requested = _ at linkReady
  simp only [linkReady, ipLeast, offsetSize, minFits, ↓reduceIte, bind_ok, uncurry_apply_pair]

end StackGlue
