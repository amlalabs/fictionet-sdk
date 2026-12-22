import StackProofs.Top.Driven.PrepareLower
import FictionetStack.Groups.tx_UdpIpStep
import FictionetStack.Groups.tx_UdpIpStep_Insts_CoreCloneClone_clone
import StackProofs.Effect.Tx.PrepareUdpIp
import FictionetStack.Groups.Upper

/-! # Preparing a UDP packet on an idle bare IP link -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_core
open fictionet_interface_datagrams (IpSend)

set_option autoImplicit false

namespace StackGlue

open StackDriven.Prepare (networkTakes ifacePrepare)

variable {R MB : Usize} {T B G C O X U P D A : Type}

private abbrev udpLayer (udp : fictionet_layer_udp.memory.Memory X U P D A) :=
  fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal udp

/-- Both prepare calls select the same UDP payload and offset, retain the
same transport states, and leave the transport turn at UDP. The network
premises describe a lower chain that is idle and adds no link header. -/
theorem prepare_udp_ip_ready_eq
    (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
    (udp : fictionet_layer_udp.memory.Memory X U P D A)
    (s : Stack R MB) (t : fictionet_layer_tcp.Tcp T B G C O)
    (u next : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (outer : layer.Pending (IpSend U32 Unit))
    (inner nextInner : layer.Pending (fictionet_interface_packets.Frame U32))
    (offer : layer.Header (IpSend U32 Unit))
    (header : layer.Header (fictionet_interface_packets.Frame U32))
    (device : fictionet_interface_frames.Device) (total : Usize)
    (udpTurn : s.turn = .Second)
    (prepared : (udpLayer udp).prepare u s.last_now = ok (some offer, next))
    (quiet : (networkTakes R MB).LayerInst.prepare ⟨s.link, s.ip, inner⟩ s.last_now =
      ok (none, ⟨s.link, s.ip, nextInner⟩))
    (ipHeader : tx.Stack.tx_ip_header { s with turn := .Second } offer.requested = ok (.Now header))
    (networkHeader : (networkTakes R MB).LayerInst.header ⟨s.link, s.ip, nextInner⟩ offer.requested =
      ok (.Now ⟨header.len, device, header.least⟩, ⟨s.link, s.ip, nextInner⟩))
    (size : header.len + offer.len = ok total) (fits : ¬ total < header.least) :
    tx.Stack.prepare_udp_ip udp s u =
      ok (.Emit { hdr_len := header.len, total, request := offer.requested }, s, next) ∧
    ifacePrepare tcp udp R MB
      ⟨⟨s.link, s.ip, inner⟩,
        ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL, s.turn, holder⟩,
        outer⟩ s.last_now =
      ok (some ⟨total, device, 0#usize⟩,
        ⟨⟨s.link, s.ip, nextInner⟩,
          ⟨t, fictionet_layer_tcp.PROTOCOL, next, fictionet_layer_udp.PROTOCOL, .Second, holder⟩,
          .Upper header.len offer.requested total⟩) := by
  constructor
  · change fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      udp u s.last_now = _ at prepared
    have ran := (StackEffect.Tx.PrepareUdpIp.emit prepared ((StackEffect.Tx.tx_ip_header_turn _ .Second _).symm.trans ipHeader) size).run
    cases s
    cases udpTurn
    exact ran
  · unfold ifacePrepare layer.Chain.Insts.Fictionet_coreLayerLayer.prepare layer.prepare_through
    rw [quiet, bind_ok]
    dsimp only [uncurry_apply_pair]
    change fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare udp
      u s.last_now = _ at prepared
    unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.prepare
    change layer.Chain.Insts.Fictionet_coreLayerLayer.header (StackDriven.Prepare.ipTakes R MB)
      (StackDriven.Prepare.ipLayer R MB) StackDriven.Prepare.linkTakes StackDriven.Prepare.linkTold
      (StackDriven.Prepare.ipLearns R MB) ⟨s.link, s.ip, nextInner⟩ offer.requested = _ at networkHeader
    simp only [udpTurn, prepared, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, networkHeader, size, fits]

#print axioms prepare_udp_ip_ready_eq

end StackGlue
