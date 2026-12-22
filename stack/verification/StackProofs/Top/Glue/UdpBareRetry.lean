import StackProofs.Top.Glue.UdpIpWait
import StackProofs.Top.Glue.UdpRefusal
import FictionetStack.Groups.tx_UdpIpStep
import FictionetStack.Groups.tx_UdpIpStep_Insts_CoreCloneClone_clone
import StackProofs.Top.Glue.BareNetwork
import StackProofs.Effect.Tx.PrepareUdpIp

/-! # Bare-IP UDP preparation when IP cannot send yet -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_core

set_option autoImplicit false

namespace StackGlue

open StackDriven.Prepare (ipLayer networkTakes ifacePrepare)
open StackEffect.Tx (ipMem)

variable {R MB : Usize} {T B G C O X U P D A : Type}

/-- The bare-IP preparation and the join report the same IP refusal to UDP
and leave the same lower state and transport turn. -/
theorem prepare_udp_ip_refused_eq
    (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
    (udp : fictionet_layer_udp.memory.Memory X U P D A)
    (s : Stack R MB) (t : fictionet_layer_tcp.Tcp T B G C O)
    (u offered next : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (outer : layer.Pending (fictionet_interface_datagrams.IpSend U32 Unit))
    (offer : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (why : fictionet_interface_datagrams.SendRefusal)
    (turn : s.turn = .Second)
    (quiet : (networkTakes R MB).LayerInst.prepare ⟨s.link, s.ip, .Nothing⟩ s.last_now =
      ok (none, ⟨s.link, s.ip, .Nothing⟩))
    (prepared : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      udp u s.last_now = ok (some offer, offered))
    (refused : (ipLayer R MB).header s.ip offer.requested = ok (.Never why, s.ip))
    (unsent : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
      udp offered s.last_now why = ok next) :
    tx.Stack.prepare_udp_ip udp s u = ok (.Retry, { s with turn := .First }, next) ∧
    ifacePrepare tcp udp R MB
      ⟨⟨s.link, s.ip, .Nothing⟩,
        ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL, s.turn, holder⟩, outer⟩ s.last_now =
      ok (none, ⟨⟨s.link, s.ip, .Nothing⟩,
        ⟨t, fictionet_layer_tcp.PROTOCOL, next, fictionet_layer_udp.PROTOCOL, .First, holder⟩, .Nothing⟩) := by
  refine ⟨?_, (prepare_udp_eth_ip_refused_eq tcp udp s t u offered next holder outer
    offer why turn quiet prepared refused unsent).2⟩
  have header := tx_ip_header_nonready_eq s .Second offer.requested (.Never why) refused
    (fun _ different => by cases different)
  exact (StackEffect.Tx.PrepareUdpIp.never prepared ((StackEffect.Tx.tx_ip_header_turn _ .Second _).symm.trans header) unsent).run

/-- The bare-IP preparation and the join request the same IP work and
defer the same UDP offer when the lower prepares are idle. -/
theorem prepare_udp_ip_wait_eq
    (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
    (udp : fictionet_layer_udp.memory.Memory X U P D A)
    (s : Stack R MB) (t : fictionet_layer_tcp.Tcp T B G C O) (ip : _)
    (u offered next : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (outer : layer.Pending (fictionet_interface_datagrams.IpSend U32 Unit))
    (offer : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (turn : s.turn = .Second)
    (quiet : (networkTakes R MB).LayerInst.prepare ⟨s.link, s.ip, .Nothing⟩ s.last_now =
      ok (none, ⟨s.link, s.ip, .Nothing⟩))
    (prepared : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      udp u s.last_now = ok (some offer, offered))
    (wait : (ipLayer R MB).header s.ip offer.requested = ok (.Later, s.ip))
    (want : (ipLayer R MB).want s.ip s.last_now offer.requested = ok ip)
    (noResolution : (networkTakes R MB).LayerInst.resolving_v6 ⟨s.link, ip, .Nothing⟩ offer.requested =
      ok (none, ⟨s.link, ip, .Nothing⟩))
    (quietNext : (networkTakes R MB).LayerInst.prepare ⟨s.link, ip, .Nothing⟩ s.last_now =
      ok (none, ⟨s.link, ip, .Nothing⟩))
    (deferSend : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
      udp offered s.last_now = ok next) :
    tx.Stack.prepare_udp_ip udp s u = ok (.Retry, { s with ip, turn := .First }, next) ∧
    ifacePrepare tcp udp R MB
      ⟨⟨s.link, s.ip, .Nothing⟩,
        ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL, s.turn, holder⟩, outer⟩ s.last_now =
      ok (none, ⟨⟨s.link, ip, .Nothing⟩,
        ⟨t, fictionet_layer_tcp.PROTOCOL, next, fictionet_layer_udp.PROTOCOL, .First, holder⟩, .Nothing⟩) := by
  refine ⟨?_, (prepare_udp_eth_ip_wait_eq tcp udp s t ip u offered next holder outer
    offer turn quiet prepared wait want noResolution quietNext deferSend).2⟩
  have header := tx_ip_header_nonready_eq s .Second offer.requested .Later wait
    (fun _ different => by cases different)
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
    (ipMem R MB) s.ip s.last_now offer.requested = _ at want
  unfold ipMem at want
  exact (StackEffect.Tx.PrepareUdpIp.later prepared ((StackEffect.Tx.tx_ip_header_turn _ .Second _).symm.trans header) want deferSend).run

#print axioms prepare_udp_ip_refused_eq
#print axioms prepare_udp_ip_wait_eq

end StackGlue
