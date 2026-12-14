import StackProofs.Top.Driven.IfaceChain
import FictionetStack.Groups.tx_Stack_prepare_udp_unresolved_eth
import LinkLayer.Effect.Header

/-! # UDP waiting for an Ethernet next hop -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue

open StackDriven.Prepare (ipTakes ipLayer ipLearns linkTakes linkTold networkTakes transportsTakes ifacePrepare)
open StackEffect.Tx (ipMem linkMem)

variable {R MB : Usize} {T B G C O X U P D A : Type}

private theorem pair_defer_udp
    (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
    (udp : fictionet_layer_udp.memory.Memory X U P D A)
    (t : fictionet_layer_tcp.Tcp T B G C O) (u : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (now : U64) :
    (transportsTakes tcp udp).LayerInst.deferred
      ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL, .Second, holder⟩ now =
      (do
        let next ← fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
          udp u now
        ok ⟨t, fictionet_layer_tcp.PROTOCOL, next, fictionet_layer_udp.PROTOCOL, .First, holder⟩) := by
  unfold transportsTakes
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable]
  unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.deferred
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]

/-- When IP has a header and its Ethernet next hop needs resolution, both
paths ask Link to resolve the same hop, defer the same UDP send, and pass
the turn to TCP. The interface reads back the resulting Link deadline. -/
theorem prepare_udp_unresolved_eth_eq
    (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
    (udp : fictionet_layer_udp.memory.Memory X U P D A)
    (s : Stack R MB) (t : fictionet_layer_tcp.Tcp T B G C O)
    (u : fictionet_layer_udp.Udp X U P D A) (holder : layer.Turn)
    (inner : layer.Pending (fictionet_interface_packets.Frame U32))
    (request : fictionet_interface_datagrams.IpSend U32 Unit) (header : _)
    (headerNow : (ipLayer R MB).header s.ip request = ok (.Now header, s.ip)) :
    tx.Stack.prepare_udp_unresolved_eth udp s u s.last_now header.requested =
      (do
        let lower ← (networkTakes R MB).LayerInst.want ⟨s.link, s.ip, inner⟩ s.last_now request
        let stack ← Stack.sync_link_due { s with link := lower.lower, ip := lower.upper }
        let pair ← (transportsTakes tcp udp).LayerInst.deferred
          ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL, .Second, holder⟩ s.last_now
        ok ({ stack with turn := pair.turn }, pair.second)) := by
  have want :
      (networkTakes R MB).LayerInst.want ⟨s.link, s.ip, inner⟩ s.last_now request =
        (do
          let link ← linkTakes.LayerInst.want s.link s.last_now header.requested
          ok ⟨link, s.ip, inner⟩) := by
    change layer.Chain.Insts.Fictionet_coreLayerLayer.want (ipTakes R MB) (ipLayer R MB)
      linkTakes linkTold (ipLearns R MB) ⟨s.link, s.ip, inner⟩ s.last_now request = _
    unfold layer.Chain.Insts.Fictionet_coreLayerLayer.want
    rw [headerNow, bind_ok]
    rfl
  unfold tx.Stack.prepare_udp_unresolved_eth
  rw [want, pair_defer_udp tcp udp t u holder]
  simp only [Std.bind_assoc, bind_ok]

/-- The public Ethernet preparation and the join request resolution and defer
the same UDP offer. The join then runs the lower prepare, which may produce
a frame before the next transport turn. -/
theorem prepare_udp_eth_link_wait_eq
    (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
    (udp : fictionet_layer_udp.memory.Memory X U P D A)
    (s : Stack R MB) (t : fictionet_layer_tcp.Tcp T B G C O)
    (u offered after : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (outer : layer.Pending (fictionet_interface_datagrams.IpSend U32 Unit))
    (offer : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (header : layer.Header (fictionet_interface_packets.Frame U32))
    (waiting : _) (nextNetwork : _)
    (next : Option (layer.Header fictionet_interface_frames.Device))
    (turn : s.turn = .Second)
    (quiet : (networkTakes R MB).LayerInst.prepare ⟨s.link, s.ip, .Nothing⟩ s.last_now =
      ok (none, ⟨s.link, s.ip, .Nothing⟩))
    (prepared : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      udp u s.last_now = ok (some offer, offered))
    (ready : (ipLayer R MB).header s.ip offer.requested = ok (.Now header, s.ip))
    (unresolved : fictionet_layer_link.Link.prepare_header linkMem s.link header.requested =
      ok (.Later, s.link))
    (want : linkTakes.LayerInst.want s.link s.last_now header.requested = ok waiting)
    (deferred : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
      udp offered s.last_now = ok after)
    (lower : (networkTakes R MB).LayerInst.prepare ⟨waiting, s.ip, .Nothing⟩ s.last_now =
      ok (next, nextNetwork)) :
    tx.Stack.prepare_udp_eth udp s u =
      ok (.Retry, { s with
        link := waiting
        link_due := if waiting.due < waiting.arp_due then waiting.due else waiting.arp_due
        turn := .First }, after) ∧
    ifacePrepare tcp udp R MB
      ⟨⟨s.link, s.ip, .Nothing⟩,
        ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL, s.turn, holder⟩, outer⟩ s.last_now =
      ok (next, ⟨nextNetwork,
        ⟨t, fictionet_layer_tcp.PROTOCOL, after, fictionet_layer_udp.PROTOCOL, .First, holder⟩,
        next.elim .Nothing (fun _ => .Lower)⟩) := by
  obtain ⟨fastHeader, linkHeader⟩ :=
    LinkEffect.send_to_header linkMem s.link header.requested .Later s.link unresolved
  have networkHeader :
      layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipTakes R MB) (ipLayer R MB)
        linkTakes linkTold (ipLearns R MB) ⟨s.link, s.ip, .Nothing⟩ offer.requested =
        ok (.Later, ⟨s.link, s.ip, .Nothing⟩) := by
    unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
    rw [ready, bind_ok]
    simp only [uncurry_apply_pair]
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      linkMem s.link header.requested = ok (.Later, s.link) at linkHeader
    simp only [linkHeader, bind_ok, uncurry_apply_pair]
  have networkWant :
      layer.Chain.Insts.Fictionet_coreLayerLayer.want (ipTakes R MB) (ipLayer R MB)
        linkTakes linkTold (ipLearns R MB) ⟨s.link, s.ip, .Nothing⟩ s.last_now offer.requested =
        ok ⟨waiting, s.ip, .Nothing⟩ := by
    unfold layer.Chain.Insts.Fictionet_coreLayerLayer.want
    rw [ready, bind_ok]
    simp only [uncurry_apply_pair]
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
      linkMem s.link s.last_now header.requested = _ at want
    rw [want, bind_ok]
  constructor
  · change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      (ipMem R MB) s.ip offer.requested = _ at ready
    change fictionet_layer_link.Link.send_to linkMem s.link header.requested =
      ok (.Later, s.link) at fastHeader
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
      linkMem s.link s.last_now header.requested = _ at want
    unfold ipMem at ready
    unfold linkMem at fastHeader want
    unfold tx.Stack.prepare_udp_eth tx.Stack.prepare_udp_eth_unit tx.Stack.prepare_udp_unresolved_eth
    by_cases due : waiting.due < waiting.arp_due <;>
      simp only [prepared, ready, fastHeader, want, Stack.sync_link_due, due, ↓reduceIte,
        deferred, bind_ok, uncurry_apply_pair]
  · unfold ifacePrepare layer.Chain.Insts.Fictionet_coreLayerLayer.prepare layer.prepare_through
    rw [quiet, bind_ok]
    dsimp only [uncurry_apply_pair]
    unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.prepare
      layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.deferred
      layer.prepare_lower
    change layer.Chain.Insts.Fictionet_coreLayerLayer.prepare (ipTakes R MB) (ipLayer R MB)
      linkTakes linkTold (ipLearns R MB) ⟨waiting, s.ip, .Nothing⟩ s.last_now = _ at lower
    cases next <;> simp only [turn, prepared, deferred, networkHeader, networkWant, lower,
      bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, Option.elim]

#print axioms prepare_udp_unresolved_eth_eq
#print axioms prepare_udp_eth_link_wait_eq

end StackGlue
