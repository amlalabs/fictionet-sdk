import StackProofs.Top.Glue.TransportDispatch
import StackProofs.Effect.Stack.DrainRelExactAll

/-! # The joined pull and the glue consume the same link notice -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue

open StackDriven.Prepare (linkTakes ipTakes networkTakes networkTold
  transportsTakes transportsLearns)

variable {R MB : Usize}
variable {T B G C O X U P D A : Type}

private theorem pair_unblocked_eq
    (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
    (udp : fictionet_layer_udp.memory.Memory X U P D A)
    (u : upper.Transports T X B G C O U P D A) (turn holder : layer.Turn) :
    (transportsTakes tcp udp).LayerInst.unblocked
      ⟨u.tcp, fictionet_layer_tcp.PROTOCOL, u.udp, fictionet_layer_udp.PROTOCOL, turn, holder⟩ =
      (do
        let next ← (upper.Transports.Insts.Fictionet_stackUpper tcp udp).unblocked u
        ok ⟨next.tcp, fictionet_layer_tcp.PROTOCOL, next.udp, fictionet_layer_udp.PROTOCOL, turn, holder⟩) := by
  unfold transportsTakes
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable,
    upper.Transports.Insts.Fictionet_stackUpper]
  unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.unblocked
    upper.Transports.Insts.Fictionet_stackUpper.unblocked
  simp only [Std.bind_assoc, bind_ok]

/-- For a link notice IP consumes, both paths take that notice ahead of
transport reports, update Link and IP, and unblock TCP then UDP. -/
theorem pull_link_notice_eq
    (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
    (udp : fictionet_layer_udp.memory.Memory X U P D A)
    (s : Stack R MB) (u next : upper.Transports T X B G C O U P D A)
    (inner : layer.Pending (fictionet_interface_packets.Frame U32))
    (outer : layer.Pending (fictionet_interface_datagrams.IpSend U32 Unit))
    (holder : layer.Turn) (notice link ip : _)
    (linkPull : linkTakes.pull s.link s.last_now = ok (.Up notice, link))
    (ipTook : (ipTakes R MB).arrive s.ip s.last_now notice = ok (.Done, ip))
    (unblocked : (upper.Transports.Insts.Fictionet_stackUpper tcp udp).unblocked u = ok next) :
    Stack.drain_link_up_loop (upper.Transports.Insts.Fictionet_stackUpper tcp udp)
      s.link s.ip u s.last_now false =
      Stack.drain_link_up_loop (upper.Transports.Insts.Fictionet_stackUpper tcp udp)
        link ip next s.last_now false ∧
    layer.Chain.Insts.Fictionet_coreLayerTakes.pull
      (transportsTakes tcp udp) (transportsTakes tcp udp).LayerInst
      (networkTakes R MB) (networkTold R MB) (transportsLearns tcp udp)
      ⟨⟨s.link, s.ip, inner⟩,
        ⟨u.tcp, fictionet_layer_tcp.PROTOCOL, u.udp, fictionet_layer_udp.PROTOCOL, s.turn, holder⟩, outer⟩
      s.last_now =
      ok (.Taken, ⟨⟨link, ip, inner⟩,
        ⟨next.tcp, fictionet_layer_tcp.PROTOCOL, next.udp, fictionet_layer_udp.PROTOCOL, s.turn, holder⟩, outer⟩) := by
  constructor
  · exact StackDifftest.drain_link_up_loop_step_up_to _ _ _ _ _ _ _ _ _
      linkPull (StackDifftest.deliver_of_done ipTook) unblocked
  · change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      StackEffect.Tx.linkMem s.link s.last_now = _ at linkPull
    change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      (StackEffect.Tx.ipMem R MB) s.ip s.last_now notice = _ at ipTook
    have pull :
        (networkTakes R MB).pull ⟨s.link, s.ip, inner⟩ s.last_now = ok (.Taken, ⟨link, ip, inner⟩) := by
      unfold networkTakes
      dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes]
      unfold layer.Chain.Insts.Fictionet_coreLayerTakes.pull layer.pull_through layer.pulled_up
      simp only [linkPull, ipTook, bind_ok, uncurry_apply_pair, layer.teach,
        fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLearnsNoLesson.learned]
    unfold layer.Chain.Insts.Fictionet_coreLayerTakes.pull layer.pull_through
    rw [pull, bind_ok]
    have pairRun := pair_unblocked_eq tcp udp u s.turn holder
    dsimp only [transportsTakes,
      layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
      layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable] at pairRun
    change upper.Transports.Insts.Fictionet_stackUpper.unblocked tcp udp u = _ at unblocked
    simp only [uncurry_apply_pair, pairRun, unblocked, bind_ok]

#print axioms pull_link_notice_eq

end StackGlue
