import StackProofs.Top.Glue.TransportDispatch
import StackProofs.Effect.Ingress.DeliverLinkUpNotice
import StackProofs.Effect.Stack.DrainLinkUpLoop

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

private theorem pair_failed_v6_eq
    (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
    (udp : fictionet_layer_udp.memory.Memory X U P D A)
    (u : upper.Transports T X B G C O U P D A) (turn holder : layer.Turn)
    (now resolution : U64) :
    (transportsTakes tcp udp).LayerInst.failed_v6
      ⟨u.tcp, fictionet_layer_tcp.PROTOCOL, u.udp, fictionet_layer_udp.PROTOCOL, turn, holder⟩
      now resolution =
      (do
        let next ← (upper.Transports.Insts.Fictionet_stackUpper tcp udp).failed_v6 u now resolution
        ok ⟨next.tcp, fictionet_layer_tcp.PROTOCOL, next.udp, fictionet_layer_udp.PROTOCOL, turn, holder⟩) := by
  unfold transportsTakes
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable,
    upper.Transports.Insts.Fictionet_stackUpper]
  unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.failed_v6
    upper.Transports.Insts.Fictionet_stackUpper.failed_v6
  simp only [Std.bind_assoc, bind_ok]

/-- Both drains give the notice to IP, clear its pending resolution failure,
notify TCP and UDP of the token when present, and then unblock both transports. -/
theorem pull_link_notice_eq
    (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
    (udp : fictionet_layer_udp.memory.Memory X U P D A)
    (s : Stack R MB) (u informed next : upper.Transports T X B G C O U P D A)
    (inner : layer.Pending (fictionet_interface_packets.Frame U32))
    (outer : layer.Pending (fictionet_interface_datagrams.IpSend U32 Unit))
    (holder : layer.Turn) (notice link delivered ip : _) (failure : Option U64)
    (linkPull : linkTakes.pull s.link s.last_now = ok (.Up notice, link))
    (ipTook : (ipTakes R MB).arrive s.ip s.last_now notice = ok (.Done, delivered))
    (read : StackEffect.takeResolutionFailure delivered = ok (failure, ip))
    (handed : (match (generalizing := false) failure with
      | none => ok u
      | some token => (upper.Transports.Insts.Fictionet_stackUpper tcp udp).failed_v6 u s.last_now token) =
        ok informed)
    (unblocked : (upper.Transports.Insts.Fictionet_stackUpper tcp udp).unblocked informed = ok next) :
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
  · exact StackEffect.drain_link_up_loop_step_up_notice _ _ _ _ _ _ _ _ _ _ _ _
      linkPull (StackDifftest.deliver_of_done ipTook) read handed unblocked
  · change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      StackEffect.Tx.linkMem s.link s.last_now = _ at linkPull
    change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      (StackEffect.Tx.ipMem R MB) s.ip s.last_now notice = _ at ipTook
    have pull :
        (networkTakes R MB).pull ⟨s.link, s.ip, inner⟩ s.last_now = ok (.Taken, ⟨link, delivered, inner⟩) := by
      unfold networkTakes
      dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes]
      unfold layer.Chain.Insts.Fictionet_coreLayerTakes.pull layer.pull_through layer.pulled_up
      simp only [linkPull, ipTook, bind_ok, uncurry_apply_pair, layer.teach,
        fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLearnsNoLesson.learned]
    have readNetwork :
        (networkTakes R MB).LayerInst.take_failed_v6 ⟨link, delivered, inner⟩ =
          ok (failure, ⟨link, ip, inner⟩) := by
      unfold networkTakes
      dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes,
        layer.Chain.Insts.Fictionet_coreLayerLayer,
        layer.Chain.Insts.Fictionet_coreLayerLayer.take_failed_v6]
      have readIp :
          fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.take_failed_v6
            (StackEffect.Tx.ipMem R MB) delivered = ok (failure, ip) := read
      simp only [readIp, bind_ok, uncurry_apply_pair]
    unfold layer.Chain.Insts.Fictionet_coreLayerTakes.pull layer.pull_through
    rw [pull, bind_ok]
    simp only [uncurry_apply_pair]
    dsimp only [networkTakes, layer.Chain.Insts.Fictionet_coreLayerTakes,
      layer.Chain.Insts.Fictionet_coreLayerLayer] at readNetwork
    simp only [readNetwork, bind_ok, uncurry_apply_pair]
    have unblocks := pair_unblocked_eq tcp udp informed s.turn holder
    have informs : (match (generalizing := false) failure with
        | none => ok (⟨u.tcp, fictionet_layer_tcp.PROTOCOL, u.udp, fictionet_layer_udp.PROTOCOL,
            s.turn, holder⟩ : _)
        | some token => (transportsTakes tcp udp).LayerInst.failed_v6
            ⟨u.tcp, fictionet_layer_tcp.PROTOCOL, u.udp, fictionet_layer_udp.PROTOCOL,
              s.turn, holder⟩ s.last_now token) =
        ok ⟨informed.tcp, fictionet_layer_tcp.PROTOCOL, informed.udp,
          fictionet_layer_udp.PROTOCOL, s.turn, holder⟩ := by
      cases failure with
      | none =>
        have same := Library.ok_inj handed
        subst informed
        rfl
      | some token =>
        have toldFailure : (upper.Transports.Insts.Fictionet_stackUpper tcp udp).failed_v6
            u s.last_now token = ok informed := handed
        change (transportsTakes tcp udp).LayerInst.failed_v6
          ⟨u.tcp, fictionet_layer_tcp.PROTOCOL, u.udp, fictionet_layer_udp.PROTOCOL,
            s.turn, holder⟩ s.last_now token = _
        rw [pair_failed_v6_eq, toldFailure, bind_ok]
    dsimp only [transportsTakes,
      layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
      layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable] at informs unblocks
    change upper.Transports.Insts.Fictionet_stackUpper.unblocked tcp udp informed = ok next at unblocked
    cases failure with
    | none =>
      have same := Library.ok_inj handed
      subst informed
      simp only [bind_ok, unblocks, unblocked, uncurry_apply_pair]
    | some token =>
      dsimp only at informs ⊢
      simp only [informs, bind_ok, unblocks, unblocked, uncurry_apply_pair]

#print axioms pull_link_notice_eq

end StackGlue
