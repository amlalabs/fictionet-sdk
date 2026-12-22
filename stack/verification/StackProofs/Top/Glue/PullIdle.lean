import FictionetStack.Groups.Upper
import StackProofs.Top.Glue.ReportDispatch
import FictionetStack.Groups.upper_Transports_Insts_Fictionet_stackUpper_arrive
import FictionetStack.Groups.Stack_poll_maintenance
import FictionetStack.Groups.deliver_link_up_notice
import FictionetStack.Groups.next_config_gen
import FictionetStack.Groups.Stack_pull

/-! # The empty report drain at the Stack and join boundary -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue

open StackDriven.Prepare (networkTakes networkTold transportsTakes transportsLearns)

variable {R MB : Usize} {T B G C O X U P D A : Type}

private abbrev udpTakes (udp : fictionet_layer_udp.memory.Memory X U P D A) :=
  fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple udp

private abbrev tcpTakes (tcp : fictionet_layer_tcp.memory.Memory T B G C O) :=
  fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple tcp

/-- An empty report drain terminates both transport loops and keeps the
same transport writebacks and unchanged network state as the join. -/
theorem pull_idle_eq
    (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
    (udp : fictionet_layer_udp.memory.Memory X U P D A)
    (s : Stack R MB) (u : upper.Transports T X B G C O U P D A)
    (nextTcp : fictionet_layer_tcp.Tcp T B G C O) (nextUdp : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (inner : layer.Pending (fictionet_interface_packets.Frame U32))
    (outer : layer.Pending (fictionet_interface_datagrams.IpSend U32 Unit))
    (notOwed : s.link.owed_up_len = 0#usize) (before : s.last_now < s.link_due)
    (networkIdle : (networkTakes R MB).pull ⟨s.link, s.ip, inner⟩ s.last_now =
      ok (.Nothing, ⟨s.link, s.ip, inner⟩))
    (tcpIdle : (tcpTakes tcp).pull u.tcp s.last_now = ok (.Nothing, nextTcp))
    (udpIdle : (udpTakes udp).pull u.udp s.last_now = ok (.Nothing, nextUdp)) :
    Stack.pull (upper.Transports.Insts.Fictionet_stackUpper tcp udp) s u =
      ok (false, s, ⟨nextTcp, nextUdp⟩) ∧
    layer.Chain.Insts.Fictionet_coreLayerTakes.pull
      (transportsTakes tcp udp) (transportsTakes tcp udp).LayerInst
      (networkTakes R MB) (networkTold R MB) (transportsLearns tcp udp)
      ⟨⟨s.link, s.ip, inner⟩,
       ⟨u.tcp, fictionet_layer_tcp.PROTOCOL, u.udp, fictionet_layer_udp.PROTOCOL, s.turn, holder⟩, outer⟩ s.last_now =
      ok (.Nothing, ⟨⟨s.link, s.ip, inner⟩,
        ⟨nextTcp, fictionet_layer_tcp.PROTOCOL, nextUdp, fictionet_layer_udp.PROTOCOL, s.turn, holder⟩, outer⟩) := by
  dsimp only [tcpTakes,
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple] at tcpIdle
  dsimp only [udpTakes,
    fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple] at udpIdle
  constructor
  · have noLink : ((s.link.owed_up_len > 0#usize) || (s.last_now ≥ s.link_due)) = false := by
      simp [notOwed, not_le_of_gt before]
    have tcpRun :
        upper.Transports.Insts.Fictionet_stackUpper.pull_loop0 tcp u s.last_now true =
          ok { u with tcp := nextTcp } := by
      rw [upper.Transports.Insts.Fictionet_stackUpper.pull_loop0.eq_def]
      simp only [tcpIdle, bind_ok, uncurry_apply_pair, ↓reduceIte]
      rw [upper.Transports.Insts.Fictionet_stackUpper.pull_loop0.eq_def]
      rfl
    have udpRun :
        upper.Transports.Insts.Fictionet_stackUpper.pull_loop1 udp { u with tcp := nextTcp } s.last_now true =
          ok ⟨nextTcp, nextUdp⟩ := by
      rw [upper.Transports.Insts.Fictionet_stackUpper.pull_loop1.eq_def]
      simp only [upper.pull_udp_once, udpIdle, bind_ok, uncurry_apply_pair, ↓reduceIte]
      rw [upper.Transports.Insts.Fictionet_stackUpper.pull_loop1.eq_def]
      rfl
    unfold Stack.pull
    dsimp only [upper.Transports.Insts.Fictionet_stackUpper]
    unfold upper.Transports.Insts.Fictionet_stackUpper.pull
    rw [noLink]
    simp only [tcpRun, udpRun, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  · unfold layer.Chain.Insts.Fictionet_coreLayerTakes.pull layer.pull_through
    rw [networkIdle, bind_ok]
    unfold transportsTakes
    dsimp only [uncurry_apply_pair,
      layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither]
    unfold layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.pull
    simp only [tcpIdle, udpIdle, bind_ok, uncurry_apply_pair]

#print axioms pull_idle_eq

end StackGlue
