import StackProofs.Top.Driven.IfaceChain
import FictionetStack.Groups.upper_pull_udp_once
import FictionetStack.Groups.upper_Transports
import FictionetStack.Groups.upper_Transports_Insts_Fictionet_stackUpper_pull_loop0

/-! # UDP report dispatch after TCP reports are exhausted -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue

open StackDriven.Prepare (transportsTakes)

variable {T B G C O X U P D A : Type}

/-- When the TCP pull reports nothing, the pair and the glue take the same
UDP report step. The glue's loop observes whether a report was taken and
retains both updated transport states. -/
theorem pull_udp_once_eq
    (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
    (udp : fictionet_layer_udp.memory.Memory X U P D A)
    (s : upper.Transports T X B G C O U P D A) (now : U64)
    (turn holder : layer.Turn) (afterTcp : fictionet_layer_tcp.Tcp T B G C O)
    (tcpEmpty :
      fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
        tcp s.tcp now = ok (.Nothing, afterTcp)) :
    Std.bind (upper.pull_udp_once udp s.udp now) (fun (more, next) =>
        ok ((more, { tcp := afterTcp, udp := next }) : Bool × upper.Transports T X B G C O U P D A)) =
      Std.bind ((transportsTakes tcp udp).pull
        ⟨s.tcp, fictionet_layer_tcp.PROTOCOL, s.udp, fictionet_layer_udp.PROTOCOL, turn, holder⟩ now)
        (fun (answer, pair) =>
          let more := match answer with
            | .Nothing => false
            | .Up _ | .Taken => true
          ok (more, { tcp := pair.first, udp := pair.second })) := by
  unfold upper.pull_udp_once transportsTakes
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither]
  unfold layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.pull
  dsimp only [fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple,
    fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple]
  rw [tcpEmpty, bind_ok]
  simp only [Std.bind_assoc, uncurry_apply_pair]
  congr 1
  funext result
  obtain ⟨answer, next⟩ := result
  cases answer <;> simp only [bind_ok, uncurry_apply_pair]

/-- Whenever TCP has a report, including a reset, both pulls take that
report before touching UDP and retain exactly the returned TCP state. -/
theorem pull_tcp_report_eq
    (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
    (udp : fictionet_layer_udp.memory.Memory X U P D A)
    (s : upper.Transports T X B G C O U P D A) (now : U64)
    (turn holder : layer.Turn) (afterTcp : fictionet_layer_tcp.Tcp T B G C O)
    (notice : _)
    (tcpReport :
      fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
        tcp s.tcp now = ok (.Up notice, afterTcp)) :
    upper.Transports.Insts.Fictionet_stackUpper.pull_loop0 tcp s now true =
      upper.Transports.Insts.Fictionet_stackUpper.pull_loop0 tcp { s with tcp := afterTcp } now true ∧
    (transportsTakes tcp udp).pull
        ⟨s.tcp, fictionet_layer_tcp.PROTOCOL, s.udp, fictionet_layer_udp.PROTOCOL, turn, holder⟩ now =
      ok (.Up (.First notice),
        ⟨afterTcp, fictionet_layer_tcp.PROTOCOL, s.udp, fictionet_layer_udp.PROTOCOL, turn, holder⟩) := by
  constructor
  · conv_lhs => rw [upper.Transports.Insts.Fictionet_stackUpper.pull_loop0.eq_def]
    simp only [tcpReport, bind_ok, uncurry_apply_pair, ↓reduceIte]
    rfl
  · unfold transportsTakes
    dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither]
    unfold layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.pull
    dsimp only [fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple]
    rw [tcpReport, bind_ok]
    rfl

#print axioms pull_tcp_report_eq
#print axioms pull_udp_once_eq

end StackGlue
