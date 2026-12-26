import StackProofs.Top.Driven.IfaceChain
import FictionetStack.Groups.upper_Transports_Insts_Fictionet_stackUpper_pull_loop0
import TcpLayer.Lemmas.Close.ReportDrain
import TcpLayer.Top.Calls.Pull
import UdpLayer.Step.Pull

/-! # The transport report drain

The fused TCP loop and repeated pulls of the transport pair take the
same TCP reports until the first empty TCP pull. The empty pull's
writeback is kept before passing control to the UDP part of the drain. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue

open StackDriven.Prepare (transportsTakes)
open TcpLayerTopClosePull

variable {T B G C O X U P D A : Type}

private abbrev tcpTakes (tcp : fictionet_layer_tcp.memory.Memory T B G C O) :=
  fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple tcp

private abbrev TcpNotice :=
  fictionet_interface_streams.Notice fictionet_interface_streams.tcp.TcpRowReport
    fictionet_interface_streams.tcp.TcpError

/-- The TCP reports taken by the translated pair, ending at the empty
TCP pull that allows the next pair pull to reach UDP. -/
inductive TcpReportPrefix
    (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
    (udp : fictionet_layer_udp.memory.Memory X U P D A) (now : U64) (turn holder : layer.Turn) :
    upper.Transports T X B G C O U P D A → List TcpNotice →
      upper.Transports T X B G C O U P D A → Prop where
  | done {s : upper.Transports T X B G C O U P D A} {next : fictionet_layer_tcp.Tcp T B G C O}
      (empty : (tcpTakes tcp).pull s.tcp now = ok (.Nothing, next)) :
      TcpReportPrefix tcp udp now turn holder s [] { s with tcp := next }
  | step {s mid out : upper.Transports T X B G C O U P D A} {notice : TcpNotice}
      {rest : List TcpNotice}
      (read : (transportsTakes tcp udp).pull ⟨s.tcp, fictionet_layer_tcp.PROTOCOL, s.udp, fictionet_layer_udp.PROTOCOL, turn, holder⟩ now =
        ok (.Up (.First notice), ⟨mid.tcp, fictionet_layer_tcp.PROTOCOL, mid.udp, fictionet_layer_udp.PROTOCOL, turn, holder⟩))
      (tail : TcpReportPrefix tcp udp now turn holder mid rest out) :
      TcpReportPrefix tcp udp now turn holder s (notice :: rest) out

/-- A TCP report is the next answer of the pair, before any UDP pull. -/
theorem pair_pulls_tcp_report
    (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
    (udp : fictionet_layer_udp.memory.Memory X U P D A) (now : U64) (turn holder : layer.Turn)
    {s : upper.Transports T X B G C O U P D A} {next : fictionet_layer_tcp.Tcp T B G C O} {notice : TcpNotice}
    (read : (tcpTakes tcp).pull s.tcp now = ok (.Up notice, next)) :
    (transportsTakes tcp udp).pull ⟨s.tcp, fictionet_layer_tcp.PROTOCOL, s.udp, fictionet_layer_udp.PROTOCOL, turn, holder⟩ now =
      ok (.Up (.First notice), ⟨next, fictionet_layer_tcp.PROTOCOL, s.udp, fictionet_layer_udp.PROTOCOL, turn, holder⟩) := by
  unfold transportsTakes
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither]
  unfold layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.pull
  rw [read, Std.bind_ok]
  rfl

/-- Every TCP drain terminates and the translated pair takes exactly
the same prefix. TCP then answers nothing and keeps its state, so
subsequent pair pulls leave it alone while UDP drains. -/
theorem tcp_report_drain_eq
    (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
    (udp : fictionet_layer_udp.memory.Memory X U P D A) (now : U64) (turn holder : layer.Turn)
    (law : Machines.Storage.RowsLawful tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {count : Usize} (s : upper.Transports T X B G C O U P D A)
    (countRead : tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.tcp.rows = ok count) :
    ∃ out reports,
      upper.Transports.Insts.Fictionet_stackUpper.pull_loop0 tcp s now true = ok out ∧
      TcpReportPrefix tcp udp now turn holder s reports out ∧
      out.udp = s.udp ∧ (tcpTakes tcp).pull out.tcp now = ok (.Nothing, out.tcp) := by
  suffices ∀ rank (state : upper.Transports T X B G C O U P D A),
      pendingReportCount tcp state.tcp.rows = rank →
      tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count state.tcp.rows = ok count →
      ∃ out reports,
        upper.Transports.Insts.Fictionet_stackUpper.pull_loop0 tcp state now true = ok out ∧
        TcpReportPrefix tcp udp now turn holder state reports out ∧
        out.udp = state.udp ∧ (tcpTakes tcp).pull out.tcp now = ok (.Nothing, out.tcp) by
    exact this _ s rfl countRead
  intro rank
  induction rank using Nat.strong_induction_on with
  | h rank ih =>
    intro state rankEq countRead
    obtain ⟨p, next, read, nextCount, ⟨rfl, noReports⟩ | ⟨notice, rfl, smaller⟩⟩ :=
      takes_pull_report_progress tcp law state.tcp now countRead
    · refine ⟨{ state with tcp := next }, [], ?_, .done read, rfl, TcpTop.pull_nothing_again tcp noReports read⟩
      rw [upper.Transports.Insts.Fictionet_stackUpper.pull_loop0.eq_def]
      simp only [read, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte]
      rw [upper.Transports.Insts.Fictionet_stackUpper.pull_loop0.eq_def]
      rfl
    · rw [rankEq] at smaller
      obtain ⟨out, tail, drained, same, udpKept, idle⟩ :=
        ih _ smaller { state with tcp := next } rfl nextCount
      refine ⟨out, notice :: tail, ?_,
        .step (mid := { state with tcp := next })
          (pair_pulls_tcp_report tcp udp now turn holder (next := next) read) same,
        udpKept, idle⟩
      conv_lhs => rw [upper.Transports.Insts.Fictionet_stackUpper.pull_loop0.eq_def]
      simp only [read, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte]
      exact drained

private abbrev udpTakes (udp : fictionet_layer_udp.memory.Memory X U P D A) :=
  fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple udp

/-- Once TCP has exhausted its reports, a pair pull is precisely the
UDP pull, and TCP keeps its state. -/
theorem pair_pulls_udp_when_tcp_quiet
    (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
    (udp : fictionet_layer_udp.memory.Memory X U P D A) (now : U64) (turn holder : layer.Turn)
    {s : upper.Transports T X B G C O U P D A} (idle : (tcpTakes tcp).pull s.tcp now = ok (.Nothing, s.tcp))
    {p : layer.Pulled UdpLayerSim.Ab} {next : fictionet_layer_udp.Udp X U P D A}
    (read : (udpTakes udp).pull s.udp now = ok (p, next)) :
    (transportsTakes tcp udp).pull
      ⟨s.tcp, fictionet_layer_tcp.PROTOCOL, s.udp, fictionet_layer_udp.PROTOCOL, turn, holder⟩ now =
      ok ((match (generalizing := false) p with
          | .Nothing => .Nothing
          | .Taken => .Taken
          | .Up report => .Up (.Second report)),
        ⟨s.tcp, fictionet_layer_tcp.PROTOCOL, next, fictionet_layer_udp.PROTOCOL, turn, holder⟩) := by
  unfold transportsTakes
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither]
  unfold layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.pull
  dsimp only [udpTakes,
    fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple] at read
  dsimp only [tcpTakes,
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple] at idle
  simp only [idle, read, Std.bind_ok, Std.uncurry_apply_pair]
  cases p <;> rfl

/-- UDP's suffix of the drain, including the final empty pair pull. -/
inductive UdpReportSuffix
    (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
    (udp : fictionet_layer_udp.memory.Memory X U P D A) (now : U64) (turn holder : layer.Turn) :
    upper.Transports T X B G C O U P D A → List UdpLayerSim.Ab →
      upper.Transports T X B G C O U P D A → Prop where
  | done {s out : upper.Transports T X B G C O U P D A}
      (empty : (transportsTakes tcp udp).pull
        ⟨s.tcp, fictionet_layer_tcp.PROTOCOL, s.udp, fictionet_layer_udp.PROTOCOL, turn, holder⟩ now =
          ok (.Nothing, ⟨out.tcp, fictionet_layer_tcp.PROTOCOL, out.udp, fictionet_layer_udp.PROTOCOL, turn, holder⟩)) :
      UdpReportSuffix tcp udp now turn holder s [] out
  | step {s mid out : upper.Transports T X B G C O U P D A} {report : UdpLayerSim.Ab}
      {rest : List UdpLayerSim.Ab}
      (read : (transportsTakes tcp udp).pull
        ⟨s.tcp, fictionet_layer_tcp.PROTOCOL, s.udp, fictionet_layer_udp.PROTOCOL, turn, holder⟩ now =
          ok (.Up (.Second report), ⟨mid.tcp, fictionet_layer_tcp.PROTOCOL, mid.udp, fictionet_layer_udp.PROTOCOL, turn, holder⟩))
      (tail : UdpReportSuffix tcp udp now turn holder mid rest out) :
      UdpReportSuffix tcp udp now turn holder s (report :: rest) out

open UdpLayerSim UdpLayerRfc

theorem udp_report_drain_eq
    (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
    (udp : fictionet_layer_udp.memory.Memory X U P D A) (now : U64) (turn holder : layer.Turn)
    (law : UdpLayerRfc.Lawful udp.coreconvertAsRefSelf_MetaSliceMetaInst udp.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk udp.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {n : Usize} {facts : Udp.Host.Facts} (sendFacts : facts.sendFacts = sendFactsOf c)
    (s : upper.Transports T X B G C O U P D A) (idle : (tcpTakes tcp).pull s.tcp now = ok (.Nothing, s.tcp))
    {q : Udp.Host.Run} {ups : List Up'} (sim : Sim udp c s.udp q ups n) :
    ∃ out reports,
      upper.Transports.Insts.Fictionet_stackUpper.pull_loop1 udp s now true = ok out ∧
      UdpReportSuffix tcp udp now turn holder s reports out ∧ out.tcp = s.tcp := by
  suffices ∀ rank (state : upper.Transports T X B G C O U P D A) (run : Udp.Host.Run) (log : List Up'),
      2 * run.sending.length + run.errors.length = rank →
      (tcpTakes tcp).pull state.tcp now = ok (.Nothing, state.tcp) → Sim udp c state.udp run log n →
      ∃ out reports,
        upper.Transports.Insts.Fictionet_stackUpper.pull_loop1 udp state now true = ok out ∧
        UdpReportSuffix tcp udp now turn holder state reports out ∧ out.tcp = state.tcp by
    exact this _ s q ups rfl idle sim
  intro rank
  induction rank using Nat.strong_induction_on with
  | h rank ih =>
    intro state run log rankEq idle related
    obtain ⟨p, next, result, _, _, step⟩ := pull_sim udp law rows related now facts sendFacts
    have read : (udpTakes udp).pull state.udp now = ok (p, next) := result
    have pair := pair_pulls_udp_when_tcp_quiet tcp udp now turn holder idle read
    dsimp only [udpTakes,
      fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple] at read
    cases p with
    | Nothing =>
      refine ⟨{ state with udp := next }, [], ?_, .done pair, rfl⟩
      conv_lhs => rw [upper.Transports.Insts.Fictionet_stackUpper.pull_loop1.eq_def]
      simp only [upper.pull_udp_once, read, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte]
      rw [upper.Transports.Insts.Fictionet_stackUpper.pull_loop1.eq_def]
      rfl
    | Taken => exact False.elim (step.not_taken rfl)
    | Up report =>
      have smaller := step.shrinks report rfl
      rw [rankEq] at smaller
      obtain ⟨out, rest, drained, trace, sameTcp⟩ :=
        ih _ smaller { state with udp := next } _ (log ++ [.record report]) rfl idle step.sim
      refine ⟨out, report :: rest, ?_, .step pair trace, sameTcp⟩
      conv_lhs => rw [upper.Transports.Insts.Fictionet_stackUpper.pull_loop1.eq_def]
      simp only [upper.pull_udp_once, read, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte]
      exact drained

/-- The fused transport drain and translated pair take the same finite
sequence, first TCP's reports, then UDP's, with the same final writeback. -/
theorem transport_report_drain_eq
    (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
    (udp : fictionet_layer_udp.memory.Memory X U P D A) (now : U64) (turn holder : layer.Turn)
    (tcpLaw : Machines.Storage.RowsLawful tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (udpLaw : UdpLayerRfc.Lawful udp.coreconvertAsRefSelf_MetaSliceMetaInst udp.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk udp.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {n count : Usize} {facts : Udp.Host.Facts} (sendFacts : facts.sendFacts = sendFactsOf c)
    (s : upper.Transports T X B G C O U P D A)
    (countRead : tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.tcp.rows = ok count)
    {q : Udp.Host.Run} {ups : List Up'} (sim : Sim udp c s.udp q ups n) :
    ∃ mid out tcpReports udpReports,
      upper.Transports.Insts.Fictionet_stackUpper.pull tcp udp s now = ok out ∧
      TcpReportPrefix tcp udp now turn holder s tcpReports mid ∧
      UdpReportSuffix tcp udp now turn holder mid udpReports out := by
  obtain ⟨mid, tcpReports, tcpRun, tcpTrace, sameUdp, idle⟩ :=
    tcp_report_drain_eq tcp udp now turn holder tcpLaw s countRead
  have midSim : Sim udp c mid.udp q ups n := by rw [sameUdp]; exact sim
  obtain ⟨out, udpReports, udpRun, udpTrace, _⟩ :=
    udp_report_drain_eq tcp udp now turn holder udpLaw rows sendFacts mid idle midSim
  refine ⟨mid, out, tcpReports, udpReports, ?_, tcpTrace, udpTrace⟩
  simp only [upper.Transports.Insts.Fictionet_stackUpper.pull, tcpRun, Std.bind_ok, udpRun]

end StackGlue
