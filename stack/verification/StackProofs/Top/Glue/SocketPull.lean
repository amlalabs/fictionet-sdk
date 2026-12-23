import StackProofs.Top.Glue.SocketTcpPull
import StackProofs.Top.Glue.SocketUdpPull
import FictionetStack.Groups.sockets_upper_SocketSet_pull_transports
import FictionetStack.Groups.sockets_SocketSet_Insts_Fictionet_stackUpper_pull

/-! The typed socket callbacks drain the pair in TCP-first order. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack UdpLayerSim UdpLayerRfc

set_option autoImplicit false

namespace StackGlue

variable {TM UM TE UE B G C O U P D A : Type}

/-- The UDP condition tested by the typed set before calling its layer. -/
def socketUdpQuiet (udp : sockets.UdpMemory UM UE U P D A)
    (s : sockets.udp.UdpSockets UM UE U P D A) : Result Bool := do
  if s.udp.send_error.isNone then
    let waiting ← sockets.udp.UdpSockets.waiting udp s
    ok (!waiting)
  else
    ok false

/-- Pulling the typed set takes the pair's TCP prefix, then its UDP
suffix when the UDP queue check requests a pull, and notes the refusals among its reports. The skipped suffix
keeps the entire UDP state and leaves its upstream log as it was. -/
theorem socket_pull_transports_eq
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P D A)
    (entriesLaw : Machines.Storage.SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (tcpLaw : Machines.Storage.RowsLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (stored : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpLaw : Lawful udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {n count : Usize} {facts : Udp.Host.Facts} (sendFacts : facts.sendFacts = sendFactsOf c)
    (s : sockets.SocketSet TM UM TE B G C O UE U P D A) (now : U64) (turn holder : layer.Turn)
    (countRead : tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
      s.tcp.host.rows = ok count)
    {q : Udp.Host.Run} {ups : List Up'} (sim : Sim udp.fictionet_layer_udpmemoryMemoryInst c s.udp.udp q ups n)
    {quiet : Bool} (checked : socketUdpQuiet udp s.udp = ok quiet) :
    ∃ out tcpReports,
      sockets.SocketSet.Insts.Fictionet_stackUpper.pull tcp udp s now = ok out ∧
      TcpReportPrefix tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst now turn holder
        ⟨s.tcp.host, s.udp.udp⟩ tcpReports ⟨out.tcp.host, s.udp.udp⟩ ∧
      out.udp_quiet = quiet ∧
      if quiet then out.udp = s.udp else
        ∃ udpReports next,
          UdpReportSuffix tcp.fictionet_layer_tcpmemoryMemoryInst
            udp.fictionet_layer_udpmemoryMemoryInst now turn holder
            ⟨out.tcp.host, s.udp.udp⟩ udpReports ⟨out.tcp.host, out.udp.udp⟩ ∧
          UdpSetAfter udp s.udp out.udp out.udp.udp udpReports ∧
          Sim udp.fictionet_layer_udpmemoryMemoryInst c out.udp.udp next
            (ups ++ udpReports.map fun report => .record report) n := by
  obtain ⟨newTcp, tcpReports, drained, prefixRun, tcpQuiet⟩ :=
    socket_tcp_pull_reports_eq tcp udp.fictionet_layer_udpmemoryMemoryInst
      entriesLaw tcpLaw s.tcp s.udp.udp now turn holder countRead
  let tcp' := if !tcpReports.isEmpty then { newTcp with touched := true, reported := true } else newTcp
  have sameHost : tcp'.host = newTcp.host := by unfold tcp'; split <;> rfl
  have tcpPrefix : TcpReportPrefix tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst now turn holder
      ⟨s.tcp.host, s.udp.udp⟩ tcpReports ⟨tcp'.host, s.udp.udp⟩ := sameHost ▸ prefixRun
  have flag : (if !tcpReports.isEmpty then ok { newTcp with touched := true, reported := true } else ok newTcp) =
      ok tcp' := by unfold tcp'; split <;> rfl
  have branch : sockets.SocketSet.Insts.Fictionet_stackUpper.pull tcp udp s now =
      (if quiet then ok { s with tcp := tcp', udp_quiet := quiet } else do
        let (handed, us) ← sockets.udp.UdpSockets.pull_all udp s.udp now
        if handed then ok { s with tcp := tcp', udp := us, arrived_changed := true, udp_quiet := quiet }
        else ok { s with tcp := tcp', udp := us, udp_quiet := quiet }) := by
    unfold sockets.SocketSet.Insts.Fictionet_stackUpper.pull sockets.upper.SocketSet.pull_transports
    rw [drained, Std.bind_ok, uncurry_apply_pair, flag, Std.bind_ok]
    change (do
      let b ← socketUdpQuiet udp s.udp
      _) = _
    rw [checked, Std.bind_tc_ok]
  cases quiet with
  | true =>
    refine ⟨{ s with tcp := tcp', udp_quiet := true }, tcpReports, ?_, tcpPrefix, rfl, rfl⟩
    exact branch
  | false =>
    have quietTcp : tcp'.host.reports_owed = false := by rw [sameHost]; exact tcpQuiet
    obtain ⟨handed, us, udpReports, next, pulled, noted, suffixRun, after⟩ :=
      socket_udp_pull_all_eq udp tcp.fictionet_layer_tcpmemoryMemoryInst
        tcp'.host quietTcp now turn holder stored udpLaw rows sendFacts s.udp sim
    refine ⟨{ s with tcp := tcp', udp := us, arrived_changed := handed || s.arrived_changed, udp_quiet := false },
      tcpReports, ?_, tcpPrefix, rfl, udpReports, next, suffixRun, noted, after⟩
    simp only [branch, Bool.false_eq_true, ite_false, pulled, Std.bind_ok, uncurry_apply_pair]
    cases handed <;> rfl

#print axioms socket_pull_transports_eq

end StackGlue
