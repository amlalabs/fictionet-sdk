import StackProofs.Top.Glue.TransportReportDrain
import FictionetStack.Groups.Upper
import FictionetStack.Groups.upper_Transports_Insts_Fictionet_stackUpper_arrive
import FictionetStack.Groups.Stack_poll_maintenance_now
import FictionetStack.Groups.deliver_link_up_notice
import FictionetStack.Groups.next_config_gen
import FictionetCore.Groups.layer_Chain_Insts_Fictionet_coreLayerTakes_pull
import FictionetStack.Groups.Stack_pull

/-! # Stack pull with the network idle

When no Link notice can run, the fused pull drains the transports. An
idle lower pull in the join forwards each pull to the transport pair
and keeps both of the chain's pending slots. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open UdpLayerSim UdpLayerRfc

set_option autoImplicit false

namespace StackGlue

open StackDriven.Prepare (networkTakes networkTold transportsTakes transportsLearns)

variable {R MB : Usize} {T B G C O X U P D A : Type}

/-- Each pull in the transport trace lifts to a pull of the complete
join when the network has no record or state change. -/
theorem joined_pull_through_idle_network
    (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
    (udp : fictionet_layer_udp.memory.Memory X U P D A)
    (s : Stack R MB) (u : upper.Transports T X B G C O U P D A) (turn holder : layer.Turn)
    (inner : layer.Pending (fictionet_interface_packets.Frame U32))
    (outer : layer.Pending (fictionet_interface_datagrams.IpSend U32 Unit))
    (idle : (networkTakes R MB).pull ⟨s.link, s.ip, inner⟩ s.last_now =
      ok (.Nothing, ⟨s.link, s.ip, inner⟩)) :
    layer.Chain.Insts.Fictionet_coreLayerTakes.pull
      (transportsTakes tcp udp) (transportsTakes tcp udp).LayerInst
      (networkTakes R MB) (networkTold R MB) (transportsLearns tcp udp)
      ⟨⟨s.link, s.ip, inner⟩,
        ⟨u.tcp, fictionet_layer_tcp.PROTOCOL, u.udp, fictionet_layer_udp.PROTOCOL, turn, holder⟩,
        outer⟩ s.last_now =
      (do
        let (p, next) ← (transportsTakes tcp udp).pull
          ⟨u.tcp, fictionet_layer_tcp.PROTOCOL, u.udp, fictionet_layer_udp.PROTOCOL, turn, holder⟩ s.last_now
        ok (p, ⟨⟨s.link, s.ip, inner⟩, next, outer⟩)) := by
  unfold layer.Chain.Insts.Fictionet_coreLayerTakes.pull layer.pull_through
  rw [idle, Std.bind_ok]
  simp only [Std.uncurry_apply_pair, Std.bind_assoc]
  congr 1
  funext result
  cases result
  simp only [Std.bind_ok, Std.uncurry_apply_pair]

/-- The actual Stack pull, with Link idle, takes the pair's finite TCP
prefix and UDP suffix with the same final transport writeback. -/
theorem stack_pull_transport_reports_eq
    (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
    (udp : fictionet_layer_udp.memory.Memory X U P D A)
    (s : Stack R MB) (u : upper.Transports T X B G C O U P D A) (holder : layer.Turn)
    (notOwed : s.link.owed_up_len = 0#usize) (before : s.last_now < s.link_due)
    (tcpLaw : Machines.Storage.RowsLawful tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (udpLaw : UdpLayerRfc.Lawful udp.coreconvertAsRefSelf_MetaSliceMetaInst udp.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk udp.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {n count : Usize} {facts : Udp.Host.Facts} (sendFacts : facts.sendFacts = sendFactsOf c)
    (countRead : tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count u.tcp.rows = ok count)
    {q : Udp.Host.Run} {ups : List Up'} (sim : Sim udp c u.udp q ups n) :
    ∃ mid out tcpReports udpReports,
      Stack.pull (upper.Transports.Insts.Fictionet_stackUpper tcp udp) s u = ok (false, s, out) ∧
      TcpReportPrefix tcp udp s.last_now s.turn holder u tcpReports mid ∧
      UdpReportSuffix tcp udp s.last_now s.turn holder mid udpReports out := by
  obtain ⟨mid, out, tcpReports, udpReports, run, tcpTrace, udpTrace⟩ :=
    transport_report_drain_eq tcp udp s.last_now s.turn holder tcpLaw udpLaw rows sendFacts u countRead sim
  have idle : ((s.link.owed_up_len > 0#usize) || (s.last_now ≥ s.link_due)) = false := by
    simp [notOwed, not_le_of_gt before]
  refine ⟨mid, out, tcpReports, udpReports, ?_, tcpTrace, udpTrace⟩
  unfold Stack.pull
  dsimp only [upper.Transports.Insts.Fictionet_stackUpper]
  rw [idle]
  simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, Std.uncurry_apply_pair, run]

end StackGlue
