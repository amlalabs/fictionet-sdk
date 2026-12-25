import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeFinalAckTake
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangePoll3Three

/-! # Receive the actual third poll's pure ACK on the live three-row host -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace StackGlue.Poll

variable {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
  {id : U32} {tcpKey udpKey : Array U8 32#usize}
  {f : BareIpLoopbackTcpThreeFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
  {serverPort clientPort : U16}
  {opened : BareIpLoopbackTcpThreeOpenedState f serverPort clientPort}
  {p1 : BareIpLoopbackThreePoll1Outcome opened}

def BareIpLoopbackThreePoll2Outcome.finalAckPredecessor
    (p2 : BareIpLoopbackThreePoll2Outcome p1) :
    LoopbackFinalAckServerPredecessor serverPort clientPort :=
  ⟨p2.serverSynRcvd, p2.synAckTx.serverAfter, p1.synTx.iss32, p2.synAckTx.cliAck32,
    p2.cliIss64, p2.cliNext64, p2.cliIssVal, p2.cliNextVal, p2.synAckTx.cliAckWire,
    p2.synAckTx.srvIss32, p2.synAckTx.srvIss64, p2.synAckTx.srvNext64,
    p2.synAckTx.srvIssVal, p2.synAckTx.srvNextVal, p2.synAckTx.afterState, p2.synAckTx.afterEnds,
    p2.synAckTx.afterIss, p2.synAckTx.afterUna, p2.synAckTx.afterMax, p2.synAckTx.afterNext,
    p2.synAckTx.afterRecvNext, p2.synAckTx.afterOwes, p2.synAckTx.afterTwAtFar,
    p2.synAckTx.afterReportsPending, p2.synAckTx.afterReports.trans p2.serverReports, p2.synAckTx.afterWake,
    p2.serverInputHot, p2.serverColdTx, p2.serverColdRx⟩

/-- Native pure ACK receive opens the server and preserves the client and
original closed spare while retaining native flow filing and cookie scratch. -/
theorem bare_ip_loopback_three_tcp_take_final_ack_with_timers
    (p2 : BareIpLoopbackThreePoll2Outcome p1) (p3 : BareIpLoopbackThreePoll3Outcome p2)
    (portsDistinct : serverPort ≠ clientPort)
    (fields : BareIpLoopbackServerSynAckFields p2.serverSynRcvd p2.synAckTx.serverAfter
      p2.synAckTx.srvNext64)
    (storage : BareIpLoopbackServerAckStorage p2.synAckTx.serverAfter)
    (early : p2.synAckTx.serverAfter.early.len = 0#usize)
    (keepAlive : p2.synAckTx.serverAfter.incarnation.last_keep_alive = seq.FAR)
    (bytes : Slice U8) (payload : bytes.val = p3.ackFrame.val.drop 20) :
    ∃ (host : AppVecTcpHost) (server : LoopbackTcpRow),
      Tcp.take_with_mtu vecTcpMemory p3.ss3.tcp.host loopbackFinalAckNet bytes .Taken false
        0#u64 p3.ss3.tcp.host.device_mtu = ok (.Row 0#usize, host) ∧
      host = { p3.ss3.tcp.host with
        rows := loopbackThreeTcpRows server p3.ackTx.clientQuiet f.closedRow
        flows := host.flows
        cookie_ack_mtu := host.cookie_ack_mtu } ∧
      server.incarnation.state = .Established ∧
      server.incarnation.send.una = p2.synAckTx.srvNext64 ∧
      server.incarnation.send.max = p2.synAckTx.srvNext64 ∧
      server.incarnation.recv.next = p2.cliNext64 ∧
      server.reports.pending = false ∧ LoopbackFinalAckServerQuiet server ∧ LoopbackFinalAckServerTimers server serverPort clientPort := by
  let oldHost := p3.ss3.tcp.host
  let client := p3.ackTx.clientQuiet
  have oldRows : oldHost.rows = loopbackThreeTcpRows p2.synAckTx.serverAfter client f.closedRow := by
    change p3.ss3.tcp.host.rows = _
    exact p3.ss3TcpRows
  have oldClock : oldHost.clock = 0#u64 := by
    change p3.ss3.tcp.host.clock = _
    rw [p3.ss3TcpHost, p3.ackTx.hostAfterEq]
    change p2.synAckTx.hostAfter.clock = 0#u64
    rw [p2.synAckTx.hostAfterEq]
    change p1.ss1.tcp.host.clock = 0#u64
    rw [p1.ss1TcpHost, p1.synTx.hostAfterEq]
    exact opened.hostClock
  have mtu : oldHost.device_mtu = 1500#u32 := by
    change p3.ss3.tcp.host.device_mtu = _
    rw [p3.ss3TcpHost, p3.ackTx.hostAfterEq]
    change p2.synAckTx.hostAfter.device_mtu = 1500#u32
    rw [p2.synAckTx.hostAfterEq]
    change p1.ss1.tcp.host.device_mtu = 1500#u32
    rw [p1.ss1TcpHost, p1.synTx.hostAfterEq]
    exact opened.hostDeviceMtu
  have distinct : p2.synAckTx.serverAfter.incarnation.ends ≠ client.incarnation.ends := by
    intro same
    rw [p2.synAckTx.afterEnds, p3.ackTx.clientFields.ends] at same
    exact portsDistinct (congrArg conn.Ends.local_port same)
  have size : bytes.length = 20 := by
    change bytes.val.length = 20
    rw [payload, List.length_drop]
    change p3.ackFrame.length - 20 = 20
    rw [p3.frameLen]
  have encoded : TcpSegmentRfc.tb bytes.val =
      TcpProtoSpec.WireRoundTrip.encode (TcpSegmentRfc.netOf loopbackFinalAckNet)
        (loopbackAckSpec serverPort clientPort p2.synAckTx.cliAck32 p3.ackTx.srvAck32) := by
    rw [payload, ipv4_encodes_drop20_eq_payload p3.ackFrame p3.ipDatagram p3.ipv4Encodes p3.ipIhl,
      p3.ipPayloadAck]
  obtain ⟨wire⟩ := loopback_final_ack_wire_fields serverPort clientPort p2.synAckTx.cliAck32
    p3.ackTx.srvAck32 bytes size encoded
  have ackEq : UInt32.ofNat p3.ackTx.srvAck32.val = UInt32.ofNat p2.synAckTx.srvNext64.val := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_ofNat_of_lt' p3.ackTx.srvAck32.hBounds, UInt32.toNat_ofNat',
      p3.ackTx.srvAckVal, p2.synAckTx.srvNextVal, p2.synAckTx.srvIssVal]
    have cycle : seq.CYCLE.val = 2 ^ 32 := by unfold seq.CYCLE; decide
    rw [cycle, Nat.add_assoc, Nat.add_mod_left]
  have hSize : Slice.len bytes = 20#usize :=
    UScalar.eq_of_val_eq (by rw [Slice.len_val, size]; rfl)
  have long : fictionet_proto_tcp.segment.FIXED_LEN ≤ Slice.len bytes := by
    rw [hSize]
    unfold fictionet_proto_tcp.segment.FIXED_LEN
    exact le_refl _
  have noSyn : arrive.ACK &&& arrive.SYN = 0#u8 := by unfold arrive.ACK arrive.SYN; decide
  have spareClosed : ∀ spare, some f.closedRow = some spare → spare.incarnation.state = .Closed := by
    intro spare same
    obtain rfl := Option.some.inj same
    exact f.closedState
  let scratch : AppVecTcpHost := { oldHost with cookie_ack_mtu := 1500#u32 }
  change ∃ host server, Tcp.take_with_mtu vecTcpMemory oldHost loopbackFinalAckNet bytes .Taken false
      0#u64 oldHost.device_mtu = ok (.Row 0#usize, host) ∧ _
  by_cases cookie : oldHost.cookie_sent_at = none
  · obtain ⟨host, server, run, shape, established, una, max, recv, noReport, quiet, timers⟩ :=
      loopback_tcp_take_final_ack_with_timers p2.finalAckPredecessor fields storage early keepAlive
        oldHost client (some f.closedRow) oldRows spareClosed oldClock distinct bytes
        p3.ackTx.srvAck32 wire ackEq
    refine ⟨host, server, ?_, ?_, established, una, max, recv, noReport, quiet, timers⟩
    · rw [TcpEffect.Tcp.take_with_mtu_no_cookie _ _ _ _ _ _ _ _ long wire.byteFlags noSyn cookie,
        TcpLayerTakeWithCe.take_with_ce_eq]
      exact run
    · have hScratch := congrArg (fun tcp : AppVecTcpHost => tcp.cookie_ack_mtu) shape
      nth_rw 1 [shape]
      rw [show host.cookie_ack_mtu = oldHost.cookie_ack_mtu from hScratch]
      rfl
  · obtain ⟨host, server, run, shape, established, una, max, recv, noReport, quiet, timers⟩ :=
      loopback_tcp_take_final_ack_with_timers p2.finalAckPredecessor fields storage early keepAlive
        scratch client (some f.closedRow) oldRows spareClosed oldClock distinct bytes
        p3.ackTx.srvAck32 wire ackEq
    let cleared : AppVecTcpHost := { host with cookie_ack_mtu := 0#u32 }
    refine ⟨cleared, server, ?_, ?_, established, una, max, recv, noReport, quiet, timers⟩
    · rw [mtu, TcpEffect.Tcp.take_with_mtu_eq, TcpEffect.Tcp.take_cookie_ack_eq]
      have ackFlag : arrive.ACK &&& (arrive.ACK ||| arrive.RST) = arrive.ACK := by
        unfold arrive.ACK arrive.RST
        decide
      have hasCookie : oldHost.cookie_sent_at.isNone = false := by
        cases h : oldHost.cookie_sent_at with
        | none => exact (cookie h).elim
        | some _ => rfl
      simp only [show ¬ (1500#u32 : U32) = 0#u32 by decide, ↓reduceIte, long, wire.byteFlags,
        Std.bind_ok, lift, noSyn, core.option.Option.is_none, hasCookie,
        ackFlag, bne_self_eq_false, Bool.false_eq_true]
      exact (by rw [show ({ oldHost with cookie_ack_mtu := 1500#u32 } : AppVecTcpHost) = scratch from rfl,
          run, Std.bind_ok, Std.uncurry_apply_pair])
    · dsimp only [cleared]
      rw [shape]
      rfl

theorem bare_ip_loopback_three_tcp_take_final_ack_quiet
    (p2 : BareIpLoopbackThreePoll2Outcome p1) (p3 : BareIpLoopbackThreePoll3Outcome p2)
    (portsDistinct : serverPort ≠ clientPort)
    (fields : BareIpLoopbackServerSynAckFields p2.serverSynRcvd p2.synAckTx.serverAfter
      p2.synAckTx.srvNext64)
    (storage : BareIpLoopbackServerAckStorage p2.synAckTx.serverAfter)
    (early : p2.synAckTx.serverAfter.early.len = 0#usize)
    (keepAlive : p2.synAckTx.serverAfter.incarnation.last_keep_alive = seq.FAR)
    (bytes : Slice U8) (payload : bytes.val = p3.ackFrame.val.drop 20) :
    ∃ (host : AppVecTcpHost) (server : LoopbackTcpRow),
      Tcp.take_with_mtu vecTcpMemory p3.ss3.tcp.host loopbackFinalAckNet bytes .Taken false
        0#u64 p3.ss3.tcp.host.device_mtu = ok (.Row 0#usize, host) ∧
      host = { p3.ss3.tcp.host with
        rows := loopbackThreeTcpRows server p3.ackTx.clientQuiet f.closedRow
        flows := host.flows
        cookie_ack_mtu := host.cookie_ack_mtu } ∧
      server.incarnation.state = .Established ∧
      server.incarnation.send.una = p2.synAckTx.srvNext64 ∧
      server.incarnation.send.max = p2.synAckTx.srvNext64 ∧
      server.incarnation.recv.next = p2.cliNext64 ∧
      server.reports.pending = false ∧ LoopbackFinalAckServerQuiet server := by
  obtain ⟨host, server, take, shape, state, una, max, recv, noReport, quiet, _⟩ :=
    bare_ip_loopback_three_tcp_take_final_ack_with_timers p2 p3 portsDistinct fields storage
      early keepAlive bytes payload
  exact ⟨host, server, take, shape, state, una, max, recv, noReport, quiet⟩

#print axioms bare_ip_loopback_three_tcp_take_final_ack_quiet
#print axioms bare_ip_loopback_three_tcp_take_final_ack_with_timers

end StackGlue.Poll
