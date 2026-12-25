import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeFinalAckPredict
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeFinalAckQuiet
import TcpLayer.Lemmas.Flow.TakeByFindFor
import TcpLayer.Effect.Tcp.TakeWithCe

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace StackGlue.Poll

private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

variable {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
  {id : U32} {tcpKey udpKey : Array U8 32#usize}
  {f : BareIpLoopbackTcpPairFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
  {serverPort clientPort : U16} {hPortsNe : serverPort ≠ clientPort}
  {opened : BareIpLoopbackTcpOpenedState f serverPort clientPort}
  {p1 : BareIpLoopbackPoll1SynOutcome opened}

private theorem ack_two_rows {host : AppVecTcpHost} {server client row : LoopbackTcpRow} {i : Usize}
    (rows : host.rows = loopbackTwoTcpRows server client)
    (found : tcpRows.row host.rows i = ok (some row)) :
    (i = 0#usize ∧ row = server) ∨ (i = 1#usize ∧ row = client) := by
  rw [rows, loopback_row_at] at found
  have bound : i.val < 2 := by
    by_contra h
    rw [List.getElem?_eq_none (by change 2 ≤ i.val; omega)] at found
    cases Result.ok_injective found
  have candidates : i = 0#usize ∨ i = 1#usize := by
    have zero : (0#usize : Usize).val = 0 := rfl
    have one : (1#usize : Usize).val = 1 := rfl
    by_cases z : i.val = 0
    · exact Or.inl (UScalar.eq_of_val_eq (z.trans zero.symm))
    · exact Or.inr (UScalar.eq_of_val_eq (by omega))
  rcases candidates with rfl | rfl
  · exact Or.inl ⟨rfl, (Option.some.inj (Result.ok_injective found)).symm⟩
  · exact Or.inr ⟨rfl, (Option.some.inj (Result.ok_injective found)).symm⟩

private theorem ack_one_connection {host : AppVecTcpHost} {server client : LoopbackTcpRow}
    (rows : host.rows = loopbackTwoTcpRows server client)
    (distinct : server.incarnation.ends ≠ client.incarnation.ends)
    (sp dp : U16) :
    TcpLayerFlow.OneConnection vecTcpMemory host.rows loopbackFinalAckNet sp dp := by
  intro i j hi hj
  obtain ⟨ri, hri, mi⟩ := TcpLayerFlow.conn_row_of_answers hi
  obtain ⟨rj, hrj, mj⟩ := TcpLayerFlow.conn_row_of_answers hj
  have same := TcpLayerFlow.ends_eq_of_matches_conn mi mj
  rcases ack_two_rows rows hri with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases ack_two_rows rows hrj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact False.elim (distinct same)
  · exact False.elim (distinct same.symm)
  · rfl

private theorem ack_three_connection_slot {host : AppVecTcpHost}
    {server client spare row : LoopbackTcpRow} {i : Usize}
    {sp dp : U16} (rows : host.rows = loopbackThreeTcpRows server client spare)
    (closed : spare.incarnation.state = .Closed)
    (found : tcpRows.row host.rows i = ok (some row))
    (matching : TcpLayerTopHandshakeSpecs.MatchesPeerConn row loopbackFinalAckNet sp dp) :
    (i = 0#usize ∧ row = server) ∨ (i = 1#usize ∧ row = client) := by
  rw [rows, loopback_vec_row] at found
  have bound : i.val < 3 := by
    by_contra h
    rw [List.getElem?_eq_none (by change 3 ≤ i.val; omega)] at found
    cases Result.ok_injective found
  have values : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases values with zero | one | two
  · obtain rfl : i = 0#usize := UScalar.eq_of_val_eq zero
    exact Or.inl ⟨rfl, (Option.some.inj (Result.ok_injective found)).symm⟩
  · obtain rfl : i = 1#usize := UScalar.eq_of_val_eq one
    exact Or.inr ⟨rfl, (Option.some.inj (Result.ok_injective found)).symm⟩
  · obtain rfl : i = 2#usize := UScalar.eq_of_val_eq two
    have same : row = spare := (Option.some.inj (Result.ok_injective found)).symm
    have noConnection := matching.1
    change TcpLayerTopInv.HasFourTuple row.incarnation.state at noConnection
    rw [same, closed] at noConnection
    cases noConnection

private theorem ack_table_one_connection {host : AppVecTcpHost} {server client : LoopbackTcpRow}
    (extra : Option LoopbackTcpRow) (rows : host.rows = loopbackSynTable server client extra)
    (distinct : server.incarnation.ends ≠ client.incarnation.ends)
    (sp dp : U16) (closed : ∀ spare, extra = some spare → spare.incarnation.state = .Closed) :
    TcpLayerFlow.OneConnection vecTcpMemory host.rows loopbackFinalAckNet sp dp := by
  cases extra with
  | none => exact ack_one_connection rows distinct sp dp
  | some spare =>
    have spareClosed := closed spare rfl
    intro i j hi hj
    obtain ⟨ri, hri, mi⟩ := TcpLayerFlow.conn_row_of_answers hi
    obtain ⟨rj, hrj, mj⟩ := TcpLayerFlow.conn_row_of_answers hj
    have same := TcpLayerFlow.ends_eq_of_matches_conn mi mj
    rcases ack_three_connection_slot rows spareClosed hri mi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases ack_three_connection_slot rows spareClosed hrj mj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact False.elim (distinct same)
    · exact False.elim (distinct same.symm)
    · rfl

private theorem ack_find_server (host : AppVecTcpHost) (server client : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) (rows : host.rows = loopbackSynTable server client extra)
    (state : server.incarnation.state = .SynReceived)
    (ends : server.incarnation.ends =
      { network := loopbackFinalAckNet, local_port := serverPort, remote_port := clientPort }) :
    Tcp.find_for vecTcpMemory host loopbackFinalAckNet clientPort serverPort = ok (some 0#usize) := by
  refine (TcpLayerFindFor.find_for_effect (mem := vecTcpMemory) host loopbackFinalAckNet
    clientPort serverPort (some 0#usize)).mpr ?_
  let count := if extra.isSome then (3#usize : Usize) else 2#usize
  refine ⟨count, by rw [rows]; exact loopback_syn_table_count _ _ _, ?_⟩
  have within : (0#usize : Usize).val < count.val := by
    cases extra with
    | none => change (0#usize : Usize).val < (2#usize : Usize).val; decide
    | some _ => change (0#usize : Usize).val < (3#usize : Usize).val; decide
  refine TcpLayerFindFor.Picks.connection (i := 0#usize) within ?_ ?_
  · refine Or.inr ⟨server, by rw [rows, loopback_vec_row]; cases extra <;> rfl, ?_⟩
    rw [TcpEffect.matches_peer_eq, state, Std.bind_ok, Std.uncurry_apply_pair,
      ite_eq_right (by decide : ¬ false = true), ends]
    simp [loopbackFinalAckNet]
  · intro j hj
    exact (Nat.not_lt_zero j.val hj).elim

private theorem ack_predict_dispatch
    {host : AppVecTcpHost} {server client : LoopbackTcpRow}
    (extra : Option LoopbackTcpRow) (rows : host.rows = loopbackSynTable server client extra)
    (state : server.incarnation.state = .SynReceived)
    (fin : server.incarnation.send.fin = .None) (idle : server.incarnation.idle = .Off)
    (bytes : Slice U8) (clientSeq serverAck w3 w4 : U32) :
    Tcp.take_predicted vecTcpMemory host 0#usize bytes clientSeq serverAck w3 w4
      5#usize 20#usize arrive.ACK 8192#u16 0#u64 =
    Tcp.take_predicted_state_ack vecTcpMemory host 0#usize bytes 0#u64 := by
  rw [TcpEffect.Tcp.take_predicted_eq]
  let back := fun next : Option LoopbackTcpRow =>
    alloc.vec.Vec.mk ((loopbackSynTable server client extra).slice.set_opt 0#usize next)
  have at0 : tcpRows.row_mut host.rows 0#usize = ok (some server, back) := by
    rw [rows, loopback_vec_row_mut]; cases extra <;> rfl
  have restore : ({ host with rows := back (some server) } : AppVecTcpHost) = host := by
    have replace : back (some server) = loopbackSynTable server client extra := by
      cases extra <;> rfl
    rw [replace, ← rows]
  rw [at0, Std.bind_ok]
  simp only [Std.uncurry_apply_pair, Prod.casesOn, state, fin, idle, Std.bind_ok,
    TcpEffect.wire_eq, TcpLayerTier1.reached_eq_le_lt, Bool.and_false, Bool.false_and, Bool.true_and,
    Bool.false_eq_true, ↓reduceIte]
  rw [← state, ← fin, ← idle, restore]

private theorem ack_header_size : (5#usize * 4#usize : Result Usize) = ok 20#usize := by
  obtain ⟨n, run, val⟩ := Library.ok_of_spec
    (Usize.mul_spec (x := 5#usize) (y := 4#usize) (by scalar_tac))
  rwa [show n = 20#usize from UScalar.eq_of_val_eq (by simpa using val)] at run

theorem loopback_tcp_take_final_ack_with_timers
    (pre : LoopbackFinalAckServerPredecessor serverPort clientPort)
    (fields : BareIpLoopbackServerSynAckFields pre.serverBefore pre.serverAfter
      pre.srvNext64)
    (storage : BareIpLoopbackServerAckStorage pre.serverAfter)
    (early : pre.serverAfter.early.len = 0#usize)
    (keepAlive : pre.serverAfter.incarnation.last_keep_alive = seq.FAR)
    (host : AppVecTcpHost) (client : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    (rows : host.rows = loopbackSynTable pre.serverAfter client extra)
    (closed : ∀ spare, extra = some spare → spare.incarnation.state = .Closed)
    (clock : host.clock = 0#u64)
    (distinct : pre.serverAfter.incarnation.ends ≠ client.incarnation.ends)
    (bytes : Slice U8) (ackWire : U32)
    (wire : LoopbackFinalAckWireFields bytes serverPort clientPort pre.cliAck32 ackWire)
    (ackEq : UInt32.ofNat ackWire.val = UInt32.ofNat pre.srvNext64.val) :
    ∃ (host' : AppVecTcpHost) (server : LoopbackTcpRow),
      Tcp.take vecTcpMemory host loopbackFinalAckNet bytes .Taken 0#u64 =
        ok (.Row 0#usize, host') ∧
      host' = { host with rows := loopbackSynTable server client extra, flows := host'.flows } ∧
      server.incarnation.state = .Established ∧
      server.incarnation.send.una = pre.srvNext64 ∧
      server.incarnation.send.max = pre.srvNext64 ∧
      server.incarnation.recv.next = pre.cliNext64 ∧
      server.reports.pending = false ∧ LoopbackFinalAckServerQuiet server ∧
      LoopbackFinalAckServerTimers server serverPort clientPort := by
  let slots := if extra.isSome then (3#usize : Usize) else 2#usize
  have count : tcpRows.count host.rows = ok slots := by
    rw [rows]
    exact loopback_syn_table_count _ _ _
  have chosen := ack_find_server host pre.serverAfter client extra rows pre.afterState
    pre.afterEnds
  obtain ⟨server, predicted, state, una, max, recv, idle, quiet, timers⟩ :=
    bare_ip_loopback_tcp_predict_final_ack_with_timers pre fields storage early keepAlive host client extra rows
      bytes ackWire wire ackEq
  let written : AppVecTcpHost := { host with rows := loopbackSynTable server client extra }
  obtain ⟨host', filed⟩ := TcpLayerFlow.afterPredicted_ok vecTcpStorageLaws.rows count written
    loopbackFinalAckNet clientPort serverPort 0#usize (.Row 0#usize)
  have result := TcpLayerFlow.afterPredicted_flows filed
  refine ⟨host', server, ?_, result, state, una, max, recv, idle, quiet, timers⟩
  have hSize : Slice.len bytes = 20#usize :=
    UScalar.eq_of_val_eq (by rw [Slice.len_val, wire.size]; rfl)
  have long : (20#usize : Usize) ≤ 20#usize := le_refl _
  have pureAck : arrive.ACK &&&
      (arrive.SYN ||| arrive.RST ||| arrive.FIN ||| arrive.URG ||| arrive.ECE ||| arrive.CWR |||
        arrive.ACK) = arrive.ACK := by
    unfold arrive.ACK arrive.SYN arrive.RST arrive.FIN arrive.URG arrive.ECE arrive.CWR
    decide
  have dispatch := ack_predict_dispatch extra rows pre.afterState fields.sendFin fields.idle
    bytes pre.cliAck32 ackWire wire.offsetFlagsWindowWord wire.checksumWord
  rw [TcpLayerFlow.take_by_find_for vecTcpStorageLaws.rows ⟨slots, count⟩ loopbackFinalAckNet
    (fun sp dp => ack_table_one_connection extra rows distinct sp dp closed)]
  unfold TcpLayerFlow.takeWith TcpLayerFlow.takeAfterClock
  simp only [loopback_step_clock_zero host clock, Std.bind_ok, lift, hSize, long, ↓reduceIte,
    wire.ports, wire.sourceShift, wire.source, wire.destination, wire.sequence, wire.acknowledgment,
    wire.flagsWindow, wire.offsetShift, wire.flagsShift, wire.offset, wire.flags, wire.window,
    wire.sum, ack_header_size, pureAck, Bool.true_or, Bool.and_true, Bool.true_and, decide_true]
  unfold TcpLayerFlow.scanPredicted
  simp only [chosen, Std.bind_ok, Std.uncurry_apply_pair, Prod.casesOn, dispatch, predicted]
  exact (by rw [filed, Std.bind_ok])

theorem loopback_tcp_take_final_ack_in_table
    (pre : LoopbackFinalAckServerPredecessor serverPort clientPort)
    (fields : BareIpLoopbackServerSynAckFields pre.serverBefore pre.serverAfter
      pre.srvNext64)
    (storage : BareIpLoopbackServerAckStorage pre.serverAfter)
    (early : pre.serverAfter.early.len = 0#usize)
    (keepAlive : pre.serverAfter.incarnation.last_keep_alive = seq.FAR)
    (host : AppVecTcpHost) (client : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    (rows : host.rows = loopbackSynTable pre.serverAfter client extra)
    (closed : ∀ spare, extra = some spare → spare.incarnation.state = .Closed)
    (clock : host.clock = 0#u64)
    (distinct : pre.serverAfter.incarnation.ends ≠ client.incarnation.ends)
    (bytes : Slice U8) (ackWire : U32)
    (wire : LoopbackFinalAckWireFields bytes serverPort clientPort pre.cliAck32 ackWire)
    (ackEq : UInt32.ofNat ackWire.val = UInt32.ofNat pre.srvNext64.val) :
    ∃ (host' : AppVecTcpHost) (server : LoopbackTcpRow),
      Tcp.take vecTcpMemory host loopbackFinalAckNet bytes .Taken 0#u64 =
        ok (.Row 0#usize, host') ∧
      host' = { host with rows := loopbackSynTable server client extra, flows := host'.flows } ∧
      server.incarnation.state = .Established ∧
      server.incarnation.send.una = pre.srvNext64 ∧
      server.incarnation.send.max = pre.srvNext64 ∧
      server.incarnation.recv.next = pre.cliNext64 ∧
      server.reports.pending = false ∧ LoopbackFinalAckServerQuiet server := by
  obtain ⟨after, server, native, shape, state, una, max, recv, noReport, quiet, _⟩ :=
    loopback_tcp_take_final_ack_with_timers pre fields storage early keepAlive host client extra
      rows closed clock distinct bytes ackWire wire ackEq
  exact ⟨after, server, native, shape, state, una, max, recv, noReport, quiet⟩

private theorem ack_take_core_with_timers
    (p2 : BareIpLoopbackPoll2SynAckOutcome hPortsNe p1)
    (fields : BareIpLoopbackServerSynAckFields p2.serverSynRcvd p2.synAckTx.serverAfter
      p2.synAckTx.srvNext64)
    (storage : BareIpLoopbackServerAckStorage p2.synAckTx.serverAfter)
    (early : p2.synAckTx.serverAfter.early.len = 0#usize)
    (keepAlive : p2.synAckTx.serverAfter.incarnation.last_keep_alive = seq.FAR)
    (host : AppVecTcpHost) (client : LoopbackTcpRow)
    (rows : host.rows = loopbackTwoTcpRows p2.synAckTx.serverAfter client)
    (clock : host.clock = 0#u64)
    (distinct : p2.synAckTx.serverAfter.incarnation.ends ≠ client.incarnation.ends)
    (bytes : Slice U8) (ackWire : U32)
    (wire : LoopbackFinalAckWireFields bytes serverPort clientPort p2.synAckTx.cliAck32 ackWire)
    (ackEq : UInt32.ofNat ackWire.val = UInt32.ofNat p2.synAckTx.srvNext64.val) :
    ∃ (host' : AppVecTcpHost) (server : LoopbackTcpRow),
      Tcp.take vecTcpMemory host loopbackFinalAckNet bytes .Taken 0#u64 =
        ok (.Row 0#usize, host') ∧
      host' = { host with rows := loopbackTwoTcpRows server client, flows := host'.flows } ∧
      server.incarnation.state = .Established ∧
      server.incarnation.send.una = p2.synAckTx.srvNext64 ∧
      server.incarnation.send.max = p2.synAckTx.srvNext64 ∧
      server.incarnation.recv.next = p2.cliNext64 ∧
      server.reports.pending = false ∧ LoopbackFinalAckServerQuiet server ∧ LoopbackFinalAckServerTimers server serverPort clientPort :=
  loopback_tcp_take_final_ack_with_timers p2.finalAckPredecessor fields storage early keepAlive
    host client none rows (by intro spare impossible; cases impossible) clock distinct bytes ackWire wire ackEq

/-- The native TCP receive call consumes the exact ACK queued by the actual
third poll, at that poll's reached TCP host and device MTU. The result writes
only the server row, with the usual native flow-table filing and cookie scratch. -/
theorem bare_ip_loopback_tcp_take_final_ack_with_timers
    (p2 : BareIpLoopbackPoll2SynAckOutcome hPortsNe p1) (p3 : BareIpLoopbackPoll3AckOutcome p2)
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
        rows := loopbackTwoTcpRows server p3.ackTx.clientQuiet
        flows := host.flows
        cookie_ack_mtu := host.cookie_ack_mtu } ∧
      server.incarnation.state = .Established ∧
      server.incarnation.send.una = p2.synAckTx.srvNext64 ∧
      server.incarnation.send.max = p2.synAckTx.srvNext64 ∧
      server.incarnation.recv.next = p2.cliNext64 ∧
      server.reports.pending = false ∧ LoopbackFinalAckServerQuiet server ∧ LoopbackFinalAckServerTimers server serverPort clientPort := by
  let oldHost := p3.ss3.tcp.host
  let client := p3.ackTx.clientQuiet
  have oldRows : oldHost.rows = loopbackTwoTcpRows p2.synAckTx.serverAfter client := by
    change p3.ss3.tcp.host.rows = _
    rw [p3.ss3TcpHost, p3.ackTx.hostAfterEq]
  have oldClock : oldHost.clock = 0#u64 := by
    change p3.ss3.tcp.host.clock = _
    rw [p3.ss3TcpHost, p3.ackTx.hostAfterEq, p2.synAckTx.hostAfterEq, p1.synTx.hostAfterEq]
    exact opened.hostClock
  have mtu : oldHost.device_mtu = 1500#u32 := by
    change p3.ss3.tcp.host.device_mtu = _
    rw [p3.ss3TcpHost, p3.ackTx.hostAfterEq, p2.synAckTx.hostAfterEq, p1.synTx.hostAfterEq]
    exact opened.hostDeviceMtu
  have distinct : p2.synAckTx.serverAfter.incarnation.ends ≠ client.incarnation.ends := by
    intro same
    rw [p2.synAckTx.afterEnds, p3.ackTx.clientFields.ends] at same
    exact hPortsNe (congrArg conn.Ends.local_port same)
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
  let scratch : AppVecTcpHost := { oldHost with cookie_ack_mtu := 1500#u32 }
  change ∃ host server, Tcp.take_with_mtu vecTcpMemory oldHost loopbackFinalAckNet bytes .Taken false
      0#u64 oldHost.device_mtu = ok (.Row 0#usize, host) ∧ _
  by_cases cookie : oldHost.cookie_sent_at = none
  · obtain ⟨host, server, run, shape, established, una, max, recv, noReport, quiet, timers⟩ :=
      ack_take_core_with_timers p2 fields storage early keepAlive oldHost client oldRows oldClock distinct bytes
        p3.ackTx.srvAck32 wire ackEq
    refine ⟨host, server, ?_, ?_, established, una, max, recv, noReport, quiet, timers⟩
    · rw [TcpEffect.Tcp.take_with_mtu_no_cookie _ _ _ _ _ _ _ _ long wire.byteFlags noSyn cookie,
        TcpLayerTakeWithCe.take_with_ce_eq]
      exact run
    · have hScratch := congrArg (fun tcp : AppVecTcpHost => tcp.cookie_ack_mtu) shape
      nth_rw 1 [shape]
      rw [show host.cookie_ack_mtu = oldHost.cookie_ack_mtu from hScratch]
  · obtain ⟨host, server, run, shape, established, una, max, recv, noReport, quiet, timers⟩ :=
      ack_take_core_with_timers p2 fields storage early keepAlive scratch client oldRows oldClock distinct bytes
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

theorem bare_ip_loopback_tcp_take_final_ack_quiet
    (p2 : BareIpLoopbackPoll2SynAckOutcome hPortsNe p1) (p3 : BareIpLoopbackPoll3AckOutcome p2)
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
        rows := loopbackTwoTcpRows server p3.ackTx.clientQuiet
        flows := host.flows
        cookie_ack_mtu := host.cookie_ack_mtu } ∧
      server.incarnation.state = .Established ∧
      server.incarnation.send.una = p2.synAckTx.srvNext64 ∧
      server.incarnation.send.max = p2.synAckTx.srvNext64 ∧
      server.incarnation.recv.next = p2.cliNext64 ∧
      server.reports.pending = false ∧ LoopbackFinalAckServerQuiet server := by
  obtain ⟨host, server, take, shape, state, una, max, recv, noReport, quiet, _⟩ :=
    bare_ip_loopback_tcp_take_final_ack_with_timers p2 p3 fields storage early keepAlive bytes payload
  exact ⟨host, server, take, shape, state, una, max, recv, noReport, quiet⟩

/-- The native TCP receive call consumes the exact ACK queued by the actual
third poll, at that poll's reached TCP host and device MTU. The result writes
only the server row, with the usual native flow-table filing and cookie scratch. -/
theorem bare_ip_loopback_tcp_take_final_ack
    (p2 : BareIpLoopbackPoll2SynAckOutcome hPortsNe p1) (p3 : BareIpLoopbackPoll3AckOutcome p2)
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
        rows := loopbackTwoTcpRows server p3.ackTx.clientQuiet
        flows := host.flows
        cookie_ack_mtu := host.cookie_ack_mtu } ∧
      server.incarnation.state = .Established ∧
      server.incarnation.send.una = p2.synAckTx.srvNext64 ∧
      server.incarnation.send.max = p2.synAckTx.srvNext64 ∧
      server.incarnation.recv.next = p2.cliNext64 ∧
      server.reports.pending = false := by
  obtain ⟨host, server, run, shape, state, una, max, recv, noReport, _⟩ :=
    bare_ip_loopback_tcp_take_final_ack_quiet p2 p3 fields storage early keepAlive bytes payload
  exact ⟨host, server, run, shape, state, una, max, recv, noReport⟩

#print axioms loopback_tcp_take_final_ack_in_table
#print axioms bare_ip_loopback_tcp_take_final_ack_with_timers
#print axioms bare_ip_loopback_tcp_take_final_ack_quiet
#print axioms bare_ip_loopback_tcp_take_final_ack

end StackGlue.Poll
