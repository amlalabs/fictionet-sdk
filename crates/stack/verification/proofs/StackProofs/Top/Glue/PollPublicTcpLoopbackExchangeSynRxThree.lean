import TcpLayer.Effect.Ring.Reset
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangePoll1Three
import StackProofs.Top.Glue.PollPublicTcpLoopbackInitialReports

/-! # Native receive of the first poll's SYN in the actual three-slot host -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}
  {im : _root_.Ip.Calls.IpMemory} {ipArenas : im.Arenas}

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

theorem loopback_three_tcp_closed_fields
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {stamp : fictionet_core.Time} {id : U32} {tcpKey udpKey : Array U8 32#usize}
    (f : BareIpLoopbackTcpThreeFixture arenas ipArenas sources ports ipv4Ids stamp id tcpKey udpKey) :
    f.tcp1.owed = loopbackTcpOwed ∧
    f.closedRow.incarnation.send_cold.urgent_active = false ∧
    f.closedRow.incarnation.retrans.negative_advice_owed = false ∧
    f.closedRow.incarnation.last_keep_alive = seq.FAR := by
  obtain ⟨_, created⟩ := f.tcpNew
  obtain ⟨_, cleared⟩ := f.closed_row
  refine ⟨?_, cleared.no_urgent, cleared.no_advice, cleared.last_keep_alive⟩
  rw [TcpDeviceMtu.tcp_set_device_mtu_eq.mp f.tcpMtu]
  exact (TcpTop.new_is vecTcpStorageLaws.rows created).owed

theorem loopback_three_find_for_syn
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {stamp : fictionet_core.Time} {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpThreeFixture arenas ipArenas sources ports ipv4Ids stamp id tcpKey udpKey}
    {serverPort clientPort : U16}
    (opened : BareIpLoopbackTcpThreeOpenedState f serverPort clientPort)
    (synTx : BareIpLoopbackNativeSynTxOutcome opened.ssConnect.tcp.host opened.listenRow
      (some f.closedRow) serverPort clientPort)
    (hPortsNe : serverPort ≠ clientPort) :
    Tcp.find_for vecTcpMemory synTx.hostAfter
      (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) clientPort serverPort =
      ok (some 0#usize) := by
  let net := fictionet_proto_tcp.segment.Network.V4
    bareIpLoopbackCidr.address bareIpLoopbackCidr.address
  have hRows : synTx.hostAfter.rows = loopbackThreeTcpRows opened.listenRow synTx.rowAfter f.closedRow := by
    rw [synTx.hostAfterEq]; rfl
  have hListenLocalPort : opened.listenRow.incarnation.ends.local_port = serverPort := by
    obtain ⟨rowL0, hPass, hEq⟩ := opened.openPassiveRow
    rw [TcpEffect.open_passive_eq, TcpEffect.open_passive_refusal_eq, TcpEffect.openPassiveRefusal,
      f.closedState] at hPass
    dsimp only at hPass
    rw [Std.bind_ok, TcpEffect.reset_settings_eq, Std.bind_ok] at hPass
    obtain ⟨_, hm⟩ := TcpLayerTier1.refresh_cold_mask_eq bRef bMut eRef eMut
      (TcpEffect.passiveInitialState (TcpEffect.settingsReset { f.closedRow with orphaned := false }))
    rw [hm, Std.bind_ok, TcpEffect.ring_reset_eq _ _ ((bufLaw vecTcpStorageLaws).as_ref _), Std.bind_ok,
    TcpEffect.ring_reset_eq _ _ ((bufLaw vecTcpStorageLaws).as_ref _), Std.bind_ok, TcpEffect.listen_again_eq, Std.bind_ok] at hPass
    have hRow : rowL0 = _ := (Prod.mk.inj (Result.ok_injective hPass)).2.symm
    rw [hEq, hRow]; rfl
  refine (TcpLayerFindFor.find_for_effect (mem := vecTcpMemory) synTx.hostAfter net
    clientPort serverPort (some 0#usize)).mpr ?_
  refine ⟨3#usize, by rw [hRows]; exact loopbackTcpRowsOf_count _ _ (some f.closedRow), ?_⟩
  have others : ∀ j : Usize, j.val < (3#usize : Usize).val → j ≠ 0#usize →
      ∃ row, vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row synTx.hostAfter.rows j = ok (some row) ∧
        matches_peer row net clientPort serverPort = ok .No := by
    intro j hj3 other
    have h0 : (0#usize : Usize).val = 0 := rfl
    have hj0 : j.val ≠ 0 := fun e => other (UScalar.eq_of_val_eq e)
    have h1 : (1#usize : Usize).val = 1 := rfl
    have h2 : (2#usize : Usize).val = 2 := rfl
    have h3 : (3#usize : Usize).val = 3 := rfl
    have slot : j = 1#usize ∨ j = 2#usize := by
      have value : j.val = 1 ∨ j.val = 2 := by omega
      exact value.imp (fun eq => UScalar.eq_of_val_eq eq) (fun eq => UScalar.eq_of_val_eq eq)
    rcases slot with rfl | rfl
    · refine ⟨synTx.rowAfter, by rw [hRows, loopback_vec_row]; rfl, ?_⟩
      rw [TcpEffect.matches_peer_eq, synTx.afterState, Std.bind_ok, Std.uncurry_apply_pair,
        ite_eq_left rfl, TcpEffect.matches_peer_early_eq, Std.bind_ok,
        ite_eq_right (by decide : ¬ false = true), Std.bind_ok,
        ite_eq_right (by decide : ¬ false = true), synTx.afterEnds]
      have hNe : (clientPort != serverPort) = true := by
        simp [bne_iff_ne, Ne.symm hPortsNe]
      simp [hNe]
    · refine ⟨f.closedRow, by rw [hRows, loopback_vec_row]; rfl, ?_⟩
      rw [TcpEffect.matches_peer_eq, f.closedState, Std.bind_ok, Std.uncurry_apply_pair,
        ite_eq_left rfl, TcpEffect.matches_peer_early_eq, Std.bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
  have here : ∃ row, vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row synTx.hostAfter.rows 0#usize = ok (some row) ∧
      matches_peer row net clientPort serverPort = ok .Listener := by
    refine ⟨opened.listenRow, by rw [hRows, loopback_vec_row]; rfl, ?_⟩
    rw [TcpEffect.matches_peer_eq, opened.serverState, Std.bind_ok, Std.uncurry_apply_pair,
      ite_eq_left rfl, TcpEffect.matches_peer_early_eq, Std.bind_ok, ite_eq_left rfl,
      TcpEffect.bound_to_peer_eq, opened.serverBound, Std.bind_ok, hListenLocalPort]
    simp
  refine .listener (i := 0#usize) (by decide) (Or.inr here) (fun j below => ?_) (fun j below answer other => ?_)
  · by_cases same : j = 0#usize
    · subst same; exact Or.inl (Or.inr here)
    · exact Or.inr (Or.inr (others j below same))
  · obtain ⟨row, read, no⟩ := others j below other
    rcases answer with ⟨empty, _⟩ | ⟨row', read', yes⟩
    · cases Result.ok_injective (read.symm.trans empty)
    · obtain rfl := Option.some.inj (Result.ok_injective (read.symm.trans read'))
      cases Result.ok_injective (no.symm.trans yes)

/-- Native receive of the exact first poll's TCP payload at row 0, preserving
the client row and the original closed spare. -/
theorem bare_ip_loopback_three_tcp_syn_rx_with_mask_and_reports
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpThreeFixture arenas ipArenas sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16} {opened : BareIpLoopbackTcpThreeOpenedState f serverPort clientPort}
    (p1 : BareIpLoopbackThreePoll1Outcome opened) (portsDistinct : serverPort ≠ clientPort)
    (bytes : Slice U8) (length : bytes.length = 32)
    (encoding : TcpSegmentRfc.tb bytes.val =
      TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (loopbackSynSpec serverPort clientPort p1.synTx.iss32)) :
    ∃ (server : LoopbackTcpRow) (cliIss cliNext cliEdge : U64),
      cliIss.val = seq.CYCLE.val + p1.synTx.iss32.val ∧
      cliNext.val = cliIss.val + 1 ∧ cliEdge.val = cliNext.val + 8192 ∧
      Tcp.take vecTcpMemory p1.ss1.tcp.host
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) bytes
        .Taken 0#u8 0#u64 1500#u32 =
        ok (.Row 0#usize, {
          p1.ss1.tcp.host with rows := loopbackThreeTcpRows server p1.synTx.rowAfter f.closedRow }) ∧
      LoopbackSynRcvdReadyFields server serverPort clientPort cliIss cliNext cliEdge ∧
      server.early.len = 0#usize ∧ server.incarnation.last_keep_alive = seq.FAR ∧
      LoopbackSynRcvdStorage server ∧ server.incarnation.cold_mask.val &&& 19 = 0 ∧
      server.reports = f.closedRow.reports := by
  obtain ⟨_, urgent, _, keepAlive⟩ := loopback_three_tcp_closed_fields f
  rw [p1.ss1TcpHost]
  obtain ⟨server, iss, next, edge, hi, hn, he, take, ready, early, keep, storage, hot, reports⟩ :=
    bare_ip_loopback_tcp_syn_rx_in_table_with_mask_and_reports p1.synTx.hostAfter opened.listenRow p1.synTx.rowAfter
    f.closedRow (some f.closedRow) serverPort clientPort p1.synTx.iss32
    (by rw [p1.synTx.hostAfterEq]) (by rw [p1.synTx.hostAfterEq]; exact opened.hostClock)
    (by rw [p1.synTx.hostAfterEq]; exact opened.hostCookies)
    (loopback_three_find_for_syn opened p1.synTx portsDistinct) opened.serverState opened.openPassiveRow
    f.closedState f.closedRecvBuf f.closedSendBuf f.closedNextRtt f.closedReset f.closedResend
    f.closedPending f.closedNow urgent keepAlive bytes length encoding
  exact ⟨server, iss, next, edge, hi, hn, he, take, ready, early, keep, storage, hot f.closedMask, reports⟩

/-- Feed back the first actual poll's IPv4 SYN frame. The native ingress phase
consumes that exact frame, advances only the listening server, and preserves
both existing socket entries and the closed spare. -/
theorem bare_ip_loopback_three_tcp_syn_ingress_with_mask_and_reports
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpThreeFixture arenas ipArenas sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16} {opened : BareIpLoopbackTcpThreeOpenedState f serverPort clientPort}
    (p1 : BareIpLoopbackThreePoll1Outcome opened) (portsDistinct : serverPort ≠ clientPort) :
    ∃ (server : LoopbackTcpRow) (cliIss cliNext cliEdge : U64),
      let hostRx : AppVecTcpHost :=
        { p1.ss1.tcp.host with rows := loopbackThreeTcpRows server p1.synTx.rowAfter f.closedRow }
      let ssRx : AppVecSockets :=
        { p1.ss1 with
          tcp := { p1.ss1.tcp with host := hostRx, now := 0#u64, due_at := 0#u64, input := true, touched := true },
          arrived_changed := true }
      iface.ingress.InterfaceOf.receive_frames true false lm.mem im.mem bareIpLoopbackDevice
        vecTcpSocketsMemory (vecUdpSocketsMemory .Off) p1.iface1 loopbackZeroInstant
        ⟨[p1.synFrame], none⟩ (tableClocked p1.ss1 0#u64) = ok (true, p1.iface1, ⟨[], none⟩, ssRx) ∧
      cliIss.val = seq.CYCLE.val + p1.synTx.iss32.val ∧
      cliNext.val = cliIss.val + 1 ∧ cliEdge.val = cliNext.val + 8192 ∧
      LoopbackSynRcvdReadyFields server serverPort clientPort cliIss cliNext cliEdge ∧
      server.early.len = 0#usize ∧ server.incarnation.last_keep_alive = seq.FAR ∧
      LoopbackSynRcvdStorage server ∧ server.incarnation.cold_mask.val &&& 19 = 0 ∧
      server.reports = f.closedRow.reports := by
  have dropLen : (p1.synFrame.val.drop 20).length = 32 := by
    rw [List.length_drop]
    have frameLen : p1.synFrame.val.length = 52 := p1.frameLen
    omega
  have fits : (p1.synFrame.val.drop 20).length ≤ Usize.max := by
    rw [dropLen]
    scalar_tac
  let bytes : Slice U8 := Slice.from (p1.synFrame.val.drop 20) fits
  have value : bytes.val = p1.synFrame.val.drop 20 := Slice.from_val _ _
  have encoding : TcpSegmentRfc.tb bytes.val =
      TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (loopbackSynSpec serverPort clientPort p1.synTx.iss32) := by
    rw [value, ipv4_encodes_drop20_eq_payload p1.synFrame p1.ipDatagram p1.ipv4Encodes p1.ipIhl,
      p1.ipPayloadSyn]
  obtain ⟨server, cliIss, cliNext, cliEdge, iss, next, edge, take, ready, early, keepAlive, storage, hot, reports⟩ :=
    bare_ip_loopback_three_tcp_syn_rx_with_mask_and_reports p1 portsDistinct bytes
      (by change bytes.val.length = _; rw [value]; exact dropLen) encoding
  have mtu : p1.ss1.tcp.host.device_mtu = 1500#u32 := by
    rw [p1.ss1TcpHost, p1.synTx.hostAfterEq]
    exact opened.hostDeviceMtu
  obtain ⟨_, urgent, _, keepAliveFar⟩ := loopback_three_tcp_closed_fields f
  have atOnce : AnswersAtOnce p1.ss1.tcp.host bytes := by
    rw [p1.ss1TcpHost]
    exact (LoopbackListening.of_open opened.openPassiveRow f.closedState f.closedRecvBuf f.closedSendBuf
      f.closedNextRtt f.closedReset f.closedResend f.closedPending f.closedNow urgent keepAliveFar
      opened.serverState).answersAtOnce (extra := some f.closedRow) (by rw [p1.synTx.hostAfterEq])
      (by rw [p1.synTx.hostAfterEq]; exact opened.hostClock) (by rw [p1.synTx.hostAfterEq]; exact opened.hostOwedLen)
      (loopback_three_find_for_syn opened p1.synTx portsDistinct)
      (loopback_listen_row_quiet_fields_from_open f.closedRow opened.listenRow serverPort f.closedState f.closedOwes
        f.closedReset f.closedNow opened.openPassiveRow).2.2.2.1
      p1.synTx.afterReset (fun _ is => Option.some.inj is ▸ f.closedReset)
      (by change bytes.val.length = _; rw [value]; exact dropLen) encoding
  refine ⟨server, cliIss, cliNext, cliEdge, ?_, iss, next, edge, ready, early, keepAlive, storage, hot, reports⟩
  apply bare_ip_loopback_receive_one_tcp_frame p1.iface1 (tableClocked p1.ss1 0#u64) p1.synFrame p1.ipDatagram
    (.Row 0#usize) _ p1.quiet1 (by rw [p1.ss1TcpCount]; decide)
    (by rw [p1.frameLen]; decide) (by rw [p1.frameLen]; decide)
    p1.ipv4Encodes p1.ipIhl (by rw [p1.ipTotalLen, p1.frameLen])
    p1.ipTos p1.ipMf p1.ipFragOff p1.ipProto p1.ipSrc p1.ipDst
    (fun _ same => (Slice.ext _ _ (same.trans value.symm) : _ = bytes) ▸ atOnce)
  intro actual actualValue
  have exactBytes : actual = bytes := by
    apply Slice.ext
    exact actualValue.trans value.symm
  rw [exactBytes, mtu]
  exact take

#print axioms loopback_three_tcp_closed_fields
#print axioms loopback_three_find_for_syn
end StackGlue.Poll
