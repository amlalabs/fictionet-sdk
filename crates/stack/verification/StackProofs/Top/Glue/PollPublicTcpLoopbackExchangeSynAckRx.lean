import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeSynAckRow

/-! Native loopback SYN-ACK ingress establishes client row 1 while preserving the other rows. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv
set_option autoImplicit false

namespace StackGlue.Poll
private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

/-- Take the native SYN-ACK into the reached active client while preserving
the server row and any closed spare. -/
theorem bare_ip_loopback_tcp_syn_ack_rx_in_table_and_mask
    (host : AppVecTcpHost) (serverRow clientRow : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    (tcpKey : Array U8 32#usize) (serverPort clientPort : U16) (hPortsNe : serverPort ≠ clientPort)
    (cliIss32 cliAck32 srvIss32 : U32) (cliIss64 cliNext64 srvIss64 srvNext64 : U64)
    (cliIssVal : cliIss64.val = seq.CYCLE.val + cliIss32.val)
    (cliNextVal : cliNext64.val = cliIss64.val + 1)
    (cliAckVal : cliAck32.val = (cliIss32.val + 1) % 2 ^ 32)
    (srvIssVal : srvIss64.val = seq.CYCLE.val + srvIss32.val)
    (srvNextVal : srvNext64.val = srvIss64.val + 1)
    (hHostRows : host.rows = loopbackSynTable serverRow clientRow extra)
    (hHostClk : host.clock = 0#u64) (hHostCookies : host.cookies = none) (hHostKey : host.key = tcpKey)
    (serverState : serverRow.incarnation.state = .SynReceived)
    (serverEnds : serverRow.incarnation.ends =
      { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address,
        local_port := serverPort, remote_port := clientPort })
    (hC : LoopbackClientSynSentAfterTxFields clientRow serverPort clientPort cliIss64 cliNext64)
    (synAckBytes : Slice U8) (hLen32 : synAckBytes.length = 32)
    (hEnc : TcpSegmentRfc.tb synAckBytes.val =
      TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (loopbackSynAckSpec serverPort clientPort srvIss32 cliAck32)) :
    ∃ (clientEstab : LoopbackTcpRow) (srvEdge64 : U64) (adv : Bool),
      srvEdge64.val = srvNext64.val + 8192 ∧
      Tcp.take_with_mtu vecTcpMemory host
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) synAckBytes
        .Taken false 0#u64 1500#u32 =
        ok (.Row 1#usize,
          { host with
            rows := loopbackSynTable serverRow clientEstab extra
            advice_owed := adv }) ∧
      LoopbackClientEstabFields clientEstab serverPort clientPort
        cliIss64 cliNext64 srvIss64 srvNext64 srvEdge64 ∧
      clientEstab.incarnation.cold_mask.val &&& 18 =
        clientRow.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val := by
  let net := fictionet_proto_tcp.segment.Network.V4
    bareIpLoopbackCidr.address bareIpLoopbackCidr.address
  obtain ⟨decoded, seg, b13, hDec, hSrc, hDst, -, -, -, -, -,
      hMss, hWs, -, hSack, hSegOk, hSegSeq, hSegAck, hSegFlags, hSegWin, hSegText, hSegStamps,
      hB13, hB13Syn⟩ :=
    loopback_syn_ack_decode_and_seg serverPort clientPort srvIss32 cliAck32
      synAckBytes hLen32 hEnc
  have hClock : Tcp.step_clock vecTcpMemory host 0#u64 =
      ok (0#u64, host) :=
    loopback_step_clock_zero host hHostClk
  have hKeep : syn_ignored seg.flags .Taken net = ok false := by
    have hSr : ∀ (s : I32) (k : Nat) (r : U32), s.val = ↑k → k < 32 →
        (bareIpLoopbackCidr.address.val >>> k) = r.val → (bareIpLoopbackCidr.address >>> s) = ok r := by
      intro s k r hs hk hr
      obtain ⟨v, hv, hvv, _⟩ := Library.ok_of_spec
        (U32.ShiftRight_IScalar_spec (x := bareIpLoopbackCidr.address) (y := s) (by omega) (by omega))
      have hTo : IScalar.toNat s = k := by simp [IScalar.toNat, hs]
      rwa [show v = r from UScalar.eq_of_val_eq (by rw [hvv, hTo, hr])] at hv
    have hSr24 : (bareIpLoopbackCidr.address >>> 24#i32) = ok 192#u32 :=
      hSr 24#i32 24 192#u32 rfl (by decide) (by unfold bareIpLoopbackCidr; decide)
    have hSr28 : (bareIpLoopbackCidr.address >>> 28#i32) = ok 12#u32 :=
      hSr 28#i32 28 12#u32 rfl (by decide) (by unfold bareIpLoopbackCidr; decide)
    have hNotGrp : fictionet_core.endpoints.Address.is_group
        (.V4 (core.num.U32.to_be_bytes bareIpLoopbackCidr.address)) = ok false := by
      unfold fictionet_core.endpoints.Address.is_group
      simp only [lift, Std.bind_ok, AddressOctets.u32_from_to, hSr28,
        show ¬ (12#u32 : U32) = 14#u32 by decide, ↓reduceIte]
      rw [show decide (bareIpLoopbackCidr.address = core.num.U32.MAX) = false by
        unfold bareIpLoopbackCidr core.num.U32.MAX U32.rMax; decide]
    rw [TcpEffect.syn_ignored_eq, hSegFlags,
      show arrive.has (arrive.SYN ||| arrive.ACK) arrive.SYN = ok true by
        simp only [arrive.has, arrive.SYN, arrive.ACK, lift, Std.bind_ok]; rfl,
      Std.bind_ok, ite_eq_left rfl, TcpEffect.syn_ignored_at_eq]
    unfold net addresses_of syn_source_unspecified
    simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte,
      show fictionet_core.addresses.Address.v4 bareIpLoopbackCidr.address =
        ok (.V4 (core.num.U32.to_be_bytes bareIpLoopbackCidr.address)) by
          simp [fictionet_core.addresses.Address.v4, lift],
      hSr24, show decide ((192#u32 : U32) = 0#u32) = false by decide]
    change (do let b2 ← fictionet_core.endpoints.Address.is_group _; let b3 ← fictionet_core.endpoints.Address.is_group _; ok ((false || b2) || b3)) = ok false
    rw [hNotGrp, Std.bind_ok, Std.bind_ok]; rfl
  have hFind : Tcp.find_for vecTcpMemory host net
      decoded.fields.source_port decoded.fields.destination_port = ok (some 1#usize) := by
    rw [hSrc, hDst]
    exact loopback_find_for_syn_ack_in_table host serverRow clientRow extra
      serverPort clientPort hHostRows hPortsNe
      serverState serverEnds hC.state hC.ends
  have hMut1 : vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
      host.rows 1#usize =
      ok (some clientRow, fun v =>
        alloc.vec.Vec.mk (host.rows.slice.set_opt 1#usize v)) := by
    rw [hHostRows, loopback_vec_row_mut]; cases extra <;> rfl
  let hostTicked : AppVecTcpHost :=
    { host with
      advice_owed := clientRow.incarnation.retrans.negative_advice_owed ||
        host.advice_owed }
  have hTick : Tcp.tick_row_for_take vecTcpMemory host 1#usize 0#u64 =
      ok (false, hostTicked) := by
    have hNotDue : ¬ ((clientRow.incarnation.timers.wake.val ≤ (0#u64 : U64).val ∧
        clientRow.incarnation.timers.wake.val < seq.FAR.val) ∨
        ((0#u64 : U64) = seq.FAR ∧ clientRow.incarnation.tw_at_far = true)) := by
      rw [hC.timersWake, hC.twAtFar]
      unfold seq.FAR core.num.U64.MAX U64.rMax; decide
    have hRowEta : ({ clientRow with now := 0#u64 } : LoopbackTcpRow) = clientRow := by
      rw [← hC.now]
    have hTickRun : TcpLayerTickRowForTake.TickRun bRef bMut eRef eMut
        clientRow 0#u64 clientRow := by
      unfold TcpLayerTickRowForTake.TickRun
      rw [ite_eq_right hNotDue, hC.now,
        ite_eq_right (by decide : ¬ ((0#u64 : U64) > 0#u64)), hRowEta]
    have hSpec := TcpLayerTickRowForTake.tick_row_for_take_spec (mem := vecTcpMemory)
      host 1#usize 0#u64 clientRow clientRow _ hMut1 hTickRun
    rw [hSpec]
    congr 1
    refine Prod.ext (by rw [hC.state]; rfl) ?_
    unfold TcpLayerTickRowForTake.raiseFlags
    rw [hC.reportsPending]
    have hBack1 : alloc.vec.Vec.mk
        (host.rows.slice.set_opt 1#usize (some clientRow)) =
        host.rows := by
      rw [hHostRows]; cases extra <;> rfl
    simp [hostTicked, hBack1]
  have hConfirm : cookie.Tcp.confirm_cookie vecTcpMemory hostTicked 1#usize net
      decoded seg .Taken 0#u64 1500#u32 = ok hostTicked := by
    unfold cookie.Tcp.confirm_cookie
    rw [show hostTicked.cookies = none from hHostCookies]; rfl
  have hHandoff : Tcp.time_wait_handoff vecTcpMemory hostTicked 1#usize net
      decoded.fields.source_port decoded.fields.destination_port seg decoded.options.mss 1500#u32 =
      ok (TcpEffect.rowSynOffer clientRow seg, none) :=
    TcpEffect.time_wait_handoff_non_tw_eq vecTcpMemory hostTicked 1#usize net _ _ _ _ _
      clientRow (by change (vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows 1#usize) = _; rw [hHostRows, loopback_vec_row]; cases extra <;> rfl)
      (by rw [hC.state]; intro h; cases h)
  have hView : vecTcpMemory.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref hostTicked.owed =
      ok hostTicked.owed.slice := rfl
  have hRoom : hostTicked.owed_len = Slice.len hostTicked.owed.slice →
      Tcp.row_would_owe_reset vecTcpMemory hostTicked 1#usize seg = ok false ∧
      Tcp.syn_would_owe_reset vecTcpMemory hostTicked 1#usize seg decoded.options.mss net 1500#u32 = ok false := by
    intro _
    have hRd1 : vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
        hostTicked.rows 1#usize = ok (some clientRow) := by
      change vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
        host.rows 1#usize = _
      rw [hHostRows, loopback_vec_row]; cases extra <;> rfl
    have hNoRst : arrive.has seg.flags arrive.RST = ok false := by
      rw [hSegFlags]; simp only [arrive.has, arrive.SYN, arrive.ACK, arrive.RST, lift, Std.bind_ok]; rfl
    constructor
    · unfold Tcp.row_would_owe_reset
      rw [hRd1, Std.bind_ok]; dsimp only
      rw [hNoRst, Std.bind_ok, ite_eq_right (by decide : ¬ false = true), hC.state]
      dsimp only
      rw [show arrive.has seg.flags arrive.ACK = ok true by
          rw [hSegFlags]; simp only [arrive.has, arrive.SYN, arrive.ACK, lift, Std.bind_ok]; rfl,
        Std.bind_ok, ite_eq_left rfl, hC.sendUna, hSegAck,
        loopback_lift_seq_succ cliIss64 cliNext64 cliIss32 cliAck32
          cliIssVal cliAckVal cliNextVal, Std.bind_ok,
        hC.sendIss, ite_eq_right (by change ¬ (cliNext64.val ≤ cliIss64.val); have := cliNextVal; omega),
        hC.sendMax, ite_eq_right (by change ¬ (cliNext64.val > cliNext64.val); omega),
        hSegStamps]
      unfold arrive.Conn.echoes_unsent
      rw [conn.Conn.syn_timestamp_offer_eq, hC.activeTsMode, hC.settings]
      simp only [conn.Settings.DEFAULT, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
    · unfold Tcp.syn_would_owe_reset
      rw [show arrive.has seg.flags arrive.SYN = ok true by
          rw [hSegFlags]; simp only [arrive.has, arrive.SYN, arrive.ACK, lift, Std.bind_ok]; rfl,
        Std.bind_ok, ite_eq_left rfl, hNoRst, Std.bind_ok, ite_eq_right (by decide : ¬ false = true),
        hRd1, Std.bind_ok]; dsimp only
      rw [hC.state]; dsimp only
      rw [show core.option.Option.is_some seg.stamps = seg.stamps.isSome from rfl,
        loopback_send_mss_1460 clientRow hC.receiveMss hC.pathMss hMss hSegStamps, Std.bind_ok]
      rfl
  have hMut1T : vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
      hostTicked.rows 1#usize =
      ok (some clientRow, fun v =>
        alloc.vec.Vec.mk (hostTicked.rows.slice.set_opt 1#usize v)) := hMut1
  obtain ⟨clientEstab, srvEdge64, hSrvEdgeVal, hArriveRow0, hEstabFields, receivedMask⟩ :=
    loopback_conn_syn_ack_rx_and_mask clientRow tcpKey host.micros serverPort clientPort
      cliIss32 cliAck32 srvIss32
      cliIss64 cliNext64 srvIss64 srvNext64
      hC cliIssVal cliNextVal cliAckVal
      srvIssVal srvNextVal
      decoded seg synAckBytes hMss hWs hSack hSegSeq hSegAck hSegFlags hSegWin hSegText hSegStamps
      (TcpEffect.rowSynOffer clientRow seg)
  have hArriveRow : arrive_row_with_mtu bRef bMut eRef eMut clientRow
      hostTicked.key hostTicked.micros decoded seg synAckBytes net
      decoded.fields.source_port decoded.fields.destination_port false
      (TcpEffect.rowSynOffer clientRow seg) 0#u64 1500#u32 = ok (.None, clientEstab) := by
    change arrive_row_with_mtu bRef bMut eRef eMut clientRow
      host.key host.micros decoded seg synAckBytes net _ _ _ _ _ _ = _
    rw [hHostKey, hSrc, hDst]; exact hArriveRow0
  have hTakeGen : Tcp.take_general_with_mtu vecTcpMemory host net synAckBytes
      .Taken false 0#u64 1500#u32 =
      ok (.Row 1#usize,
        { host with
          rows := loopbackSynTable serverRow clientEstab extra
          advice_owed := hostTicked.advice_owed }) := by
    have hEq := TcpLayerTakeGeneral.take_general_with_mtu_row_eq (mem := vecTcpMemory)
      host host hostTicked hostTicked
      net synAckBytes .Taken false 0#u64 0#u64 1500#u32 decoded seg 1#usize
      (TcpEffect.rowSynOffer clientRow seg) hostTicked.owed.slice
      clientRow clientEstab _ .None 0#u8 none 0#u32
      hClock hDec hSegOk hKeep hFind hTick hConfirm hHandoff hView hRoom hMut1T hArriveRow
      (.quiet (Or.inl rfl))
    refine hEq.trans (congrArg ok (congrArg (Prod.mk (Arrived.Row 1#usize)) ?_))
    unfold TcpLayerTakeGeneral.written
    rw [hEstabFields.reportsPending, ite_eq_right (by decide : ¬ false = true)]
    have hHTRows : hostTicked.rows = loopbackSynTable serverRow clientRow extra := hHostRows
    refine congrArg (fun r => { hostTicked with rows := r }) ?_
    rw [hHTRows]; cases extra <;> rfl
  have hTakeMtu : Tcp.take_with_mtu vecTcpMemory host net synAckBytes
      .Taken false 0#u64 1500#u32 =
      ok (.Row 1#usize,
        { host with
          rows := loopbackSynTable serverRow clientEstab extra
          advice_owed := hostTicked.advice_owed }) := by
    rw [TcpEffect.Tcp.take_with_mtu_eq]
    rw [ite_eq_right (by decide : ¬ (1500#u32 : U32) = 0#u32)]
    have hGe20 : Slice.len synAckBytes ≥ fictionet_proto_tcp.segment.FIXED_LEN := by
      unfold fictionet_proto_tcp.segment.FIXED_LEN
      change (20#usize : Usize).val ≤ synAckBytes.len.val
      rw [Slice.len_val, hLen32]; decide
    rw [ite_eq_left hGe20, hB13, Std.bind_ok]
    simp only [lift, Std.bind_ok]
    rw [ite_eq_right hB13Syn]
    exact hTakeGen
  exact ⟨clientEstab, srvEdge64, hostTicked.advice_owed, hSrvEdgeVal, hTakeMtu, hEstabFields, receivedMask⟩
theorem bare_ip_loopback_tcp_syn_ack_rx_in_table
    (host : AppVecTcpHost) (serverRow clientRow : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    (tcpKey : Array U8 32#usize) (serverPort clientPort : U16) (hPortsNe : serverPort ≠ clientPort)
    (cliIss32 cliAck32 srvIss32 : U32) (cliIss64 cliNext64 srvIss64 srvNext64 : U64)
    (cliIssVal : cliIss64.val = seq.CYCLE.val + cliIss32.val)
    (cliNextVal : cliNext64.val = cliIss64.val + 1)
    (cliAckVal : cliAck32.val = (cliIss32.val + 1) % 2 ^ 32)
    (srvIssVal : srvIss64.val = seq.CYCLE.val + srvIss32.val)
    (srvNextVal : srvNext64.val = srvIss64.val + 1)
    (hHostRows : host.rows = loopbackSynTable serverRow clientRow extra)
    (hHostClk : host.clock = 0#u64) (hHostCookies : host.cookies = none) (hHostKey : host.key = tcpKey)
    (serverState : serverRow.incarnation.state = .SynReceived)
    (serverEnds : serverRow.incarnation.ends =
      { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address,
        local_port := serverPort, remote_port := clientPort })
    (hC : LoopbackClientSynSentAfterTxFields clientRow serverPort clientPort cliIss64 cliNext64)
    (synAckBytes : Slice U8) (hLen32 : synAckBytes.length = 32)
    (hEnc : TcpSegmentRfc.tb synAckBytes.val =
      TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (loopbackSynAckSpec serverPort clientPort srvIss32 cliAck32)) :
    ∃ (clientEstab : LoopbackTcpRow) (srvEdge64 : U64) (adv : Bool),
      srvEdge64.val = srvNext64.val + 8192 ∧
      Tcp.take_with_mtu vecTcpMemory host
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) synAckBytes
        .Taken false 0#u64 1500#u32 =
        ok (.Row 1#usize,
          { host with
            rows := loopbackSynTable serverRow clientEstab extra
            advice_owed := adv }) ∧
      LoopbackClientEstabFields clientEstab serverPort clientPort
        cliIss64 cliNext64 srvIss64 srvNext64 srvEdge64 := by
  obtain ⟨client, edge, advice, edgeValue, take, fields, _⟩ :=
    bare_ip_loopback_tcp_syn_ack_rx_in_table_and_mask host serverRow clientRow extra tcpKey
      serverPort clientPort hPortsNe cliIss32 cliAck32 srvIss32 cliIss64 cliNext64 srvIss64 srvNext64
      cliIssVal cliNextVal cliAckVal srvIssVal srvNextVal hHostRows hHostClk hHostCookies hHostKey
      serverState serverEnds hC synAckBytes hLen32 hEnc
  exact ⟨client, edge, advice, edgeValue, take, fields⟩

theorem bare_ip_loopback_tcp_syn_ack_rx_and_mask
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16}
    (hPortsNe : serverPort ≠ clientPort)
    {opened : BareIpLoopbackTcpOpenedState f serverPort clientPort}
    {p1 : BareIpLoopbackPoll1SynOutcome opened}
    (p2 : BareIpLoopbackPoll2SynAckOutcome hPortsNe p1)
    (synAckBytes : Slice U8) (hLen32 : synAckBytes.length = 32)
    (hEnc : TcpSegmentRfc.tb synAckBytes.val =
      TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (loopbackSynAckSpec serverPort clientPort p2.synAckTx.srvIss32 p2.synAckTx.cliAck32)) :
    ∃ (clientEstab : LoopbackTcpRow) (srvEdge64 : U64) (adv : Bool),
      srvEdge64.val = p2.synAckTx.srvNext64.val + 8192 ∧
      Tcp.take_with_mtu vecTcpMemory p2.synAckTx.hostAfter
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) synAckBytes
        .Taken false 0#u64 1500#u32 =
        ok (.Row 1#usize,
          { p2.synAckTx.hostAfter with
            rows := loopbackTwoTcpRows p2.synAckTx.serverAfter clientEstab
            advice_owed := adv }) ∧
      LoopbackClientEstabFields clientEstab serverPort clientPort
        p1.synTx.iss64 p1.synTx.next64 p2.synAckTx.srvIss64 p2.synAckTx.srvNext64 srvEdge64 ∧
      clientEstab.incarnation.cold_mask.val &&& 18 =
        p1.synTx.rowAfter.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val := by
  exact bare_ip_loopback_tcp_syn_ack_rx_in_table_and_mask p2.synAckTx.hostAfter p2.synAckTx.serverAfter
    p1.synTx.rowAfter none tcpKey serverPort clientPort hPortsNe
    p1.synTx.iss32 p2.synAckTx.cliAck32 p2.synAckTx.srvIss32
    p1.synTx.iss64 p1.synTx.next64 p2.synAckTx.srvIss64 p2.synAckTx.srvNext64
    p1.synTx.issVal p1.synTx.nextVal p2.synAckTx.cliAckVal p2.synAckTx.srvIssVal p2.synAckTx.srvNextVal
    (by rw [p2.synAckTx.hostAfterEq]; rfl)
    (by rw [p2.synAckTx.hostAfterEq, p1.synTx.hostAfterEq]; exact opened.hostClock)
    (by rw [p2.synAckTx.hostAfterEq, p1.synTx.hostAfterEq]; exact opened.hostCookies)
    (by rw [p2.synAckTx.hostAfterEq, p1.synTx.hostAfterEq]; exact opened.hostKey)
    p2.synAckTx.afterState p2.synAckTx.afterEnds (loopback_syn_tx_row_after_fields opened p1.synTx)
    synAckBytes hLen32 hEnc
theorem bare_ip_loopback_tcp_syn_ack_rx
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16}
    (hPortsNe : serverPort ≠ clientPort)
    {opened : BareIpLoopbackTcpOpenedState f serverPort clientPort}
    {p1 : BareIpLoopbackPoll1SynOutcome opened}
    (p2 : BareIpLoopbackPoll2SynAckOutcome hPortsNe p1)
    (synAckBytes : Slice U8) (hLen32 : synAckBytes.length = 32)
    (hEnc : TcpSegmentRfc.tb synAckBytes.val =
      TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (loopbackSynAckSpec serverPort clientPort p2.synAckTx.srvIss32 p2.synAckTx.cliAck32)) :
    ∃ (clientEstab : LoopbackTcpRow) (srvEdge64 : U64) (adv : Bool),
      srvEdge64.val = p2.synAckTx.srvNext64.val + 8192 ∧
      Tcp.take_with_mtu vecTcpMemory p2.synAckTx.hostAfter
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) synAckBytes
        .Taken false 0#u64 1500#u32 =
        ok (.Row 1#usize,
          { p2.synAckTx.hostAfter with
            rows := loopbackTwoTcpRows p2.synAckTx.serverAfter clientEstab
            advice_owed := adv }) ∧
      LoopbackClientEstabFields clientEstab serverPort clientPort
        p1.synTx.iss64 p1.synTx.next64 p2.synAckTx.srvIss64 p2.synAckTx.srvNext64 srvEdge64 := by
  obtain ⟨client, edge, advice, edgeValue, take, fields, _⟩ :=
    bare_ip_loopback_tcp_syn_ack_rx_and_mask hPortsNe p2 synAckBytes hLen32 hEnc
  exact ⟨client, edge, advice, edgeValue, take, fields⟩

#print axioms bare_ip_loopback_tcp_syn_ack_rx_in_table_and_mask
#print axioms bare_ip_loopback_tcp_syn_ack_rx_and_mask
#print axioms bare_ip_loopback_tcp_syn_ack_rx
#print axioms bare_ip_loopback_tcp_syn_ack_rx_in_table

end StackGlue.Poll
