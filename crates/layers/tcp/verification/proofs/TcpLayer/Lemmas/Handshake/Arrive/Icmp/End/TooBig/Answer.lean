import TcpLayer.Lemmas.Advice.PathMtu
import TcpLayer.Lemmas.Advice.Records
import TcpLayer.Lemmas.Advice.Rel
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.TooBig

/-! # The arrival of an ICMP Packet Too Big, by its answer

`icmp_error_with_quote` answers a Packet Too Big in one of two ways. With no advice to raise
the row is written back as `path_mtu` and its retry leave it (`arrive_icmp_too_big_records`).
For a resend past R1 the row and the host owe negative advice first (RFC 9293 section
3.8.3 (b)): `arrive_icmp_too_big_advised` logs the advice entry and then runs the same path-MTU
cut, `path_cut_records`, from the row that owes it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeIcmpSpecs
open TcpLayerTopAdviceEntry (advised)
open TcpLayerTopTimersTickFrame (SlotUpdate)

set_option autoImplicit false

namespace TcpLayerTopHandshakeArriveIcmpEnd

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32} {M Bf Rn Rw Ow : Type}

/-- A Packet Too Big that raises no advice leaves a row whose next send of SND.UNA has the
advice it needs: the retry it arms is below R1, and without one the row may send no more than
it might before. -/
theorem r1Advice_of_path_kept
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {row reduced after : conn.Conn Bf Rn} {mtu : U32} {total ihl : U16} {inc : Inc Msg}
    (path : icmp.Conn.path_mtu bR bM eR eM row mtu total ihl = ok reduced)
    (frame : IcmpPathRowFrame row reduced after)
    (retry : after = reduced ∨ TcpEffect.icmpRetryEffect reduced after.flight = .Kept)
    (old : TcpLayerTopRowRecovery.RowRecovery row inc) (out : row.send.una.val < row.send.max.val) :
    TcpLayerTopRowRecovery.R1Advice after inc := by
  obtain ⟨flight, retrans, send, state⟩ : reduced.flight = row.flight ∧ reduced.retrans = row.retrans ∧
      reduced.send = row.send ∧ reduced.state = row.state := by
    cases (TcpEffect.path_mtu_effect ..).mp path <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have sendKept : after.send = row.send := by rw [frame.afterShape]; exact send
  have stateKept : after.state = row.state := by rw [frame.afterShape]; exact state
  intro four may reached
  suffices before : TcpLayerTopRowRecovery.MaySendUna row from
    (show TcpLayerTopRowRecovery.R1Advice after inc from
      old.r1.advice.append_quiet (es := []) (fun _ => stateKept ▸ four) (by rw [sendKept])
        (by rw [sendKept]) (by rw [sendKept]) (fun _ => before) rfl (List.append_nil _).symm (List.forall_mem_nil _))
      four may reached
  rcases may with atUna | owes
  · exact .inl (by rwa [sendKept] at atUna)
  rcases retry with same | kept
  · exact .inr (owes.of_le (by rw [sendKept]) (by rw [sendKept]) (by rw [same, flight]; exact .refl _))
  · have armed : after.flight.retry_end ≠ 0#u64 := owes.2.elim
      (fun data none => absurd (none ▸ data.2) (Nat.not_lt_zero _)) (·.2.2)
    have below : ¬ conn.R1_RETRANSMISSIONS ≤ row.retrans.retransmissions := fun past => by
      rw [← retrans] at past
      simp [TcpEffect.icmpRetryEffect, TcpEffect.icmpRetryAdvises, armed, past] at kept
    have counted := (old.retrans_origin_sync (stateKept ▸ four) out).2.2
    rw [UScalar.le_equiv, conn.R1_RETRANSMISSIONS_val, counted] at below
    rw [TcpLayerTopRowRecovery.r1Pos, sendKept] at reached
    have := U8.max_eq
    omega

/-- Writing one row back updates its slot alone. -/
theorem slotUpdate_written {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    {row : conn.Conn Bf Rn} {rows : Rw} (reports advice : Bool)
    (lesson : Option fictionet_interface_datagrams.TooBig)
    (written : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows j =
        if j = at_ then ok (some row) else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) :
    SlotUpdate mem s
      { s with rows := rows, reports_owed := reports, advice_owed := advice, too_big := lesson } at_ row where
  clock := rfl
  owed := rfl
  owed_start := rfl
  owed_len := rfl
  key_eq := rfl
  turn := rfl
  deferred_mask := rfl
  deferred_at := rfl
  count := written.1
  other := fun j other => (written.2 j).trans (ite_eq_right other)
  at_row := (written.2 at_).trans (ite_eq_left rfl)

section

variable {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
  (now eff : U64) (p : U8) (e : fictionet_interface_datagrams.Errored (Slice U8))
  (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {cs : Nat → List (Inc Msg)}
  (hreadsW : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
  (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
  (hnbW : NotBeforeInv deviceMtu mem laws s cs l) (hdueW : DueInv deviceMtu mem laws s cs l)
  (hrec : TcpLayerTopRowsInvPlus.RecordsInv deviceMtu laws s cs)
  (heff : eff.val = max s.clock.val (callTime now))
  (hproto6 : (tcpErroredOf e).protocol = 6)
  (at_ : Usize) (row reduced row1 : conn.Conn Bf Rn)
  (row_mut_back : Option (conn.Conn Bf Rn) → Rw)
  (hslot : SlotSome mem s at_ row) (hft : HasFourTuple row.state)
  (hqpair_row : icmpQuotedPair (tcpErroredOf e) = some (endsToPair row.ends))
  (qseq : U32) (hqseq_spec : (tcpErroredOf e).quotedSeq = some (UInt32.ofNat qseq.val))
  (msg : fictionet_interface_datagrams.IcmpMessage)
  (hmsg : fictionet_interface_datagrams.ErroredSharedASliceU8.message e = ok msg)
  (hback_of : ∀ r_new : conn.Conn Bf Rn,
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (row_mut_back (some r_new)) =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
    ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (row_mut_back (some r_new)) j =
      if j = at_ then ok (some r_new) else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
  (mtu : U32) (qtl qihl : U16) (pos : U64)
  (hlift : seq.lift_seq row.send.una qseq = ok pos)
  (huna_le : row.send.una ≤ pos) (hpos_lt : pos < row.send.max)
  (hreading : icmp.reading msg (tcpErroredOf e).ipv6 = ok (.TooBig mtu))
  (path : icmp.Conn.path_mtu
    mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst
    row mtu qtl qihl = ok reduced)
  (flightAfter : FlightWf (runsLaw laws) row1.flight row1.send.iss.val row1.send.una.val
    row1.send.max.val (max row.send.una.val (row.send.iss.val + 1) + row.send_buffer.len.val))
  (legacyQuote : (tcpErroredOf e).ipv6 = false →
    qtl.val = (tcpErroredOf e).quotedTotalLength ∧
    qihl.val = (tcpErroredOf e).quotedHeaderLength ∧ (tcpErroredOf e).quotedHeaderLength ≤ 60)
  (selectedIPv4 : (tcpErroredOf e).ipv6 = false → quotedNetworkIpv6 row.ends.network = false)
  (tb : Option fictionet_interface_datagrams.TooBig)
  (selectedFamily : quotedNetworkIpv6 row.ends.network = (tcpErroredOf e).ipv6)
  (controlBounds : 2 ≤ (tcpErroredOf e).messageLength)
  (below : ¬ (if (tcpErroredOf e).ipv6 then mtu < icmp.MTU_MIN_V6 else mtu ≠ 0#u32 ∧ mtu < icmp.MTU_MIN_V4))

include now hRel hreadsW hrows hnbW hdueW hrec hslot hft huna_le hpos_lt path in
/-- A notice that arms the path retry lowers the path MSS the host uses. -/
theorem path_cut_of_armed
    (arms : reduced.incarnation.agreed.send_mss < row.incarnation.agreed.send_mss ∧
      reduced.incarnation.send.iss < reduced.incarnation.send.una) :
    min reduced.send_cold.path_mss.val
        (TcpLayerTopRowPath.cfgPath deviceMtu (config.receive_bytes (slotRecordId at_ row)) key (TcpLayerTopRowPath.rowIpVersion row) [] -
          fixedHeaderLen) <
      min row.send_cold.path_mss.val
        (TcpLayerTopRowPath.cfgPath deviceMtu (config.receive_bytes (slotRecordId at_ row)) key (TcpLayerTopRowPath.rowIpVersion row) [] -
          fixedHeaderLen) := by
  obtain ⟨_, _, reads, rows, _, _, ⟨slot, _, last, matched⟩, cong, live, _⟩ :=
    TcpLayerTopRowsInvPlusSteps.clock_step_selected_path now hRel hreadsW ⟨hrows, hrec⟩
      hnbW hdueW hslot hft ⟨huna_le, hpos_lt⟩
  obtain ⟨_, selected⟩ := List.getLast?_eq_some_iff.mp last
  exact armed_path_cut reads rows.1 slot selected matched cong hft live path arms (config.receive_bytes (slotRecordId at_ row)) key

include hRel hreadsW hrows hnbW hdueW hrec heff hproto6 hslot hft hqpair_row hqseq_spec hmsg hback_of
  hlift huna_le hpos_lt hreading path flightAfter legacyQuote selectedIPv4 selectedFamily controlBounds below

/-- **The arrival of a Packet Too Big that raises no advice**, for an MTU at or above the floor. -/
theorem arrive_icmp_too_big_records
    (frame : IcmpPathRowFrame row reduced row1)
    (retry : (¬ (reduced.incarnation.agreed.send_mss < row.incarnation.agreed.send_mss ∧
        reduced.incarnation.send.iss < reduced.incarnation.send.una) ∧ row1 = reduced) ∨
      ((reduced.incarnation.agreed.send_mss < row.incarnation.agreed.send_mss ∧
          reduced.incarnation.send.iss < reduced.incarnation.send.una) ∧
        TcpEffect.icmpRetryEffect reduced row1.flight = .Kept ∧
        flight.Flight.begin_retry mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst reduced.flight reduced.incarnation.send.una
          reduced.incarnation.send.max reduced.incarnation.agreed.send_mss
          (TcpEffect.icmpRetryFin reduced) = ok row1.flight))
    (harr : (tcpTakes mem).arrive s now (.Upward (.Error p e)) = ok (.Done,
      if row.reports.pending then
        { ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) with
          rows := row_mut_back (some row1), reports_owed := true, too_big := tb }
      else { ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) with
        rows := row_mut_back (some row1), too_big := tb })) :
    TcpLayerTopRowsInvPlus.ArriveOblRecords mem laws config key cookieKey deviceMtu s cs l h now (.Upward (.Error p e)) := by
  by_cases cut : min reduced.send_cold.path_mss.val
        (TcpLayerTopRowPath.cfgPath deviceMtu (config.receive_bytes (slotRecordId at_ row)) key (TcpLayerTopRowPath.rowIpVersion row) [] -
          fixedHeaderLen) <
      min row.send_cold.path_mss.val
        (TcpLayerTopRowPath.cfgPath deviceMtu (config.receive_bytes (slotRecordId at_ row)) key (TcpLayerTopRowPath.rowIpVersion row) [] -
          fixedHeaderLen)
  · obtain ⟨es, rel, atTime, onTime, step⟩ :=
      path_cut_records now eff p e hRel hreadsW hrows hnbW hdueW hrec heff hproto6 at_ row reduced row1
        hslot hft hqpair_row qseq hqseq_spec msg hmsg mtu qtl qihl pos hlift huna_le hpos_lt hreading path
        frame (retry.imp_right (And.imp_right And.right)) flightAfter legacyQuote selectedIPv4
        selectedFamily controlBounds below cut
        (fun inc last => r1Advice_of_path_kept path frame (retry.imp And.right fun armed => armed.2.1)
          ((hrec.records at_ row hslot).last inc last).1 (Nat.lt_of_le_of_lt huna_le hpos_lt))
        (slotUpdate_written (row.reports.pending || s.reports_owed) s.advice_owed tb (hback_of row1)) rfl
        (fun owed => by simp [owed])
    exact TcpLayerTopRowsInvPlus.arriveOblRecords_of_done (harr.trans (by cases row.reports.pending <;> rfl))
      rel step atTime onTime
  · rcases retry with ⟨noRetry, capped⟩ | ⟨arms, _⟩
    · exact arrive_icmp_no_reduce_branch now eff p e at_ row reduced row1 row_mut_back tb
        msg _ mtu qseq pos qtl qihl hRel hreadsW hrows hnbW hdueW hrec heff harr
        hslot hft hproto6 hqpair_row hqseq_spec rfl
        selectedFamily.symm hmsg controlBounds hreading hlift huna_le hpos_lt
        (fun ipv4 => (legacyQuote ipv4).1) (fun ipv4 => (legacyQuote ipv4).2)
        path cut noRetry capped (hback_of row1)
    · exact (cut (path_cut_of_armed now hRel hreadsW hrows hnbW hdueW hrec at_ row reduced hslot hft
        mtu qtl qihl pos huna_le hpos_lt path arms)).elim

/-- **The arrival of a Packet Too Big that owes negative advice for its resend**: the advice
entry on the row as it was, then the path-MTU cut of the row that owes it. -/
theorem arrive_icmp_too_big_advised
    (frame : IcmpPathRowFrame (advised row) (advised reduced) row1)
    (arms : reduced.incarnation.agreed.send_mss < row.incarnation.agreed.send_mss ∧
      reduced.incarnation.send.iss < reduced.incarnation.send.una)
    (begins : flight.Flight.begin_retry mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst reduced.flight reduced.incarnation.send.una
      reduced.incarnation.send.max reduced.incarnation.agreed.send_mss
      (TcpEffect.icmpRetryFin reduced) = ok row1.flight)
    (harr : (tcpTakes mem).arrive s now (.Upward (.Error p e)) = ok (.Done,
      { ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) with
        rows := row_mut_back (some row1), reports_owed := row.reports.pending || s.reports_owed,
        advice_owed := true, too_big := tb })) :
    TcpLayerTopRowsInvPlus.ArriveOblRecords mem laws config key cookieKey deviceMtu s cs l h now (.Upward (.Error p e)) := by
  let form := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  let t := form.clock l now
  have cut := path_cut_of_armed now hRel hreadsW hrows hnbW hdueW hrec at_ row reduced hslot hft
    mtu qtl qihl pos huna_le hpos_lt path arms
  obtain ⟨inc, rel1, reads1, ⟨rows1, records1⟩, timers1, due1, ⟨slot1, _, last, matched⟩, _, _, at1, on1⟩ :=
    TcpLayerTopRowsInvPlusSteps.clock_step_selected_path now hRel hreadsW ⟨hrows, hrec⟩
      hnbW hdueW hslot hft ⟨huna_le, hpos_lt⟩
  have clocked : TcpLayerStepClock.stepped s now = { s with clock := eff } := by
    rw [TcpLayerStepClock.stepped_eq, show TcpLayerStepClock.effNow s now = eff from
      UScalar.eq_of_val_eq (by rw [TcpLayerStepClock.effNow_val, heff]; exact Nat.max_comm _ _)]
  rw [clocked] at rel1 rows1 records1 timers1 due1 slot1
  obtain ⟨init, selected⟩ := List.getLast?_eq_some_iff.mp last
  have sent : row.send.iss.val < row.send.max.val :=
    Nat.lt_of_le_of_lt ((hrows.slot_wf at_ row hslot).connected hft).iss_le_una
      (Nat.lt_of_le_of_lt huna_le hpos_lt)
  have started : phase inc.agreed inc.proto ≠ .start := by
    rw [matched.phase_eq]
    cases state : row.state <;> simp [rowPhase, state, HasFourTuple, sent] at hft ⊢
  have time : eff.val = t := by
    rw [heff, hRel.clock_inv.clock_eq]
    exact Nat.max_comm _ _
  have advise := slotUpdate_written (s := { s with clock := eff }) s.reports_owed true s.too_big
    (hback_of (advised row))
  obtain ⟨rel2, at2, on2, cs2, grown, reads2, rows2, timers2, due2⟩ :=
    TcpLayerTopAdviceEntry.rel_snoc_advice rel1 reads1 rows1 timers1 due1 slot1 advise rfl rfl hft
      selected started time
  have records2 := TcpLayerTopAdviceEntry.recordsInv_snoc_advice records1 slot1 advise hft selected grown
  have slot2 : SlotSome mem _ at_ (advised row) :=
    slot1.imp fun _ counted => ⟨advise.count.trans counted.1, counted.2.1, advise.at_row⟩
  obtain ⟨es, rel3, at3, on3, cs3, reads3, rows3, timers3, due3, records3⟩ :=
    path_cut_records now eff p e rel2 reads2 rows2 timers2 due2 records2
      (by change eff.val = max eff.val _; omega) hproto6 at_ (advised row) (advised reduced) row1
      slot2 hft hqpair_row qseq hqseq_spec msg hmsg mtu qtl qihl pos hlift huna_le hpos_lt
      hreading (TcpLayerTopAdviceEntry.path_mtu_advised path) frame (.inr ⟨arms, begins⟩) flightAfter
      legacyQuote selectedIPv4 selectedFamily controlBounds below cut
      (fun _ last _ _ _ _ _ => by
        rw [grown, ite_eq_left (show slotRecordId at_ (advised row) = slotRecordId at_ row from rfl),
          List.getLast?_concat, Option.some.injEq] at last
        subst last
        change TcpLayerTopRowRecovery.AdviceSince _ (entries (TcpLayerTopFrame.Inc.appendOwn inc _).log) _
        rw [TcpLayerTopFrame.appendOwn_entries]
        exact .of_advice (es := [.negativeAdvice _]) (by simp) (List.mem_singleton_self _))
      (advise.replaced (slotUpdate_written (row.reports.pending || s.reports_owed) true tb (hback_of row1)))
      rfl (fun owed => by simp [show s.reports_owed = true from owed])
  have again : form.clock (l ++ [.clockTick t] ++ [.negativeAdvice (slotRecordId at_ row) inc.pair t]) now = t := by
    change max (callTime now) (form.latest _) = t
    rw [← rel2.clock_inv.clock_eq, ← time]
    change max _ eff.val = eff.val
    omega
  rw [again] at at3 on3
  simp only [List.append_assoc] at rel3 reads3 rows3 timers3 due3 records3
  refine TcpLayerTopRowsInvPlus.arriveOblRecords_of_done harr rel3
    ⟨cs3, reads3, rows3, timers3, due3, fun _ => records3 records2⟩ ?_
    fun recoverable => by simpa only [List.append_assoc] using on3 (on2 (on1 recoverable))
  intro x member
  rcases List.mem_append.mp member with tick | later
  · exact at1 x tick
  · exact (List.mem_append.mp later).elim (at2 x) (at3 x)

end

#print axioms arrive_icmp_too_big_records
#print axioms arrive_icmp_too_big_advised

end TcpLayerTopHandshakeArriveIcmpEnd
