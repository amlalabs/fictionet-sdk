import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Walk
import TcpLayer.Lemmas.Sack.Newest
import TcpLayer.Lemmas.Stream.Closed
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs
import TcpLayer.Lemmas.Data.General.Go.Reads.Reopens
import TcpLayer.Lemmas.Data.Send
import TcpLayer.Lemmas.Handshake.Host.ReadsSwap
import TcpLayer.Lemmas.Timers.Emit.Row
import TcpLayer.Lemmas.Handshake.Conn.Specs
import TcpLayer.Lemmas.Handshake.Conn.Ops
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Agreed
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs.End
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Trace
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Row
import TcpLayer.Lemmas.Timers.Tick.Shared
import TcpLayer.Lemmas.Timers.Row.Emit.Active
import TcpLayer.Lemmas.Row.PeerFinSynAcked
import TcpProtoSpec.Progress
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PlanFlags
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.ObsKept
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.RtoFields
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.RcvSync
import TcpLayer.Lemmas.Timers.Rto.Rfc
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Cong.Wrap
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Cong.Gate.Emit
/-! # TcpLayerTopTimersRowEmitResidual: RowMatchesInc after the emit from the minimal residual -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Part Fld Obs RowAgree rowBounds_of_rowsInv rowMatchesInc_frame
  Inc.appendOwn appendOwn_log appendOwn_entries appendOwn_proto NonOpenOf hostQuiet_kept)
open TcpLayerTopFrameHost (SlotStep slot_after slot_before
  active_before active_after recordId_eq)
open TcpLayerTopFrameHostRows (ChangedRows nextStart_ne_listen)
open TcpLayerTopFrameHostDue (ChangedNotBefore ChangedDue NoNewAck)
open TcpLayerTopRowsInvPlus (ReopenKept RecordsInv RowRecords RowsInvPlus TcpTopInvPlus
  recordsInv_after)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len)
open TcpLayerTopTimersBurstSent (PlanFacts SentCursor sent_cursor sent_retransmit_timer
  sent_retransmit_armed sent_retransmit_armed_of_finite_hold sent_established_fin_frame)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry)
open TcpLayerTopTimersSendEndpoint (SentEndpointObl endpointTraceUntimed_and_noPending_snoc_sent)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved emitChangedParts rowSendMore
  emitCallsEvs AuxTraceChainOk RowEmitInputs timer_row_emit prepare_row_origin_spec
  emit_row_exec_spec emit_row_wire_spec)
open TcpLayerTopTimersRowEmitInputs (emitSendLocal emitSendLocal_held_ok
  emitSendLocal_receiveState_snoc emitSendLocal_window_syn emitSendLocal_window_nonSyn
  write_ports_rst_and_data emit_ports_from_pair emit_open_local_addr emit_ipFields_of_routeFree
  emit_ipFields_of_kept emit_open_source_sel_of_no_wildcard emit_locAddr_of_consistent
  emit_finAfter_obl emit_isn_non_first_syn emit_isn_seated_at_clock emit_sendUrg_of_inactive
  emit_sentObl_nonStream reopenOkUntimed_snoc_sent_opened emitAuxNil emitBaseKeptObs
  emit_obs_kept_base sentCore_four_not_tw reopenKept_of_emit rowPathCong_after_emit
  rowSackCong_after_emit RowEmitStepResidual RowEmitResidual rowEmitInputs_of_residual
  timer_row_emit_of_residual recordsInv_after_emit)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

section TouchedFields

/-- `agreed_sack_sync` after `Layer.emit`: the send keeps the agreement and the state class
(SYN-RECEIVED, ESTABLISHED and CLOSE-WAIT may move on to FIN-WAIT-1 or LAST-ACK), adds no
peer SYN (`peerSyn_snoc_sent`), and a SYN it adds carries SACK-permitted when SACK is on
(`hsyn_sack`, from `write_wire_facts`). -/
theorem agreed_sack_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {tx : Tx} {more : SendMore}
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hcore : SentCorePreserved row row')
    (hsyn_sack : tx.seg.isSyn = true → row.agreed.sack = conn.Sack.On →
      tx.seg.hasSackPermitted = true) :
    Fld.holds lwB lwE l' nm row' (Inc.appendOwn inc [.entry (.sent tx more)]) .agreed_sack_sync := by
  dsimp only [Fld.holds]
  intro hft' hss' htw'
  have hft1 : HasFourTuple row'.incarnation.state := hft'
  have hss1 : row'.incarnation.state ≠ .SynSent := hss'
  have htw1 : row'.incarnation.state ≠ .TimeWait := htw'
  have hold : HasFourTuple row.incarnation.state ∧ row.incarnation.state ≠ .SynSent ∧
      row.incarnation.state ≠ .TimeWait := by
    rcases hcore.state_step with e | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
    · rw [← e]; exact ⟨hft1, hss1, htw1⟩
    all_goals
      rw [e]
      refine And.intro (by trivial) (And.intro ?_ ?_) <;> intro h <;> cases h
  obtain ⟨hiff, himp⟩ := hrm0.agreed_sack_sync hold.1 hold.2.1 hold.2.2
  have hag : row'.agreed.sack = row.agreed.sack := by
    show row'.incarnation.agreed.sack = row.incarnation.agreed.sack
    rw [hcore.agreed_eq]
  have hproto2 : (Inc.appendOwn inc [.entry (.sent tx more)]).proto = inc.proto ++ [.sent tx] := by
    rw [appendOwn_proto]; rfl
  rw [hproto2, TcpLayerTopTimersSendRfc.peerSyn_snoc_sent,
    TcpLayerTopTimersSendRfc.ourSyns_snoc_sent, hag]
  refine ⟨hiff, fun hon hne => ?_⟩
  rw [List.any_append]
  by_cases h0 : ourSyns inc.proto = []
  · rw [h0] at hne ⊢
    cases hs : tx.seg.isSyn
    · simp [hs] at hne
    · simp [hs, hsyn_sack hs hon]
  · simp [himp hon h0]

/-- The keep-alive facts `keepAliveForm` reads: SYN acknowledged, SND.UNA = SND.NXT, and
SEG.SEQ = SND.NXT - 1. -/
private theorem keepAliveForm_facts {st : SndState} {sg : Segment}
    (h : keepAliveForm st sg = true) :
    st.synAcked = true ∧ st.una = st.nxt ∧ sg.header.seq = st.nxt - 1 := by
  unfold keepAliveForm at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2, h.1.2⟩

/-- Bit 4 of a flag byte is the `ACK` mask: a set bit 4 makes `flags &&& ACK` nonzero. -/
private theorem and_ack_ne_zero_of_bit4 {f : U8} (h : f.val.testBit 4 = true) :
    (f &&& arrive.ACK) ≠ 0#u8 := by
  have hm : arrive.ACK.val = 2 ^ 4 := by simp [arrive.ACK]
  have hval : (f &&& arrive.ACK).val = if f.val.testBit 4 then 2 ^ 4 else 0 := by
    rw [UScalar.val_and, hm, Nat.and_two_pow]
    cases f.val.testBit 4 <;> simp
  rw [h] at hval
  simp only [↓reduceIte] at hval
  intro heq
  have hv := congrArg UScalar.val heq
  rw [hval] at hv
  change 2 ^ 4 = 0 at hv
  omega

/-- `RowMatchesInc.rcv_sync`'s window bound for a segment without SYN (RFC 7323 section 2.3:
the window field is scaled by Rcv.Wind.Shift once scaling is in force): the written window is
`b.window` (`write_ports_rst_and_data`), the sent edge is at least RCV.NXT plus `b.window`
scaled by the row's receive shift (`SentPost.ack_set`), and Rcv.Wind.Shift in force is that
shift or 0 (`agreed_sync`; in SYN-SENT the peer's SYN is not processed, so 0). -/
theorem emit_win_le_nonSyn {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {b : output.Built} {len : Usize} {now end1 : U64} {out out' : Slice U8}
    {seg : TcpProtoSpec.Segment}
    (ready : PreparedRowReady bR bM eR eM row b len)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row b.plan)
    (hwr : output.Conn.write bR bM eR eM row b out = ok (true, out'))
    (hencs : TcpProtoSpec.Encodes (rowNet row.ends.network) seg (tcpOcts out'.val))
    (hpost : SentPost lwB row row' b now end1)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hsyn : seg.header.flags.syn = b.plan.flags.val.testBit 1)
    (hnosyn : seg.isSyn = false) (hack : seg.header.flags.ack = true) :
    seg.header.window.toNat * 2 ^ rcvShiftNow inc.agreed inc.proto ≤
      row'.incarnation.recv.edge.val - row.incarnation.recv.next.val := by
  have hbuf : ∃ st, bR.as_ref row.send_buffer.storage = ok st :=
    ⟨_, lwB.as_ref row.send_buffer.storage⟩
  obtain ⟨-, -, -, hack_bit, hwin, -⟩ :=
    write_ports_rst_and_data bR bM eR eM row b len out out' seg ready hspan hbuf hwr hencs
  have hbit1 : b.plan.flags.val.testBit 1 = false := by
    rw [← hsyn]; exact hnosyn
  have hbit4 : b.plan.flags.val.testBit 4 = true := by
    rw [← hack_bit]; exact hack
  have hsyn0 : ((b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) = 0#u8 := by
    apply (syn_fin_syn_eq _).mpr
    apply UScalar.eq_of_val_eq; rw [UScalar.val_and]
    have hs2 : arrive.SYN.val = 2 ^ 1 := by unfold arrive.SYN; decide
    rw [hs2, Nat.and_two_pow, hbit1]; rfl
  have hedge := (hpost.ack_set (and_ack_ne_zero_of_bit4 hbit4)).2.2.2.2.2.2.2.2.2.1 hsyn0
  have hshift : rcvShiftNow inc.agreed inc.proto ≤ row.incarnation.agreed.receive_shift.val := by
    unfold rcvShiftNow
    split
    · rename_i hcond
      by_cases hss : row.incarnation.state = .SynSent
      · exfalso
        have hps := TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent hss hrm0
        simp [handshakeSeen, hps] at hcond
      · exact le_of_eq (hrm0.agreed_sync ready.live hss).2.1
    · exact Nat.zero_le _
  have hwv : seg.header.window.toNat = b.window.val := by
    rw [hwin, TcpSegmentRfc.u16_toNat]
  rw [hwv, hedge]
  have hpow : 2 ^ rcvShiftNow inc.agreed inc.proto ≤ 2 ^ row.incarnation.agreed.receive_shift.val :=
    Nat.pow_le_pow_right (by norm_num) hshift
  have hmul := Nat.mul_le_mul_left b.window.val hpow
  have hB := le_max_right row.incarnation.recv.edge.val
    (row.incarnation.recv.next.val + b.window.val * 2 ^ row.incarnation.agreed.receive_shift.val)
  omega

/-- `RowMatchesInc.rcv_sync`'s window bound for a segment with SYN (RFC 7323 section 2.2:
the window field of a SYN is never scaled): the written window is `b.window`
(`write_ports_rst_and_data`), and the sent edge is at least RCV.NXT plus `b.window`
(`SentPost.ack_set`: output.rs `sent` calls `offered_syn` with the field it wrote). -/
theorem emit_win_le_syn {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM}
    {row row' : conn.Conn Bf Rn}
    {b : output.Built} {len : Usize} {now end1 : U64} {out out' : Slice U8}
    {seg : TcpProtoSpec.Segment}
    (ready : PreparedRowReady bR bM eR eM row b len)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row b.plan)
    (hwr : output.Conn.write bR bM eR eM row b out = ok (true, out'))
    (hencs : TcpProtoSpec.Encodes (rowNet row.ends.network) seg (tcpOcts out'.val))
    (hpost : SentPost lwB row row' b now end1)
    (hsyn : seg.header.flags.syn = b.plan.flags.val.testBit 1)
    (hisSyn : seg.isSyn = true) (hack : seg.header.flags.ack = true) :
    seg.header.window.toNat ≤
      row'.incarnation.recv.edge.val - row.incarnation.recv.next.val := by
  have hbuf : ∃ st, bR.as_ref row.send_buffer.storage = ok st :=
    ⟨_, lwB.as_ref row.send_buffer.storage⟩
  obtain ⟨-, -, -, hack_bit, hwin, -⟩ :=
    write_ports_rst_and_data bR bM eR eM row b len out out' seg ready hspan hbuf hwr hencs
  have hbit1 : b.plan.flags.val.testBit 1 = true := by
    rw [← hsyn]; exact hisSyn
  have hbit4 : b.plan.flags.val.testBit 4 = true := by
    rw [← hack_bit]; exact hack
  have hsyn1 : ((b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) ≠ 0#u8 := by
    intro h
    have h2 := TcpLayerTopTimersRowEmitInputs.and_syn_ne_of_testBit b.plan.flags hbit1
    rw [(syn_fin_syn_eq _).mp h] at h2
    exact absurd h2 (by decide)
  have hedge := (hpost.ack_set (and_ack_ne_zero_of_bit4 hbit4)).2.2.2.2.2.2.2.2.2.2 hsyn1
  have hwv : seg.header.window.toNat = b.window.val := by
    rw [hwin, TcpSegmentRfc.u16_toNat]
  rw [hwv, hedge]
  have hB := le_max_right row.incarnation.recv.edge.val
    (row.incarnation.recv.next.val + b.window.val)
  omega

/-- `RowMatchesInc.rcv_sync`'s window bound at a row emit, SYN or not. -/
theorem emit_win_le {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {b : output.Built} {len : Usize} {now end1 : U64} {out out' : Slice U8}
    {seg : TcpProtoSpec.Segment}
    (ready : PreparedRowReady bR bM eR eM row b len)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row b.plan)
    (hwr : output.Conn.write bR bM eR eM row b out = ok (true, out'))
    (hencs : TcpProtoSpec.Encodes (rowNet row.ends.network) seg (tcpOcts out'.val))
    (hpost : SentPost lwB row row' b now end1)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hsyn : seg.header.flags.syn = b.plan.flags.val.testBit 1) :
    seg.header.flags.ack = true →
    (if seg.isSyn then seg.header.window.toNat
     else seg.header.window.toNat * 2 ^ rcvShiftNow inc.agreed inc.proto) ≤
      row'.incarnation.recv.edge.val - row.incarnation.recv.next.val := by
  intro hack
  cases hs : seg.isSyn with
  | true =>
    simp only [↓reduceIte]
    exact emit_win_le_syn ready hspan hwr hencs hpost hsyn hs hack
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact emit_win_le_nonSyn ready hspan hwr hencs hpost hrm0 hsyn hs hack

/-- A row emit makes no new crossing (RFC 7323 section 3.2: crossing SYNs need our initial
<SYN> and the peer's, processed): outside SYN-SENT every plan carries ACK
(`PlanFlagFacts.ack_unless_synSent`), so the segment is no initial <SYN>; in SYN-SENT the peer's
SYN is not processed (`peerSyn_none_of_synSent`), and a sent segment adds none. -/
theorem emit_crossingSyns_of_snoc {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {pl : output.Plan} {tx : Tx}
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hff : PlanFlagFacts row pl)
    (hack_iff : tx.seg.header.flags.ack = true ↔ (pl.flags &&& arrive.ACK) ≠ 0#u8) :
    crossingSyns (inc.proto ++ [.sent tx]) = true → crossingSyns inc.proto = true := by
  intro h
  by_cases hss : row.incarnation.state = .SynSent
  · exfalso
    have hsome := peerSyn_isSome_of_crossingSyns h
    have hnone := TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent hss hrm0
    have heq : peerSyn (inc.proto ++ [.sent tx]) = peerSyn inc.proto := by
      unfold peerSyn; rw [TcpLayerTopTimersSendRfc.rxs_snoc_sent]
    rw [heq, hnone] at hsome
    simp at hsome
  · have hack : tx.seg.header.flags.ack = true :=
      hack_iff.mpr (and_ack_ne_zero_of_bit4 (hff.ack_unless_synSent hss))
    have hinit : tx.seg.isInitialSyn = false := by
      show (tx.seg.header.flags.syn && !tx.seg.header.flags.ack) = false
      rw [hack]; simp
    have hx : (if tx.seg.isSyn then [tx.seg] else []).any (·.isInitialSyn) = false := by
      split <;> simp [hinit]
    unfold crossingSyns at h ⊢
    rw [TcpLayerTopTimersSendRfc.rxs_snoc_sent, TcpLayerTopTimersSendRfc.ourSyns_snoc_sent,
      List.any_append] at h
    simp only [hx, Bool.or_false] at h
    exact h

/-- `state_sync` after `Layer.emit` (`state_sync_after_emit`), its premises from the prepared
plan: the FIN bit moves the state as `SentPost.state_eq` says; a FIN-bearing plan has no SYN,
starts at or past SND.UNA and ends within `hend_span` of it (`FinOk`, `SentCursor`), was
called for (`FinOk`), is not planned in SYN-SENT (`synSent_only`), TIME-WAIT
(`occupied_not_time_wait`) or FIN-WAIT-2 (our FIN is acknowledged there, `hfw2`, and a FIN
goes again only at its own position or past SND.NXT, `fin_sent_at_ge`); the peer's FIN is not
taken in SYN-RECEIVED (`synRecv_recv_fin_false`), ESTABLISHED (`est_recv_fin`) or FIN-WAIT-1,
and is in CLOSE-WAIT (`RecvFinState`). -/
theorem emit_touched_state_sync {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
    {at_ : Usize} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {tx : Tx} {more : SendMore} {end1 : U64}
    (hRows : RowsInv mem laws config key s' cs l)
    (hslot : SlotSome mem s' at_ row)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len)
    (hfinOk : TcpLayerSegmentFin.FinOk row s'.built.plan)
    (hcur : SentCursor row s'.built.plan row' end1)
    (hpost : SentPost (bufLaw laws) row row' s'.built s'.clock end1)
    (hff : PlanFlagFacts row s'.built.plan)
    (hrm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hloc : tx.loc = emitSendLocal inc.agreed inc.proto row s'.built.plan.seq tx.seg)
    (hno_rst : tx.seg.header.flags.rst = false)
    (hseq : tx.seg.header.seq = UInt32.ofNat s'.built.plan.seq.val)
    (hdlen : tx.seg.data.length = s'.built.plan.text.val)
    (hsyn_bit : tx.seg.header.flags.syn = s'.built.plan.flags.val.testBit 1)
    (hfin_bit : tx.seg.header.flags.fin = s'.built.plan.flags.val.testBit 0)
    (hbit0_iff : s'.built.plan.flags.val.testBit 0 =
      (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8))
    (hend_span : end1.val - row.incarnation.send.una.val ≤ 1073741826)
    (htr0 : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key
      (rowNet row.ends.network) 0 tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened)
    (f_iss_una : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (f_una_nxt : row.incarnation.send.una.val ≤ row.incarnation.send.next.val)
    (f_nxt_max : row.incarnation.send.next.val ≤ row.incarnation.send.max.val)
    (hfin_cur2 : tx.seg.header.flags.fin = true →
      row.incarnation.send.iss.val < row.incarnation.send.una.val ∨
      (s'.built.plan.text.val = 0 ∧ row.send_buffer.len.val = 0 ∧
        textStart row ≤ s'.built.plan.seq.val ∧
        s'.built.plan.seq.val ≤ row.incarnation.send.max.val))
    (hfw2 : row.state = .FinWait2 → ∃ at' : U64, row.send.fin = .Sent at' ∧ at'.val < row.send.una.val)
    (hrfs : TcpLayerTopRowReads.RecvFinState row) :
    Fld.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ row) row'
      (Inc.appendOwn inc [.entry (.sent tx more)]) .state_sync := by
  dsimp only [Fld.holds]
  have hft : HasFourTuple row.state := ready.live
  have hts_def : textStart row = max row.incarnation.send.una.val (row.incarnation.send.iss.val + 1) := rfl
  have hfin_iss : tx.seg.header.flags.fin = true → row.send.iss.val < row.send.max.val := by
    intro hf
    change row.incarnation.send.iss.val < row.incarnation.send.max.val
    rcases hfin_cur2 hf with h | ⟨_, _, h, h'⟩ <;> omega
  have hEvs := htr0.events_ok
  have hsr_rfin : row.state = .SynReceived → row.recv.fin = false := fun h =>
    TcpLayerTopRowPeerFinSynAcked.synRecv_recv_fin_false (bufLaw laws) (runsLaw laws) hEvs hrm0 h
      (by rw [hrm0.phase_eq]; simp [rowPhase, h])
  refine TcpLayerTopTimersRowEmitActive.state_sync_after_emit (pl := s'.built.plan) hft hrm0 hno_rst
    (emitSendLocal_receiveState_snoc inc.agreed inc.proto row s'.built.plan.seq tx hloc)
    hseq hdlen ?_ ?_ hfin_iss ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hpost.state_eq, hfin_bit, hbit0_iff]
    first
      | done
      | (cases row.incarnation.state <;> rfl)
  · intro hf
    rw [hfin_bit] at hf
    rw [hsyn_bit]
    exact (hfinOk hf).2.1
  · intro hf
    rw [hfin_bit] at hf
    exact (hfinOk hf).2.2.1
  · intro hf
    rw [hfin_bit] at hf
    have h1 := (hfinOk hf).2.2.1
    have hev := hcur.end_val
    show s'.built.plan.seq.val + s'.built.plan.text.val - row.incarnation.send.una.val < 2147483648
    split_ifs at hev <;> omega
  · intro _ hof
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hof
    exact TcpProtoSpec.SendStream.iss_isSome_of_ourFinSeq hEvs hf
  · intro hf
    rw [hfin_bit] at hf
    refine ⟨fun htw => ?_, fun hfw => ?_⟩
    · have hne : (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 := by
        intro h0
        have hv : ((0#u8 : U8) &&& arrive.FIN) = 0#u8 := by
          apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp
        rw [hbit0_iff, h0, hv] at hf
        simp at hf
      exact ready.occupied_not_time_wait (Or.inr hne) htw
    · obtain ⟨at0, hsent0, hlt0⟩ := hfw2 hfw
      have h1 := (hfinOk hf).2.2.1
      change at0.val < row.incarnation.send.una.val at hlt0
      rcases hff.fin_sent_at_ge hf at0 hsent0 with h | h <;> omega
  · intro hfin hss
    rw [hfin_bit, (hff.synSent_only hss).2.1] at hfin
    cases hfin
  · intro hf
    rw [hfin_bit] at hf
    exact (hfinOk hf).1
  · intro _
    refine ⟨fun h => ?_, hrfs.1⟩
    rcases h with h | h | h
    · exact hsr_rfin h
    · exact hRows.est_recv_fin at_ row hslot h
    · exact hrfs.2 h

/-- `sent_before` and `written_eq` after `Layer.emit` (`sent_before_after_emit`,
`written_eq_after_emit`), their premises from the prepared plan: a FIN-bearing segment ends at
or past the queue end (`FinOk`; at SND.UNA = ISS nothing is queued and the FIN is past ISS,
`hfin_cur2`); text is planned only once our SYN is acknowledged (`htext_acked`), inside the
buffer (`PlanTextSpan`) and within `hend_span` of SND.UNA; a SYN carries no text and goes at
ISS (`PlanFlagFacts.syn_at_iss`). -/
theorem emit_touched_stream {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {built : output.Built} {len : Usize} {tx : Tx} {more : SendMore} {end1 : U64}
    (ready : PreparedRowReady bR bM eR eM row built len)
    (hfinOk : TcpLayerSegmentFin.FinOk row built.plan)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row built.plan)
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row built.plan row' end1)
    (hff : PlanFlagFacts row built.plan)
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hno_rst : tx.seg.header.flags.rst = false)
    (hseq : tx.seg.header.seq = UInt32.ofNat built.plan.seq.val)
    (hdlen : tx.seg.data.length = built.plan.text.val)
    (hsyn_bit : tx.seg.header.flags.syn = built.plan.flags.val.testBit 1)
    (hfin_bit : tx.seg.header.flags.fin = built.plan.flags.val.testBit 0)
    (hbit0_iff : built.plan.flags.val.testBit 0 =
      (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8))
    (hbit1_iff : built.plan.flags.val.testBit 1 =
      (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8))
    (hend_span : end1.val - row.incarnation.send.una.val ≤ 1073741826)
    (f_iss_una : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (f_max_span : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826)
    (htext_acked : 0 < built.plan.text.val →
      row.incarnation.send.iss.val < row.incarnation.send.una.val)
    (hfin_cur2 : tx.seg.header.flags.fin = true →
      row.incarnation.send.iss.val < row.incarnation.send.una.val ∨
      (built.plan.text.val = 0 ∧ row.send_buffer.len.val = 0 ∧
        textStart row ≤ built.plan.seq.val ∧
        built.plan.seq.val ≤ row.incarnation.send.max.val)) :
    Fld.holds lwB lwE l' nm row' (Inc.appendOwn inc [.entry (.sent tx more)]) .sent_before ∧
    Fld.holds lwB lwE l' nm row' (Inc.appendOwn inc [.entry (.sent tx more)]) .written_eq := by
  have hseq_max : built.plan.seq.val ≤ row.incarnation.send.max.val := ready.plan_facts.seq_le_max
  have hts_def : textStart row = max row.incarnation.send.una.val (row.incarnation.send.iss.val + 1) := rfl
  have hsyn_no_text : tx.seg.header.flags.syn = true → built.plan.text = 0#u64 := fun h =>
    (hff.syn_at_iss (hsyn_bit.symm.trans h)).2.1
  have hnsyn_mask : tx.seg.header.flags.syn = false →
      (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false := by
    intro h; rw [← hbit1_iff, ← hsyn_bit]; exact h
  have hsyn_seq : (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true →
      built.plan.seq = row.send.iss := fun h =>
    (hff.syn_at_iss (hbit1_iff.trans h)).1
  have hfin_end : (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
      textStart row + row.send_buffer.len.val ≤ built.plan.seq.val + built.plan.text.val := by
    intro h
    have hb : built.plan.flags.val.testBit 0 = true := hbit0_iff.trans h
    have h1 := (hfinOk hb).2.2.2.1
    rcases hfin_cur2 (hfin_bit.trans hb) with h2 | ⟨_, h3, h4, _⟩ <;> omega
  have hfin_all_sent : (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
      built.plan.text.val = 0 → textStart row + row.send_buffer.len.val ≤ row.send.max.val := by
    intro h ht0
    have hb : built.plan.flags.val.testBit 0 = true := hbit0_iff.trans h
    have h1 := (hfinOk hb).2.2.2.1
    change textStart row + row.send_buffer.len.val ≤ row.incarnation.send.max.val
    rcases hfin_cur2 (hfin_bit.trans hb) with h2 | ⟨_, h3, h4, _⟩ <;> omega
  have htext_ge_ts : 0 < built.plan.text.val → textStart row ≤ built.plan.seq.val := by
    intro hpos
    have h1 := (hspan hpos).1
    have h2 := htext_acked hpos
    omega
  have htext_in_buf : 0 < built.plan.text.val →
      built.plan.seq.val + built.plan.text.val ≤ textStart row + row.send_buffer.len.val := by
    intro hpos
    have h1 := (hspan hpos).2.1
    have h2 := htext_acked hpos
    omega
  have hend_ge : built.plan.seq.val + built.plan.text.val ≤ end1.val := by
    have hev := hcur.end_val
    split_ifs at hev <;> omega
  have hmax'_span : row'.send.max.val - row.send.una.val < 2147483648 := by
    change row'.incarnation.send.max.val - row.incarnation.send.una.val < 2147483648
    rw [hcur.max_val]
    omega
  refine ⟨?_, ?_⟩
  · dsimp only [Fld.holds]
    exact TcpLayerTopTimersRowEmitActive.sent_before_after_emit hft hrm0 hcore hcur hno_rst hseq hdlen
      hsyn_no_text hnsyn_mask hsyn_seq hfin_end hfin_all_sent htext_ge_ts (fun _ => hseq_max)
      (fun _ _ _ => hseq_max) hmax'_span (le_max_left _ _)
  · dsimp only [Fld.holds]
    exact TcpLayerTopTimersRowEmitActive.written_eq_after_emit hft hrm0 hcore hcur hno_rst hseq hdlen
      hsyn_no_text hnsyn_mask hsyn_seq hfin_end htext_ge_ts (fun _ => hseq_max) htext_in_buf
      (fun _ => by change _ ≤ row.incarnation.send.una.val + 2147483648; omega)
      (fun _ _ _ => hseq_max) hfin_all_sent
      (by change row.incarnation.send.max.val - row.incarnation.send.una.val < 2147483648; omega)

/-- The segment's length is the plan's sequence extent (`SentCursor.end_val`). -/
private theorem segLen_eq_end {B E : Type} {c c1 : conn.Conn B E} {pl : output.Plan} {e : U64}
    {seg : TcpProtoSpec.Segment} (hcur : SentCursor c pl c1 e)
    (hdlen : seg.data.length = pl.text.val)
    (hsyn_bit : seg.header.flags.syn = pl.flags.val.testBit 1)
    (hfin_bit : seg.header.flags.fin = pl.flags.val.testBit 0) :
    seg.segLen = e.val - pl.seq.val := by
  unfold Segment.segLen
  rw [hdlen, hsyn_bit, hfin_bit, hcur.end_val]
  have hs_iff : pl.flags.val.testBit 1 = (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) := by
    cases hb : pl.flags.val.testBit 1
    · symm; apply Bool.eq_false_iff.mpr; intro hne
      apply bne_iff_ne.mp hne; apply (syn_fin_syn_eq _).mpr
      apply UScalar.eq_of_val_eq; rw [UScalar.val_and]
      have : arrive.SYN.val = 2 ^ 1 := by unfold arrive.SYN; decide
      rw [this, Nat.and_two_pow, hb]; rfl
    · symm; apply bne_iff_ne.mpr; intro h0
      have hs0 := (syn_fin_syn_eq _).mp h0
      have hv := congrArg UScalar.val hs0; rw [UScalar.val_and] at hv
      have : arrive.SYN.val = 2 ^ 1 := by unfold arrive.SYN; decide
      rw [this, Nat.and_two_pow, hb] at hv; simp at hv
  have hf_iff : pl.flags.val.testBit 0 = (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) := by
    cases hb : pl.flags.val.testBit 0
    · symm; apply Bool.eq_false_iff.mpr; intro hne
      apply bne_iff_ne.mp hne; apply (syn_fin_fin_eq _).mpr
      apply UScalar.eq_of_val_eq; rw [UScalar.val_and]
      have : arrive.FIN.val = 2 ^ 0 := by unfold arrive.FIN; decide
      rw [this, Nat.and_two_pow, hb]; rfl
    · symm; apply bne_iff_ne.mpr; intro h0
      have hf0 := (syn_fin_fin_eq _).mp h0
      have hv := congrArg UScalar.val hf0; rw [UScalar.val_and] at hv
      have : arrive.FIN.val = 2 ^ 0 := by unfold arrive.FIN; decide
      rw [this, Nat.and_two_pow, hb] at hv; simp at hv
  rw [hs_iff, hf_iff]; omega

/-- A segment at `s` that occupies the position `u ≤ s`, within half the sequence space,
starts at `u`. -/
private theorem occupies_start {seg : TcpProtoSpec.Segment} {s u : Nat}
    (hocc : occupies seg (UInt32.ofNat u) = true)
    (hseq : seg.header.seq = UInt32.ofNat s) (hle : u ≤ s)
    (hspan : s - u + seg.segLen ≤ 2147483648) : s = u ∧ 0 < seg.segLen := by
  unfold occupies at hocc
  rw [TcpLayerAcceptable.inRange32_eq, hseq] at hocc
  have h := of_decide_eq_true hocc
  simp only [UInt32.toNat_ofNat'] at h
  have hm : s % 4294967296 = (u + (s - u)) % 4294967296 := by congr 1; omega
  constructor <;> omega

/-- The position a segment starts at is occupied when the segment has length. -/
private theorem occupies_own_start {seg : TcpProtoSpec.Segment} {s : Nat}
    (hseq : seg.header.seq = UInt32.ofNat s) (hpos : 0 < seg.segLen) :
    occupies seg (UInt32.ofNat s) = true := by
  unfold occupies
  rw [TcpLayerAcceptable.inRange32_eq, hseq]
  simp only [UInt32.toNat_ofNat', decide_eq_true_eq]
  omega

private theorem u64_le (x : U64) : x.val ≤ 2 ^ 64 - 1 := by
  have h64 : x.val < 2 ^ 64 := by simpa [UScalarTy.numBits] using x.hBounds
  omega

private theorem ofNat_ne_sub_one (m : Nat) :
    (UInt32.ofNat m == UInt32.ofNat m - 1) = false := by
  apply beq_eq_false_iff_ne.mpr
  intro h
  have h2 := congrArg UInt32.toNat h
  rw [UInt32.toNat_sub] at h2
  simp only [UInt32.toNat_ofNat'] at h2
  have : (1 : UInt32).toNat = 1 := rfl
  rw [this] at h2
  omega

/-- Crossing SYNs stay crossing when a segment is sent. -/
theorem emit_crossing_false_of_snoc {p : List Event} {tx : Tx}
    (h : crossingSyns (p ++ [.sent tx]) = false) : crossingSyns p = false := by
  unfold crossingSyns at h ⊢
  rw [TcpLayerTopTimersSendRfc.rxs_snoc_sent, TcpLayerTopTimersSendRfc.ourSyns_snoc_sent,
    List.any_append] at h
  cases h1 : (ourSyns p).any (fun s => s.isInitialSyn) <;>
    cases h2 : (rxs p).any (fun r => r.seg.isInitialSyn && r.d.action == .process) <;>
    simp [h1, h2] at h ⊢

/-- A planned SYN carries ACK exactly outside SYN-SENT (`PlanFlagFacts.syn_flags`). -/
theorem emit_syn_ack_iff {B E : Type} {row : conn.Conn B E} {pl : output.Plan} {tx : Tx}
    (hff : PlanFlagFacts row pl)
    (hsyn_bit : tx.seg.header.flags.syn = pl.flags.val.testBit 1)
    (hack_iff : tx.seg.header.flags.ack = true ↔ (pl.flags &&& arrive.ACK) ≠ 0#u8)
    (hsyn : tx.seg.isSyn = true) :
    tx.seg.header.flags.ack = true ↔ row.state ≠ .SynSent := by
  have hbit : pl.flags.val.testBit 1 = true := hsyn_bit.symm.trans hsyn
  have hmask : ∀ fl : U8, (fl &&& arrive.ACK) ≠ 0#u8 ↔ fl.val.testBit 4 = true := by
    intro fl
    have masked : (fl &&& arrive.ACK).val = if fl.val.testBit 4 then 16 else 0 := by
      rw [UScalar.val_and, show arrive.ACK.val = 2 ^ 4 by unfold arrive.ACK; decide, Nat.and_two_pow]
      cases fl.val.testBit 4 <;> rfl
    constructor
    · intro nonzero
      cases bit : fl.val.testBit 4
      · exfalso
        apply nonzero
        apply UScalar.eq_of_val_eq
        rw [masked, bit]; rfl
      · rfl
    · intro bit zero
      have value := congrArg UScalar.val zero
      rw [masked, bit] at value
      exact (by decide : (16 : Nat) ≠ 0) value
  rw [hack_iff, hff.syn_flags hbit, hmask]
  change _ ↔ row.incarnation.state ≠ .SynSent
  cases row.incarnation.state <;> simp
  all_goals first
    | (unfold arrive.SYN; decide)
    | (unfold arrive.SYN arrive.ACK; decide)

/-- A SYN planned outside SYN-SENT goes before our SYN is acknowledged
(`PlanFlagFacts.syn_only_at_unacked`, ISS <= SND.UNA <= SND.NXT). -/
theorem emit_syn_una_iss {B E : Type} {row : conn.Conn B E} {pl : output.Plan} {tx : Tx}
    (hff : PlanFlagFacts row pl)
    (hsyn_bit : tx.seg.header.flags.syn = pl.flags.val.testBit 1)
    (hsyn : tx.seg.isSyn = true) (hnss : row.state ≠ .SynSent)
    (hiu : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (hun : row.incarnation.send.una.val ≤ row.incarnation.send.next.val) :
    row.send.una = row.send.iss := by
  have hbit : pl.flags.val.testBit 1 = true := hsyn_bit.symm.trans hsyn
  rcases hff.syn_only_at_unacked hbit with h | h
  · exact absurd h hnss
  · have hv := congrArg UScalar.val h
    apply UScalar.eq_of_val_eq
    show row.incarnation.send.una.val = row.incarnation.send.iss.val
    omega

/-- `RowMatchesInc.ts_sync` across `Layer.emit`, for any events appended to the
calls log: `ts_sync_after_emit` fed from the sent row (`SentPost.ts_sent`), the
held-below byte room (`HeldBelow`) and the SYN-SENT stamps (`hstamps_ss`). -/
theorem ts_sync_of_emit {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {nm : Nat}
    {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {tx : Tx} {more : SendMore} {end1 : U64} (l2 : List (CallsEv Msg))
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len)
    (hnow : row.now = s'.clock)
    (hcore : SentCorePreserved row row')
    (hpost : SentPost (bufLaw laws) row row' s'.built s'.clock end1)
    (hrm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc)
    (hxt : tx.t = s'.clock.val)
    (hno_rst : tx.seg.header.flags.rst = false)
    (hdlen : tx.seg.data.length = s'.built.plan.text.val)
    (hack_iff : tx.seg.header.flags.ack = true ↔ (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8)
    (hack_val : tx.seg.header.flags.ack = true → tx.seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val)
    (hheld : HeldBelow mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s'.built.plan)
    (hstamps_ss : row.state = .SynSent → row.agreed.stamps = .Off) :
    Fld.holds (bufLaw laws) (runsLaw laws) l2 nm row'
      (Inc.appendOwn inc [.entry (.sent tx more)]) .ts_sync := by
  have hft : HasFourTuple row.state := ready.live
  dsimp only [Fld.holds]
  intro hft2 hst2
  have hst0 : row.incarnation.agreed.stamps = conn.Stamps.On := by
    have h := hst2
    change row'.incarnation.agreed.stamps = .On at h
    rw [hcore.agreed_eq] at h; exact h
  obtain ⟨hsome0, htb0, _, _, _, _, htc0⟩ := hrm0.ts_sync hft hst0
  have hnss : row.state ≠ .SynSent := fun hss => by
    have h := hstamps_ss hss
    change row.incarnation.agreed.stamps = .Off at h
    rw [hst0] at h; cases h
  obtain ⟨tc, htc⟩ := Option.isSome_iff_exists.mp (hsome0 hnss)
  have hspan0 := (htc0 tc htc).2.2.2.2.2
  have hroom := hheld.2.2.2.1 (ready.cold_tx_sound (by simp [coldTx, hst0])) hst0
  obtain ⟨hon, hoff⟩ := hpost.ts_sent
  have hnow' : row.now = s'.clock := hnow
  refine TcpLayerTopTimersRowEmitActive.ts_sync_after_emit hft hrm0 hcore hno_rst
    (by rw [hxt, hnow']) ?_ ?_ ?_ ?_ hft2 hst2
  · intro ha
    exact ⟨hack_val ha, (hpost.ack_set (hack_iff.mp ha)).2.1⟩
  · intro ha
    have hflag : (s'.built.plan.flags &&& arrive.ACK) = 0#u8 := by
      by_contra hne; rw [hack_iff.mpr hne] at ha; cases ha
    exact (hpost.ack_clear hflag).2.1
  · by_cases ha : (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8
    · obtain ⟨_, hlas, _, _, _, _, h1g, _⟩ := hpost.ack_set ha
      show row'.incarnation.recv.edge.val - row'.incarnation.last_ack_sent.val ≤ 1073741824
      rw [hlas]; exact h1g
    · obtain ⟨_, hlas, _, _, hedge⟩ := hpost.ack_clear (Classical.not_not.mp ha)
      show row'.incarnation.recv.edge.val - row'.incarnation.last_ack_sent.val ≤ 1073741824
      rw [hlas, hedge]; exact hspan0
  · intro _
    show row'.incarnation.send_cold.ts_bytes.val < 2147483648 ∧
      (0 < tx.seg.data.length →
        (row.incarnation.send_cold.ts_bytes_at.val < row.now.val →
          row'.incarnation.send_cold.ts_bytes_at = row.now ∧
          tx.seg.data.length ≤ row'.incarnation.send_cold.ts_bytes.val) ∧
        (row.now.val ≤ row.incarnation.send_cold.ts_bytes_at.val →
          row'.incarnation.send_cold.ts_bytes_at = row.incarnation.send_cold.ts_bytes_at ∧
          row.incarnation.send_cold.ts_bytes.val + tx.seg.data.length ≤
            row'.incarnation.send_cold.ts_bytes.val)) ∧
      (tx.seg.data.length = 0 →
        row'.incarnation.send_cold.ts_bytes = row.incarnation.send_cold.ts_bytes ∧
        row'.incarnation.send_cold.ts_bytes_at = row.incarnation.send_cold.ts_bytes_at)
    rw [hdlen, hnow']
    have htb0' : row.incarnation.send_cold.ts_bytes.val < 2147483648 := htb0
    by_cases hp : 0 < s'.built.plan.text.val
    · obtain ⟨hlt, hge⟩ := hon hst0 hp
      have hr := hroom hp
      rw [hnow'] at hr
      have hcast : (UScalar.cast UScalarTy.U32 s'.built.plan.text).val = s'.built.plan.text.val := by
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by split_ifs at hr <;> simp [UScalarTy.numBits] <;> omega)
      by_cases hat : row.incarnation.send_cold.ts_bytes_at.val < s'.clock.val
      · obtain ⟨ha', hb'⟩ := hlt hat
        simp only [hat, ↓reduceIte] at hr
        refine ⟨by rw [hb', hcast]; omega, fun _ => ⟨fun _ => ⟨ha', by rw [hb', hcast]⟩,
          fun hle => absurd hat (by omega)⟩, fun h0 => absurd hp (by omega)⟩
      · obtain ⟨ha', hb'⟩ := hge (by omega)
        simp only [hat, ↓reduceIte] at hr
        have hsat : (core.num.U32.saturating_add row.incarnation.send_cold.ts_bytes
            (UScalar.cast UScalarTy.U32 s'.built.plan.text)).val =
            row.incarnation.send_cold.ts_bytes.val + s'.built.plan.text.val := by
          rw [core.num.U32.saturating_add_val_eq, hcast]
          have hm : UScalar.max UScalarTy.U32 = 4294967295 := by rw [UScalar.max_def]; simp [UScalarTy.numBits]
          rw [hm]
          omega
        refine ⟨by rw [hb', hsat]; omega, fun _ => ⟨fun h => absurd h hat, fun _ => ⟨ha', by rw [hb', hsat]⟩⟩,
          fun h0 => absurd hp (by omega)⟩
    · have h0 : s'.built.plan.text = 0#u64 := UScalar.eq_of_val_eq (by
        have : (0#u64).val = 0 := rfl
        rw [this]; omega)
      obtain ⟨hb', ha'⟩ := hoff (Or.inr h0)
      exact ⟨by rw [hb']; exact htb0', fun h => absurd h hp, fun _ => ⟨hb', ha'⟩⟩

/-- `probe_at_sync` after one `sent`: the recorded probe is kept, or set at SND.UNA by a
one-octet non-SYN, non-FIN send into a zero window with nothing else outstanding. -/
private theorem probeAtSync_after_emit {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {tx : Tx} {end1 : U64}
    (hRows : RowsInv mem laws config key s' cs l)
    (hslot : SlotSome mem s' at_ row)
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row s'.built.plan row' end1)
    (hpost : SentPost (bufLaw laws) row row' s'.built s'.clock end1)
    (hrm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hft : HasFourTuple row.state) (hnl' : row'.state ≠ .Listen)
    (hseq : tx.seg.header.seq = UInt32.ofNat s'.built.plan.seq.val)
    (hdlen : tx.seg.data.length = s'.built.plan.text.val)
    (hsyn_bit : tx.seg.header.flags.syn = s'.built.plan.flags.val.testBit 1)
    (hfin_bit : tx.seg.header.flags.fin = s'.built.plan.flags.val.testBit 0)
    (htext_acked : 0 < s'.built.plan.text.val →
      row.incarnation.send.iss.val < row.incarnation.send.una.val) :
    ProbeAtSync row' inc.agreed (inc.proto ++ [.sent tx]) := by
  by_cases htw : row.state = .TimeWait
  · have htw' : row'.state = .TimeWait := by
      rcases hcore.state_step with e | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
      · exact e.trans htw
      all_goals (exfalso; change row.state = _ at e; rw [htw] at e; cases e)
    exact fun _ hne => absurd htw' hne
  have hpre : row'.state = .SynSent ∨ row'.state = .SynReceived →
      row.state = .SynSent ∨ row.state = .SynReceived := by
    intro e
    rcases hcore.state_step with e' | ⟨_, e'⟩ | ⟨_, e'⟩ | ⟨_, e'⟩
    · change row'.state = row.state at e'
      rw [← e']; exact e
    all_goals (exfalso; change row'.state = _ at e'; rcases e with e | e <;> rw [e] at e' <;> cases e')
  have hmax : row.send.max.val ≤ row'.send.max.val := by
    have := hcur.max_val
    show row.incarnation.send.max.val ≤ row'.incarnation.send.max.val
    omega
  rcases hpost.probe_at_sent with hkeep | ⟨hw, hs, hpm, hsq, htx, hfn, hset⟩
  · exact TcpLayerTopFrame.probeAt_same hrm0.probe_at_sync hft htw hkeep hcur.una hmax hnl' hpre
      (fun h => probeLatched_snoc_sent _ _ _ h)
  · have htext : 0 < s'.built.plan.text.val := by rw [htx]; decide
    have hsa : row.incarnation.send.iss.val < row.incarnation.send.una.val := htext_acked htext
    have hnot : ¬ (row.state = .SynSent ∨ row.state = .SynReceived) := fun h => by
      have e := (hRows.syn_una_iss_sync at_ row hslot hft).1 h
      have e' := congrArg UScalar.val e
      change row.incarnation.send.una.val = row.incarnation.send.iss.val at e'
      omega
    have hpmv := congrArg UScalar.val hpm
    have hlt : row.send.iss.val < row.send.max.val := by
      show row.incarnation.send.iss.val < row.incarnation.send.max.val; omega
    obtain ⟨_, huna_eq, hnxt_eq, hsyn, _, hwnd, _⟩ := hrm0.snd_sync hft hlt
    have hsa' : (sndState inc.agreed inc.proto).synAcked = true := by
      rw [hsyn]; exact decide_eq_true hsa
    have hz : adoptedZero inc.agreed inc.proto = true := by
      have hsome := TcpLayerTopTimersRtoRfc.sndState_wnd_isSome_of_synAcked _ _ hsa'
      unfold adoptedZero effectiveWindow
      cases hw_eq : (sndState inc.agreed inc.proto).wnd with
      | none => rw [hw_eq] at hsome; cases hsome
      | some w =>
        obtain ⟨_, _, heff⟩ := hwnd htw w.1 w.2.1 w.2.2 hw_eq
        have h0 : row.send.window.val = 0 := by
          show row.incarnation.send.window.val = 0; rw [hw]; rfl
        simp [heff, h0, hw_eq]
    have hsynF : tx.seg.header.flags.syn = false := by
      rw [hsyn_bit]
      have hs2 : arrive.SYN.val = 2 := by unfold arrive.SYN; rfl
      have h := congrArg UScalar.val hs
      rw [UScalar.val_and, hs2] at h
      have hh := Nat.and_two_pow s'.built.plan.flags.val 1
      rw [show (2 : Nat) ^ 1 = 2 from rfl] at hh
      cases hb : s'.built.plan.flags.val.testBit 1 <;> simp_all
    have hfinF : tx.seg.header.flags.fin = false := by
      rw [hfin_bit]
      have hs1 : arrive.FIN.val = 1 := by unfold arrive.FIN; rfl
      have h := congrArg UScalar.val hfn
      rw [UScalar.val_and, hs1] at h
      have hh := Nat.and_two_pow s'.built.plan.flags.val 0
      rw [show (2 : Nat) ^ 0 = 1 from rfl] at hh
      cases hb : s'.built.plan.flags.val.testBit 0 <;> simp_all
    have hlatch : probeLatched inc.agreed (inc.proto ++ [.sent tx]) = true := by
      apply probeLatched_snoc_probe _ _ _ hz hsa'
      · rw [hnxt_eq, huna_eq]; exact congrArg (fun v : U64 => UInt32.ofNat v.val) hpm
      · unfold Segment.firstDataSeq
        rw [hsynF, hseq, huna_eq, hsq]
        exact congrArg (fun v : U64 => UInt32.ofNat v.val) hpm
      · rw [hdlen, htx]; rfl
      · unfold Segment.segLen
        rw [hsynF, hfinF, hdlen, htx]; rfl
    have hev := hcur.end_val
    have hmv := hcur.max_val
    have huv := congrArg UScalar.val hcur.una
    have hsetv := congrArg UScalar.val hset
    have hsqv := congrArg UScalar.val hsq
    have htxv := congrArg UScalar.val htx
    refine TcpLayerTopFrame.probeAt_holds (fun _ _ => Or.inr ⟨⟨fun e => hnot (hpre (Or.inl e)),
      fun e => hnot (hpre (Or.inr e))⟩, ?_, fun _ => ⟨?_, hlatch⟩⟩) (fun hl => absurd hl hnl')
    · show row'.incarnation.retrans.probe_at.val ≤ row'.incarnation.send.una.val
      omega
    · show row'.incarnation.send.una.val < row'.incarnation.send.max.val
      have h1 : (1#u64 : U64).val = 1 := rfl
      omega

/-- **Full `RowMatchesInc` frame producer across `Layer.emit`** via
`TcpLayerTopFrame.rowMatchesInc_frame` (ZERO 61-field constructors): discharges 45 of the 62
fields unconditionally (including `rcv_sync`, `rto_sync`, `last_send_rto`, `agreed_sync`,
`fin_called_iff`, `fin_in_closing`, `fin_sent_iff`, `send_buf_bytes`, `syn_unacked_no_text`,
`syn_ack_peer_sync`, `ecn_setup_syn_ack`, `urgent_sync`, `rx_*`, `recv_*`, `kept_fin_backed`,
`ack_timer_unacked`, `syn_probe_unanswered`, `tw_una_max`, `tw_retransmit_clear`,
`unsent_syn_no_syns`, `sent_le_now`, `no_owed_rst`, `syn_recv_*`, `live_sync`, `settings_*`,
`path_room`, `in_names`, `not_ended`, `not_awaiting_rst`, `not_pending_abort`,
`no_abort_call`, `no_pending_obl`). -/
theorem rowMatchesInc_after_emit_of_minimal {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {tx : Tx} {more : SendMore} {end1 : U64}
    (hRows : RowsInv mem laws config key s' cs l)
    (hslot : SlotSome mem s' at_ row)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len)
    (hfinOk : TcpLayerSegmentFin.FinOk row s'.built.plan)
    (hnow : row.now = s'.clock)
    (_hsent : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok row')
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row s'.built.plan row' end1)
    (hpost : SentPost (bufLaw laws) row row' s'.built s'.clock end1)
    (hff : PlanFlagFacts row s'.built.plan)
    (hrm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hloc : tx.loc = emitSendLocal inc.agreed inc.proto row s'.built.plan.seq tx.seg)
    (hxt : tx.t = s'.clock.val)
    (hno_rst : tx.seg.header.flags.rst = false)
    (hseq : tx.seg.header.seq = UInt32.ofNat s'.built.plan.seq.val)
    (hdlen : tx.seg.data.length = s'.built.plan.text.val)
    (hsyn_bit : tx.seg.header.flags.syn = s'.built.plan.flags.val.testBit 1)
    (hfin_bit : tx.seg.header.flags.fin = s'.built.plan.flags.val.testBit 0)
    (hack_iff : tx.seg.header.flags.ack = true ↔ (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8)
    (hack_val : tx.seg.header.flags.ack = true → tx.seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val)
    (hwin_le : tx.seg.header.flags.ack = true →
      (if tx.seg.isSyn then tx.seg.header.window.toNat
       else tx.seg.header.window.toNat * 2 ^ rcvShiftNow inc.agreed inc.proto) ≤
        row'.incarnation.recv.edge.val - row.incarnation.recv.next.val)
    (hseq_ge : row.incarnation.send.una.val ≤ s'.built.plan.seq.val ∨
      s'.built.plan.seq.val + 1 = row.incarnation.send.una.val)
    (hend_span : end1.val - row.incarnation.send.una.val ≤ 1073741826)
    (hsr_fin_buf : row.state = .SynReceived → row.send.una = row.send.iss →
      s'.built.plan.flags.val.testBit 0 = true → row.send_buffer.len = 0#usize)
    (hfin_resent_at : ∀ at0, row.incarnation.send.fin = conn.Fin.Sent at0 →
      s'.built.plan.flags.val.testBit 0 = true →
      s'.built.plan.seq.val + s'.built.plan.text.val = at0.val)
    (hearly_fin : row.recv.fin = false →
      row.recv_cold.early_fin = seq.FAR ∨ row.recv_cold.early_fin.val < row.recv.edge.val)
    (htr0 : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key
      (rowNet row.ends.network) 0 tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened)
    (ht_le : ∀ y ∈ entries inc.log, y.time ≤ tx.t)
    (hvu' : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key
      (rowNet row.ends.network) 0 inc.agreed (inc.proto ++ [.sent tx]))
    (hobl : SentEndpointObl (rowNet row.ends.network) (tcpLocalConfigOf config.receive_bytes key)
      tcpEndpointConfig inc.agreed (entries inc.log) tx more inc.start.isReopened)
    (hsyn_ack_ts : tx.seg.isSynAck = true → (ourSyns inc.proto).any (·.isInitialSyn) = false →
      ∀ syn, peerInitialSyn inc.proto = some syn →
        (!tx.seg.tsValues.isEmpty) =
          (match (txs inc.proto).find? (fun u => u.seg.isSynAck) with
           | some first => !first.seg.tsValues.isEmpty
           | none => passiveSynOffer inc.agreed (entries inc.log) inc.start.isReopened &&
               !syn.tsValues.isEmpty))
    (opened : tx.seg.isInitialSyn = true → openedActively (entries inc.log) = true)
    (hwire_ts : tx.seg.isSynAck = true →
      (!tx.seg.tsValues.isEmpty) = (match row.incarnation.agreed.stamps with
        | .On => true | .Off => false))
    (hecn : Fld.holds (bufLaw laws) (runsLaw laws)
      (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
      (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .ecn_sync)
    (hsyn_sack : tx.seg.isSyn = true → row.agreed.sack = conn.Sack.On →
      tx.seg.hasSackPermitted = true)
    (hsyn_ws : tx.seg.isSynAck = true →
      (tx.seg.wsValues.isEmpty = true ↔ row.agreed.scaling = conn.Scaling.Off))
    (hsss : Fld.holds (bufLaw laws) (runsLaw laws)
      (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
      (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .syn_sent_syns)
    (hstk : Fld.holds (bufLaw laws) (runsLaw laws)
      (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
      (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .syn_ack_ts_stamps)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row s'.built.plan)
    (htext_acked : 0 < s'.built.plan.text.val →
      row.incarnation.send.iss.val < row.incarnation.send.una.val)
    (hfin_cur2 : tx.seg.header.flags.fin = true →
      row.incarnation.send.iss.val < row.incarnation.send.una.val ∨
      (s'.built.plan.text.val = 0 ∧ row.send_buffer.len.val = 0 ∧
        textStart row ≤ s'.built.plan.seq.val ∧
        s'.built.plan.seq.val ≤ row.incarnation.send.max.val))
    (hfw2 : row.state = .FinWait2 → ∃ at' : U64, row.send.fin = .Sent at' ∧ at'.val < row.send.una.val)
    (hrfs : TcpLayerTopRowReads.RecvFinState row)
    (hheld : HeldBelow mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s'.built.plan)
    (hstamps_ss : row.state = .SynSent → row.agreed.stamps = .Off)
    (hka_urg : s'.built.plan.flags = arrive.ACK →
      s'.built.plan.seq.val < row.incarnation.send.una.val → tx.seg.header.flags.urg = false)
    (hiss_guard : TcpLayerTopRowReads.IssGuard row)
    (hfin_past : TcpLayerTopRowReads.FinPastIss row)
    (hgateRow : TcpLayerTopRowRecovery.FastGate row inc)
    (harm : row.send.una.val < row.send.max.val →
      row.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock row s'.clock ∨ row.state = .Listen)
    (hretrans : Fld.holds (bufLaw laws) (runsLaw laws)
      (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
      (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .retrans_sync)
    (hkarn : Fld.holds (bufLaw laws) (runsLaw laws)
      (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
      (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .karn_sync)
    (hidle_owed : row.keep_alive_owed = conn.KeepAlive.Owed → row.idle = conn.Idle.On) :
    RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
      (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  let nm := slotRecordId at_ row
  let evs := emitCallsEvs nm inc.pair s'.clock.val tx more emitAuxNil
  let sfx : List (Ev Msg) := [.entry (.sent tx more)]
  let inc2 := Inc.appendOwn inc sfx
  have hft : HasFourTuple row.state := ready.live
  have hft' : HasFourTuple row'.state := hcore.hasFourTuple_iff.mpr hft
  have ⟨hnc', hnl'⟩ := hcore.ne_closed_listen hft
  have hproto' : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
  have hentries' : entries inc2.log = entries inc.log ++ [.sent tx more] := by rw [appendOwn_entries]; rfl
  have hlog' : inc2.log = inc.log ++ [.entry (.sent tx more)] := appendOwn_log inc sfx
  have hobs := emit_obs_kept_all (mem := mem) (laws := laws) (config := config) (key := key)
    (l := l) (at_ := at_) (row := row) (inc := inc) (planSeq := s'.built.plan.seq) (tx := tx) (more := more)
    hft hrm0 hloc hno_rst htr0 ht_le hvu' hobl hsyn_ack_ts opened
  have hobs' : ∀ o ∈ emitAllKeptObs, o.Kept nm l inc (l ++ evs) sfx := by
    intro o ho; simpa only [evs, hxt] using hobs o ho
  have hwf0 := (hRows.slot_wf at_ row hslot).connected hft
  have f_iss_una := hwf0.iss_le_una
  have f_una_nxt := hwf0.una_le_next
  have f_nxt_max := hwf0.next_le_max
  have f_max_span := hwf0.send_room
  have f_ed_lim := hwf0.edge_lt_limit
  dsimp only [conn.Conn.send, conn.Conn.recv] at f_iss_una f_una_nxt f_nxt_max f_max_span f_ed_lim
  have hedge_le : row.incarnation.recv.edge.val ≤ row'.incarnation.recv.edge.val := by
    by_cases ha : (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8
    · exact (hpost.ack_set ha).2.2.2.2.1
    · rw [(hpost.ack_clear (Classical.not_not.mp ha)).2.2.2.2]
  have hedge_lt' : row'.incarnation.recv.edge.val < seq.LIMIT.val - 1 := by
    by_cases ha : (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8
    · exact (hpost.ack_set ha).2.2.2.2.2.2.2.2.1
    · rw [(hpost.ack_clear (Classical.not_not.mp ha)).2.2.2.2]; exact f_ed_lim
  have hkf : keptPeerFin row' = keptPeerFin row := by
    unfold keptPeerFin
    dsimp only [conn.Conn.recv, conn.Conn.recv_cold] at hearly_fin ⊢
    simp only [hcore.recv_fin_eq, hcore.recv_next_eq, hcore.recv_cold_eq]
    by_cases hrf : row.incarnation.recv.fin = false
    swap
    · simp [hrf]
    rcases hearly_fin hrf with hfar | hlt
    · have hlim_lt : seq.LIMIT.val - 1 < seq.FAR.val := by
        unfold seq.LIMIT seq.FAR; decide
      have h1 : ¬ row.incarnation.recv_cold.early_fin.val < row'.incarnation.recv.edge.val := by
        rw [hfar]; omega
      have h2 : ¬ row.incarnation.recv_cold.early_fin.val < row.incarnation.recv.edge.val := by
        rw [hfar]; omega
      simp [h1, h2]
    · have hlt' : row.incarnation.recv_cold.early_fin.val < row'.incarnation.recv.edge.val := by omega
      simp [hlt, hlt']
  have hss_iff : row'.state = .SynSent ↔ row.state = .SynSent := by
    rcases hcore.state_step with e | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · dsimp only [conn.Conn.state]; rw [e]
    · constructor <;> intro h <;> [change row'.incarnation.state = _ at h; change row.incarnation.state = _ at h] <;>
        [rw [e2] at h; rw [e1] at h] <;> cases h
    · constructor <;> intro h <;> [change row'.incarnation.state = _ at h; change row.incarnation.state = _ at h] <;>
        [rw [e2] at h; rw [e1] at h] <;> cases h
    · constructor <;> intro h <;> [change row'.incarnation.state = _ at h; change row.incarnation.state = _ at h] <;>
        [rw [e2] at h; rw [e1] at h] <;> cases h
  have htw_iff : row'.state = .TimeWait ↔ row.state = .TimeWait := by
    rcases hcore.state_step with e | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · dsimp only [conn.Conn.state]; rw [e]
    · constructor <;> intro h <;> [change row'.incarnation.state = _ at h; change row.incarnation.state = _ at h] <;>
        [rw [e2] at h; rw [e1] at h] <;> cases h
    · constructor <;> intro h <;> [change row'.incarnation.state = _ at h; change row.incarnation.state = _ at h] <;>
        [rw [e2] at h; rw [e1] at h] <;> cases h
    · constructor <;> intro h <;> [change row'.incarnation.state = _ at h; change row.incarnation.state = _ at h] <;>
        [rw [e2] at h; rw [e1] at h] <;> cases h
  have hsr_imp : row'.state = .SynReceived → row.state = .SynReceived ∧ row'.reopen = row.reopen := by
    intro hsr'
    have hre := hpost.reopen_eq
    have hst := hpost.state_eq
    change row'.incarnation.state = .SynReceived at hsr'
    by_cases hfb : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
    · rw [hfb, hsr'] at hst; simp only [↓reduceIte] at hst
      cases h0 : row.incarnation.state <;> simp [h0] at hst
    · have hff0 : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
        Bool.eq_false_iff.mpr hfb
      rw [hff0] at hst hre; simp only [Bool.false_eq_true, ↓reduceIte] at hst hre
      exact ⟨hst.symm.trans hsr', hre⟩
  have hbit0_iff : s'.built.plan.flags.val.testBit 0 =
      (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) := by
    cases hb : s'.built.plan.flags.val.testBit 0
    · symm; apply Bool.eq_false_iff.mpr; intro hne
      apply bne_iff_ne.mp hne; apply (syn_fin_fin_eq _).mpr
      apply UScalar.eq_of_val_eq; rw [UScalar.val_and]
      have : arrive.FIN.val = 2 ^ 0 := by unfold arrive.FIN; decide
      rw [this, Nat.and_two_pow, hb]; rfl
    · symm; apply bne_iff_ne.mpr; intro h0
      have hf0 := (syn_fin_fin_eq _).mp h0
      have hv := congrArg UScalar.val hf0; rw [UScalar.val_and] at hv
      have : arrive.FIN.val = 2 ^ 0 := by unfold arrive.FIN; decide
      rw [this, Nat.and_two_pow, hb] at hv; simp at hv
  have hbit1_iff : s'.built.plan.flags.val.testBit 1 =
      (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) := by
    cases hb : s'.built.plan.flags.val.testBit 1
    · symm; apply Bool.eq_false_iff.mpr; intro hne
      apply bne_iff_ne.mp hne; apply (syn_fin_syn_eq _).mpr
      apply UScalar.eq_of_val_eq; rw [UScalar.val_and]
      have : arrive.SYN.val = 2 ^ 1 := by unfold arrive.SYN; decide
      rw [this, Nat.and_two_pow, hb]; rfl
    · symm; apply bne_iff_ne.mpr; intro h0
      have hs0 := (syn_fin_syn_eq _).mp h0
      have hv := congrArg UScalar.val hs0; rw [UScalar.val_and] at hv
      have : arrive.SYN.val = 2 ^ 1 := by unfold arrive.SYN; decide
      rw [this, Nat.and_two_pow, hb] at hv; simp at hv
  refine rowMatchesInc_frame hrm0 (rowBounds_of_rowsInv hRows hslot)
    emitRealChangedParts (emitRealChangedParts_same hcore hpost) emitAllKeptObs hobs' ?_
  intro f htf
  cases f
  -- Irreducible residual fields:
  case syn_sent_syns => exact hsss
  case early_last_newest =>
    exact TcpLayerTopSackNewest.EarlyLastNewest.of_same (TcpLayerTopFrame.rowMatchesInc_field hrm0 .early_last_newest)
      hcore.hasFourTuple_iff.mp hcore.recv_next_eq hcore.early_eq
      (congrArg conn.RecvCold.early_last hcore.recv_cold_eq) (fun y h => by
        change newestOctet inc.agreed (TcpLayerTopFrame.Inc.appendOwn inc [.entry (.sent tx more)]).proto y = true at h
        rw [TcpLayerTopFrame.appendOwn_proto] at h
        change newestOctet inc.agreed (inc.proto ++ [.sent tx]) y = true at h
        rwa [TcpLayerTopSackNewest.newestOctet_snoc_nonrx _ _ _ rfl] at h)
  case our_syns_ws =>
    dsimp only [Fld.holds]
    refine TcpLayerTopTimersRowEmitActive.our_syns_ws_after_emit hrm0 ?_
    intro hnc hsyn s hs
    have hnc0 : crossingSyns inc.proto = false := emit_crossing_false_of_snoc hnc
    cases hack : tx.seg.header.flags.ack with
    | false =>
      have hss : row.state = .SynSent := by
        by_contra hne; exact absurd ((emit_syn_ack_iff hff hsyn_bit hack_iff hsyn).mpr hne) (by simp [hack])
      have hss' : row'.state = .SynSent := hss_iff.mpr hss
      have hall := hsss hss'
      rw [hproto', TcpLayerTopTimersSendRfc.ourSyns_snoc_sent] at hall
      have h1 := (hall s (List.mem_append_left _ hs)).1
      have h2 := (hall tx.seg (List.mem_append_right _ (by simp [hsyn]))).1
      rw [h1, h2]
    | true =>
      have hnss : row.state ≠ .SynSent := (emit_syn_ack_iff hff hsyn_bit hack_iff hsyn).mp hack
      have huna := emit_syn_una_iss hff hsyn_bit hsyn hnss f_iss_una f_una_nxt
      have hsa : tx.seg.isSynAck = true := by
        unfold Segment.isSynAck; unfold Segment.isSyn at hsyn; rw [hsyn, hack]; rfl
      obtain ⟨_, hws0⟩ := hrm0.syn_unacked_syn_acks hft huna hnss hnc0 s hs
      exact Bool.eq_iff_iff.mpr (hws0.trans (hsyn_ws hsa).symm)
  case syn_unacked_syn_acks =>
    intro _ hui' hnss' hnc s hs
    have hnc0 : crossingSyns inc.proto = false := by
      rw [hproto'] at hnc; exact emit_crossing_false_of_snoc hnc
    have hnss : row.state ≠ .SynSent := fun h => hnss' (hss_iff.mpr h)
    have hui : row.send.una = row.send.iss := by
      have h := hui'
      dsimp only [conn.Conn.send] at h ⊢
      rw [hcore.send_una_eq, hcore.send_iss_eq] at h; exact h
    have hag : row'.agreed.scaling = row.agreed.scaling := by
      show row'.incarnation.agreed.scaling = row.incarnation.agreed.scaling
      rw [hcore.agreed_eq]
    rw [hag]
    rw [hproto', TcpLayerTopTimersSendRfc.ourSyns_snoc_sent] at hs
    rcases List.mem_append.mp hs with h | h
    · exact hrm0.syn_unacked_syn_acks hft hui hnss hnc0 s h
    · cases hsyn : tx.seg.isSyn <;> simp [hsyn] at h
      subst h
      have hack := (emit_syn_ack_iff hff hsyn_bit hack_iff hsyn).mpr hnss
      have hsa : tx.seg.isSynAck = true := by
        unfold Segment.isSynAck; unfold Segment.isSyn at hsyn; rw [hsyn, hack]; rfl
      exact ⟨hsa, hsyn_ws hsa⟩
  case syn_ack_ts_stamps => exact hstk
  case unacked_rx_le =>
    dsimp only [Fld.holds]
    have hag2 : inc2.agreed = inc.agreed := TcpLayerTopFrame.appendOwn_agreed inc sfx
    rw [hproto', hag2]
    by_cases ha : (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8
    · -- an ACK goes out: every arrival waiting for one is acknowledged by it
      intro hft'
      obtain ⟨hS, hU⟩ := hrm0.unacked_rx_le hft
      refine ⟨fun hss' rx hr => ?_, fun idx rx q hlt hidx hn hra hno => ?_⟩
      · rcases List.mem_append.mp hr with hr | hr
        · exact hS (hss_iff.mp hss') rx hr
        · simp at hr
      · exfalso
        have hlen : (inc.proto ++ [Event.sent tx]).length = inc.proto.length + 1 := by simp
        have hi : idx < inc.proto.length := by
          rw [hlen] at hlt
          by_contra hge
          have heq : idx = inc.proto.length := by omega
          subst heq
          rw [List.getElem?_append_right (Nat.le_refl _)] at hidx
          simp at hidx
        rw [List.take_append_of_le_length (Nat.le_of_lt hi)] at hn hra hno
        rw [List.getElem?_append_left hi] at hidx
        obtain ⟨n, h1, h2, h3⟩ := hU idx rx q hi hidx hn hra
          (fun k t hik hk hkt => hno k t hik (by rw [hlen]; omega)
            (by rw [List.getElem?_append_left hk]; exact hkt))
        have hk := hno inc.proto.length tx hi (by rw [hlen]; omega)
          (by rw [List.getElem?_append_right (Nat.le_refl _)]; simp)
        have recvLe := ((hRows.slot_wf at_ row hslot).connected hft).next_le_edge
        have h2' : n ≤ row.incarnation.recv.next.val := h2
        have h3' : row.incarnation.recv.edge.val < n + 2 ^ 31 := h3
        have hle : row.incarnation.recv.next.val ≤ row.incarnation.recv.edge.val := recvLe
        have hle32 : le32 (UInt32.ofNat n) (UInt32.ofNat row.incarnation.recv.next.val) = true :=
          TcpLayerTopDataProcPos.le32_ofNat_true h2' (by omega)
        have hack_t := hack_iff.mpr ha
        unfold acksRx at hk
        rw [hack_t, hno_rst, hra, hack_val hack_t] at hk
        simp [h1, hle32] at hk
    · -- no ACK: RCV.NXT and the right edge stay
      have ha0 : (s'.built.plan.flags &&& arrive.ACK) = 0#u8 := Classical.not_not.mp ha
      have hedge : row'.incarnation.recv.edge = row.incarnation.recv.edge :=
        (hpost.ack_clear ha0).2.2.2.2
      exact unackedRxLe_quiet hrm0.unacked_rx_le (fun _ => hft) hss_iff.mp
        (fun _ => ⟨rfl, Nat.le_of_eq (congrArg (fun r => r.val) hcore.recv_next_eq.symm),
          Nat.le_of_eq (congrArg (fun r => r.val) hedge)⟩) [.sent tx] rfl (fun r hr => by simp at hr)
  case syn_ack_ts_offer =>
    cases hsyn : tx.seg.isSyn
    · exact syn_ack_ts_offer_of_append' hrm0 (fun _ => hft) (fun h h0 => h (hss_iff.mpr h0))
        (by show row'.incarnation.agreed.stamps = row.incarnation.agreed.stamps; rw [hcore.agreed_eq])
        (by show row'.incarnation.send.una = row.incarnation.send.una; rw [hcore.send_una_eq])
        (by show row'.incarnation.send.iss = row.incarnation.send.iss; rw [hcore.send_iss_eq])
        (by rw [hproto']; exact ourSyns_snoc_sent_keep _ _ hsyn)
        (by rw [hproto']; exact peerInitialSyn_snoc_of (fun _ h => by cases h))
        ⟨_, appendOwn_entries inc sfx⟩
    · refine syn_ack_ts_offer_of_ourSyns_ne ?_
      rw [hproto']
      simp [ourSyns, txs, List.filterMap_append, Event.tx?, hsyn]
  case syn_sent_edge =>
    intro hss'
    have hss0 : row.state = .SynSent := hss_iff.mp hss'
    have hfl : s'.built.plan.flags = arrive.SYN := by
      rw [hff.syn_flags (hff.synSent_only hss0).2.2]
      have h0 : row.incarnation.state = .SynSent := hss0
      simp only [h0]
    have hack0 : (s'.built.plan.flags &&& arrive.ACK) = 0#u8 := by
      rw [hfl]; unfold arrive.SYN arrive.ACK; decide
    have hedge : row'.incarnation.recv.edge = row.incarnation.recv.edge :=
      (hpost.ack_clear hack0).2.2.2.2
    obtain ⟨hn, he⟩ := hrm0.syn_sent_edge hss0
    refine ⟨?_, ?_⟩
    · show row'.incarnation.recv.next = seq.CYCLE
      rw [hcore.recv_next_eq]; exact hn
    · show row'.incarnation.recv.edge = row'.incarnation.recv.next
      rw [hedge, hcore.recv_next_eq]; exact he
  case crossing_offers =>
    dsimp only [Fld.holds]
    exact TcpLayerTopTimersRowEmitActive.crossing_offers_after_emit hft hrm0 hcore
      (emit_crossingSyns_of_snoc hrm0 hff hack_iff)
  case agreed_sack_sync => exact agreed_sack_after_emit hrm0 hcore hsyn_sack
  case repair_sack_sync =>
    intro _
    dsimp only [conn.Conn.congestion, conn.Conn.agreed]
    rw [hpost.congestion_eq, hcore.agreed_eq]
    exact hrm0.repair_sack_sync hft
  case syn_recv_crossing_offer =>
    change row'.state = .SynReceived → row'.send_cold.crossing ≠ .Settled →
      (ourSyns inc2.proto).any (·.isInitialSyn) = true →
      (ourSyns inc2.proto).any (fun s => !s.tsValues.isEmpty) = TcpLayerUser.connSynTimestampOffer row'
    intro hsr' hcr' initial'
    have hsr := (hsr_imp hsr').1
    have hcr : row.send_cold.crossing ≠ .Settled := fun h =>
      hcr' (hcore.send_cold_crossing_eq.trans h)
    have hoff : TcpLayerUser.connSynTimestampOffer row' = TcpLayerUser.connSynTimestampOffer row := by
      unfold TcpLayerUser.connSynTimestampOffer
      simp only [conn.Conn.send_cold, conn.Conn.offer_timestamps, hcore.send_cold_active_ts_offer_eq,
        hcore.settings_eq]
    rw [hproto', TcpLayerTopTimersSendRfc.ourSyns_snoc_sent]
    cases hsyn : tx.seg.isSyn with
    | false =>
      have initial : (ourSyns inc.proto).any (·.isInitialSyn) = true := by
        simpa [hproto', TcpLayerTopTimersSendRfc.ourSyns_snoc_sent, hsyn] using initial'
      simpa [hsyn, hoff] using hrm0.syn_recv_crossing_offer hsr hcr initial
    | true =>
      have hbit : s'.built.plan.flags.val.testBit 1 = true := hsyn_bit.symm.trans hsyn
      have hack : tx.seg.header.flags.ack = true :=
        hack_iff.mpr (hff.syn_recv_syn_has_ack hsr hbit)
      have hflag : tx.seg.header.flags.syn = true := hsyn
      have hsa : tx.seg.isSynAck = true := by simp [Segment.isSynAck, hflag, hack]
      have hni : tx.seg.isInitialSyn = false := by simp [Segment.isInitialSyn, hack]
      have initial : (ourSyns inc.proto).any (·.isInitialSyn) = true := by
        simpa [hproto', TcpLayerTopTimersSendRfc.ourSyns_snoc_sent, hsyn, hni] using initial'
      have hold := hrm0.syn_recv_crossing_offer hsr hcr initial
      have hwire : (!tx.seg.tsValues.isEmpty) = false ∨ TcpLayerUser.connSynTimestampOffer row = true := by
        cases hpin : TcpLayerUser.connSynTimestampOffer row
        · left
          have holdF := hold.trans hpin
          have hphase : phase inc.agreed inc.proto = .synReceived := by
            simpa [rowPhase, hsr] using hrm0.phase_eq
          have hpeer := TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ hphase
          have hne : ourSyns inc.proto ≠ [] := by
            intro hn
            simp [hn] at initial
          have hseen : handshakeSeen inc.proto = true := by
            simp [handshakeSeen, hpeer, hne]
          have hlog_ne : inc.proto ≠ [] := by
            intro hn
            exact hne (by simp [hn, ourSyns, txs])
          obtain ⟨_, _, _, _, _, _, _, _, _, _, hevent⟩ := htr0.2.2.2.2.1
          have hag := TcpLayerTopHandshakeSynRecvCrossingAgreed.agreedOk_of_prefixes hlog_ne
            (fun pe hpe => (hevent pe hpe).1)
          have hst : row.agreed.stamps = .Off := by
            cases hst : row.agreed.stamps
            · rfl
            · exfalso
              have hnss : row.state ≠ .SynSent := by rw [hsr]; intro h; cases h
              have hts : inc.agreed.tsOk = true := (hrm0.agreed_sync hft hnss).2.2.2.1.trans
                (by simp only [conn.Conn.agreed, hst])
              have hagTs := (hag.2 hseen).2
              have hcross : crossingSyns inc.proto = true := by
                cases heq : crossingSyns inc.proto
                · simp [heq, holdF, hts] at hagTs
                · rfl
              have hpending : crossingOptionsSettled inc.proto = false := by
                cases heq : crossingOptionsSettled inc.proto
                · rfl
                · simp [hcross, heq, holdF, hts] at hagTs
              have hest : established inc.agreed inc.proto = false := by
                have hnoAck := (TcpLayerTopHandshakeSynRecvCrossingAgreed.synReceived_facts hphase).2
                simp [established, ← ourSynAcked_eq, hnoAck]
              have hon := (hrm0.crossing_offers hft hest hcross hpending).2 hst |>.2
              rw [holdF] at hon
              cases hon
          simpa only [conn.Conn.agreed, hst] using hwire_ts hsa
        · exact Or.inr rfl
      rcases hwire with hno | hy
      · simp [hsyn, hno, hold, hoff]
      · simp [hsyn, hold, hy, hoff]
  case phase_eq =>
    dsimp only [Fld.holds]
    refine TcpLayerTopTimersRowEmitActive.phase_eq_after_emit hft hrm0 hno_rst ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hpost.state_eq, hfin_bit, hbit0_iff]
      first
        | done
        | (cases row.incarnation.state <;> rfl)
    · intro hfin hss
      rw [hfin_bit, (hff.synSent_only hss).2.1] at hfin
      cases hfin
    · have h1 := ready.iss_una
      have h2 := ready.una_max
      omega
    · intro hss _
      show tx.seg.header.flags.syn = true
      rw [hsyn_bit]
      exact (hff.synSent_only hss).2.2
    · intro hss
      have hb1 := (hff.synSent_only hss).2.2
      have hseq0 := (hff.syn_at_iss hb1).1
      have hsynterm : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) =
          true := by
        rw [← hbit1_iff]; exact hb1
      have hend : s'.built.plan.seq.val + 1 ≤ end1.val := by
        have hone : (if true = true then (1 : Nat) else 0) = 1 := rfl
        rw [hcur.end_val, hsynterm, hone]
        split <;> omega
      rw [hseq0] at hend
      have hmax' := hcur.max_val
      have hle := le_max_left end1.val row.incarnation.send.max.val
      show row'.incarnation.send.iss.val < row'.incarnation.send.max.val
      rw [hcore.send_iss_eq, hmax']
      omega
    · intro hss hlt
      have hph := hrm0.phase_eq
      have hrp : rowPhase row = .synSent := by
        simp [rowPhase, hss, hlt]
      rw [hrp] at hph
      cases he : (ourSyns inc.proto).isEmpty
      · rfl
      · exfalso
        unfold phase at hph
        split_ifs at hph
  case state_sync =>
    exact emit_touched_state_sync hRows hslot ready hfinOk hcur hpost hff hrm0 hloc hno_rst hseq hdlen
      hsyn_bit hfin_bit hbit0_iff hend_span htr0 f_iss_una f_una_nxt f_nxt_max hfin_cur2 hfw2 hrfs
  case snd_sync =>
    -- At SND.MAX = ISS the step's segment is our first SYN (text needs ISS < SND.UNA; a FIN
    -- needs SND.UNA past ISS or text after ISS; an empty bare segment ends at or before
    -- SND.MAX), and the log has no SYN of ours: the spec's send variables are `init`.
    have hseq_le : s'.built.plan.seq.val ≤ row.incarnation.send.max.val :=
      ready.plan_facts.seq_le_max
    have hfirst : row.incarnation.send.max.val = row.incarnation.send.iss.val →
        row.incarnation.send.iss.val < row'.incarnation.send.max.val →
        tx.seg.isSyn = true ∧ s'.built.plan.seq = row.incarnation.send.iss ∧
        row.incarnation.send.max_window.val =
          (peerSyn inc.proto).elim 0 (fun r => peerWindow r.seg 0) ∧
        (sndState inc.agreed inc.proto).maxWnd = 0 ∧ (sndState inc.agreed inc.proto).wnd = none ∧
        WndUnsetSync row.send.wl1 row.recv.irs row.send.wl2 row.send.iss
          (peerSyn inc.proto) (sndState inc.agreed inc.proto).wnd := by
      intro hmi hlt'
      obtain ⟨hno, hmw, h3⟩ := hrm0.unsent_syn_no_syns hft hmi
      have hinit := TcpLayerTopCloseHelpers.sndState_init_of_ourSyns_nil inc.agreed inc.proto hno
      have hbit1 : s'.built.plan.flags.val.testBit 1 = true := by
        cases hb : s'.built.plan.flags.val.testBit 1 with
        | true => rfl
        | false =>
          exfalso
          have htext0 : s'.built.plan.text.val = 0 := by
            rcases Nat.eq_zero_or_pos s'.built.plan.text.val with h0 | hpos
            · exact h0
            · have := htext_acked hpos; omega
          have hfin0 : s'.built.plan.flags.val.testBit 0 = false := by
            cases hf : s'.built.plan.flags.val.testBit 0 with
            | false => rfl
            | true =>
              have hf' : tx.seg.header.flags.fin = true := by rw [hfin_bit, hf]
              rcases hfin_cur2 hf' with h | ⟨_, _, hts, hsm⟩
              · omega
              · have hts' : row.incarnation.send.iss.val + 1 ≤ s'.built.plan.seq.val :=
                  le_trans (le_max_right _ _) hts
                omega
          have hend := hcur.end_val
          rw [hbit1_iff] at hb
          rw [hbit0_iff] at hfin0
          simp only [hb, hfin0, htext0, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hend
          have hmax' := hcur.max_val
          have hiss' := congrArg UScalar.val hcore.send_iss_eq
          omega
      refine ⟨?_, (hff.syn_at_iss hbit1).1, hmw, by rw [hinit]; rfl, by rw [hinit]; rfl, ?_⟩
      · simp [Segment.isSyn, hsyn_bit, hbit1]
      · rw [hinit]; exact h3
    exact TcpLayerTopTimersRowEmitActive.snd_sync_after_emit (more := more) hft hrm0 hcore hcur
      hno_rst hseq hdlen hsyn_bit hfin_bit f_iss_una f_una_nxt (by omega) (span_of_room f_max_span) hseq_ge
      hseq_le (fun _ => hend_span) hfirst
  case sent_before =>
    exact (emit_touched_stream ready hfinOk hspan hcore hcur hff hft hrm0 hno_rst hseq hdlen hsyn_bit hfin_bit
      hbit0_iff hbit1_iff hend_span f_iss_una (span_of_room f_max_span) htext_acked hfin_cur2).1
  case written_eq =>
    exact (emit_touched_stream ready hfinOk hspan hcore hcur hff hft hrm0 hno_rst hseq hdlen hsyn_bit hfin_bit
      hbit0_iff hbit1_iff hend_span f_iss_una (span_of_room f_max_span) htext_acked hfin_cur2).2
  case owed_sync =>
    dsimp only [Fld.holds]
    exact TcpLayerTopTimersRowEmitActive.owed_sync_after_emit hft hrm0 hno_rst
      hvu'.2.2.2.2.2.2.2.2.2.2 hack_val
  case ack_allowance_sync =>
    dsimp only [Fld.holds]
    exact TcpLayerTopTimersRowEmitActive.ack_allowance_sync_after_emit hcore
      (fun hst => hack_iff.mpr (and_ack_ne_zero_of_bit4 (hff.ack_unless_synSent hst)))
      (fun hack => ⟨(hpost.ack_set (hack_iff.mp hack)).1,
        (hpost.ack_set (hack_iff.mp hack)).2.2.2.1⟩)
  case ack_owed_read =>
    dsimp only [Fld.holds]
    intro _ hnss' hao
    have hnss0 : row.state ≠ .SynSent := fun h => hnss' (hss_iff.mpr h)
    have ha := hack_iff.mpr (and_ack_ne_zero_of_bit4 (hff.ack_unless_synSent hnss0))
    have hf := (hpost.ack_set (hack_iff.mp ha)).1
    change row'.incarnation.ack_owed = true at hao
    rw [hf] at hao
    cases hao
  case cong_sync =>
    have hseglen : s'.built.plan.seq.val + tx.seg.segLen = end1.val := by
      have hend := hcur.end_val
      rw [segLen_eq_end hcur hdlen hsyn_bit hfin_bit]
      split_ifs at hend <;> omega
    exact cong_sync_after_emit_wired hft hrm0 hcore hcur hpost.congestion_eq _hsent
      (hRows.cold_mask_sound at_ row hslot) f_iss_una f_una_nxt f_nxt_max (span_of_room f_max_span)
      hend_span ready.plan_facts.seq_le_max hseq_ge hseq hseglen hno_rst hdlen hsyn_bit hfin_bit
      hspan htr0.1 htr0.2.2.2.2.1
      (TcpLayerTopTimersRowEmitResidual.hgate_at_emit hRows hslot ready hrm0 hfin_past hgateRow
        hseq hdlen hsyn_bit hfin_bit)
  case cubic_sync =>
    intro _ notTimeWait active
    rw [hcore.cubic_eq] at active
    have old := hrm0.cubic_sync hft (fun tw => notTimeWait (htw_iff.mpr tw)) active
    have congestion : row'.congestion = row.congestion := hpost.congestion_eq
    have iss : row'.send.iss = row.send.iss := hcore.send_iss_eq
    have una : row'.send.una = row.send.una := hcore.send_una_eq
    rw [show inc2.agreed = inc.agreed from rfl, hproto', hentries',
      TcpLayerTopTimersSendRfc.established_snoc_sent, hcore.settings_eq,
      congestion, iss, una, hcore.cubic_eq,
      cubicCaBounds_snoc_quiet _ _ (.sent tx more)
        (fun _ _ impossible => by cases impossible)
        (fun _ _ impossible => by cases impossible)
        (fun _ impossible => by cases impossible)]
    exact old
  case ecn_sync => exact hecn
  case ts_sync =>
    exact ts_sync_of_emit (l ++ evs) ready hnow hcore hpost hrm0 hxt hno_rst hdlen hack_iff hack_val
      hheld hstamps_ss
  case alive_sync =>
    have hnow' : row.now = s'.clock := hnow
    have a_iss : row.send.iss.val = row.incarnation.send.iss.val := rfl
    have a_una : row.send.una.val = row.incarnation.send.una.val := rfl
    have a_nxt : row.send.next.val = row.incarnation.send.next.val := rfl
    have a_max : row.send.max.val = row.incarnation.send.max.val := rfl
    have hwfA := hRows.slot_wf at_ row hslot
    have hkaf : row.incarnation.keep_alive_from.val ≤ row.now.val := by
      have h := (hwfA.connected hft).keep_alive_from
      exact h
    have hlen : row.sacked.len.val ≤ ((runsLaw laws).view row.sacked.rows).length :=
      hwfA.sack_board.len_le
    have hc3 := hheld.2.2.1 (runsLaw laws) f_iss_una f_una_nxt f_nxt_max
    have hc5 := hheld.2.2.2.2.1 (runsLaw laws) hlen
    have hc6 := hheld.2.2.2.2.2.1
    have hsle : s'.built.plan.seq.val ≤ row.incarnation.send.max.val := ready.plan_facts.seq_le_max
    -- The native keep-alive test of `idle_sent` (alive.rs).
    have hshape : s'.built.plan.seq.val < row.incarnation.send.next.val ∧ s'.built.plan.text = 0#u64 ∧
        (s'.built.plan.flags &&& arrive.FIN) = 0#u8 →
        s'.built.plan.seq.val + 1 = row.incarnation.send.next.val ∧
        row.incarnation.send.max = row.incarnation.send.una ∧
        s'.built.plan.text.val = 0 ∧ s'.built.plan.flags = arrive.ACK := by
      rintro ⟨hlt, ht0, hf0⟩
      rcases hc3 with ⟨_, hocc⟩ | hka
      · exfalso
        have htv : s'.built.plan.text.val = 0 := by rw [ht0]; rfl
        rcases hocc with h | h | h
        · omega
        · omega
        · exact h hf0
      · exact hka
    have hshape_iss : s'.built.plan.seq.val + 1 = row.incarnation.send.next.val →
        row.incarnation.send.max = row.incarnation.send.una →
        s'.built.plan.flags = arrive.ACK →
        row.incarnation.send.iss.val < row.incarnation.send.una.val := by
      intro h1 h2 h4
      have h2v := congrArg UScalar.val h2
      by_contra hle
      have hni : row.incarnation.send.next = row.incarnation.send.iss :=
        UScalar.eq_of_val_eq (by omega)
      rcases hc6 hni with hb | hb
      · rw [h4, ack_bit1_false] at hb; cases hb
      · have := congrArg UScalar.val hb; omega
    have hiff : keepAliveForm (sndState inc.agreed inc.proto) tx.seg = true ↔
        (s'.built.plan.seq.val < row.incarnation.send.next.val ∧ s'.built.plan.text = 0#u64 ∧
          (s'.built.plan.flags &&& arrive.FIN) = 0#u8) := by
      constructor
      · intro hkf
        obtain ⟨hsa, hun, hsq⟩ := keepAliveForm_facts hkf
        by_cases hm : row.send.iss.val < row.send.max.val
        · obtain ⟨_, hsu, hsn, _⟩ := hrm0.snd_sync hft hm
          rcases hc3 with ⟨hge, _⟩ | ⟨h1, h2, h3, h4⟩
          · exfalso
            rw [hsu, hsn] at hun
            have hu := congrArg UInt32.toNat hun
            rw [TcpLayerArrive.ofNat32, TcpLayerArrive.ofNat32] at hu
            have hmu : row.incarnation.send.max.val = row.incarnation.send.una.val := by
              clear * - hu f_una_nxt f_nxt_max f_max_span
              change row.incarnation.send.una.val % 4294967296 = row.incarnation.send.max.val % 4294967296 at hu
              omega
            rw [hseq, hsn] at hsq
            have hq := congrArg UInt32.toNat hsq
            rw [TcpLayerArrive.ofNat32, UInt32.toNat_sub, TcpLayerArrive.ofNat32] at hq
            have h1v : (1 : UInt32).toNat = 1 := rfl
            rw [h1v] at hq
            omega
          · refine ⟨by omega, UScalar.eq_of_val_eq (by rw [h3]; rfl), ?_⟩
            rw [h4]
            apply UScalar.eq_of_val_eq
            rw [UScalar.val_and]
            simp [arrive.ACK, arrive.FIN]
        · exfalso
          have hmi : row.send.max.val = row.send.iss.val := by
            have : row.send.iss.val ≤ row.send.max.val := by
              change row.incarnation.send.iss.val ≤ row.incarnation.send.max.val; omega
            omega
          have hnil := (hrm0.unsent_syn_no_syns hft hmi).1
          rw [TcpProtoSpec.sndState_synAcked_false_of_ourSyns_nil _ _ hnil] at hsa
          cases hsa
      · intro hn
        obtain ⟨h1, h2, h3, h4⟩ := hshape hn
        have hiu := hshape_iss h1 h2 h4
        have h2v := congrArg UScalar.val h2
        have hm : row.send.iss.val < row.send.max.val := by
          change row.incarnation.send.iss.val < row.incarnation.send.max.val; omega
        obtain ⟨_, hsu, hsn, hsa, _⟩ := hrm0.snd_sync hft hm
        have hack_t : tx.seg.header.flags.ack = true :=
          hack_iff.mpr (by rw [h4]; exact and_ack_ne_zero_of_bit4 ack_bit4_true)
        have hsyn_f : tx.seg.header.flags.syn = false := by rw [hsyn_bit, h4]; exact ack_bit1_false
        have hfin_f : tx.seg.header.flags.fin = false := by rw [hfin_bit, h4]; exact ack_bit0_false
        have hurg_f : tx.seg.header.flags.urg = false := hka_urg h4 (by omega)
        have hlen0 : tx.seg.data.length = 0 := by rw [hdlen]; exact h3
        have hnx : UInt32.ofNat row.send.max.val - 1 = UInt32.ofNat s'.built.plan.seq.val := by
          rw [show row.send.max.val = s'.built.plan.seq.val + 1 by
            change row.incarnation.send.max.val = _; omega, ← TcpLayerSegmentFin.ofNat32_add]
          simp
        have hmu' : UInt32.ofNat row.send.una.val = UInt32.ofNat row.send.max.val := by
          rw [show row.send.una.val = row.send.max.val by
            change row.incarnation.send.una.val = row.incarnation.send.max.val; omega]
        have hiu' : row.send.iss.val < row.send.una.val := hiu
        unfold keepAliveForm
        rw [hsa, hsu, hsn, hack_t, hsyn_f, hfin_f, hno_rst, hurg_f, hseq, hlen0, hnx, hmu']
        simp [hiu']
    refine TcpLayerTopTimersRowEmitActive.alive_sync_after_emit hft hrm0 hcore
      (by rw [hxt, hnow']) ⟨fun hkf => ?_, fun hkf => ?_⟩ hcore.last_heard_eq ?_
      (TcpLayerTopTimersRowEmitActive.adoptedZero_snoc_sent _ _ _) ?_ ⟨fun hkf => ?_, fun hkf => ?_⟩
    · have hn := hiff.mp hkf
      refine ⟨?_, fun hon => ?_⟩
      · show row'.incarnation.probes_unanswered.val ≤ row.incarnation.probes_unanswered.val + 1
        rw [hpost.probes_unanswered_eq]
        split
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hn)]
          rw [core.num.U8.saturating_add_val_eq]
          have hm : UScalar.max .U8 = 255 := by
            simp [UScalar.max, U8.max, U8.numBits, UScalarTy.numBits]
          rw [hm]
          have h1 : (1#u8 : U8).val = 1 := rfl
          omega
        · omega
      · have hon' : row.incarnation.idle = .On := hon
        show row.now.val ≤ row'.incarnation.keep_alive_from.val
        rw [hpost.keep_alive_from_eq, hon']
        dsimp only
        rw [ite_eq_left_of_eq_true _ _ (eq_true hn), ← hnow']
    · have hn : ¬ (s'.built.plan.seq.val < row.incarnation.send.next.val ∧ s'.built.plan.text = 0#u64 ∧
          (s'.built.plan.flags &&& arrive.FIN) = 0#u8) := fun h => by
        rw [hiff.mpr h] at hkf; cases hkf
      show row'.incarnation.probes_unanswered = row.incarnation.probes_unanswered
      rw [hpost.probes_unanswered_eq]
      split
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hn)]
      · rfl
    · intro hon
      have hon' : row.incarnation.idle = .On := hon
      show row.incarnation.keep_alive_from.val ≤ row'.incarnation.keep_alive_from.val
      rw [hpost.keep_alive_from_eq, hon']
      dsimp only
      split
      · rw [← hnow']; exact hkaf
      · exact Nat.le_refl _
    · intro hntw
      have hps := hpost.probe_sent
      by_cases hc : row.incarnation.send.window = 0#u64 ∧ (s'.built.plan.flags &&& arrive.SYN) = 0#u8 ∧
          0 < s'.built.plan.text.val
      · obtain ⟨hw, hs, ht⟩ := hc
        have hb1 : s'.built.plan.flags.val.testBit 1 = false := by
          cases hb : s'.built.plan.flags.val.testBit 1 with
          | false => rfl
          | true =>
            exfalso
            have := (hff.syn_at_iss hb).2.1
            rw [this] at ht; exact absurd ht (by decide)
        have hst_ok : (match row.incarnation.state with
            | .Closed | .Listen | .SynSent => false | _ => true) = true := by
          have hnss : row.incarnation.state ≠ .SynSent := fun hss => by
            rw [(hff.synSent_only hss).2.2] at hb1; cases hb1
          have hft0 : HasFourTuple row.incarnation.state := hft
          cases hst : row.incarnation.state <;> first
            | rfl
            | (rw [hst] at hft0; exact hft0.elim)
            | exact absurd hst hnss
        have hNo := hps.2 hw hst_ok hs ht
        refine ⟨fun _ => hNo, fun hne => ?_⟩
        exfalso
        -- the segment is the zero-window probe of `isEffProbe`
        have hwv : row.incarnation.send.window.val = 0 := by rw [hw]; rfl
        obtain ⟨ht1, hsq⟩ := hc5 hwv f_una_nxt f_nxt_max ht
        have hiu := htext_acked ht
        have hm : row.send.iss.val < row.send.max.val := by
          change row.incarnation.send.iss.val < row.incarnation.send.max.val; omega
        have hss := hrm0.snd_sync hft hm
        obtain ⟨_, hsu, _, hsa, _, hwnd, _⟩ := hss
        have hsa_t : (sndState inc.agreed inc.proto).synAcked = true := by
          rw [hsa]; exact decide_eq_true hiu
        have hwnd_some := TcpLayerTopTimersRtoRfc.sndState_wnd_isSome_of_synAcked inc.agreed inc.proto hsa_t
        obtain ⟨w, hw_eq⟩ := Option.isSome_iff_exists.mp hwnd_some
        obtain ⟨_, _, heff⟩ := hwnd hntw w.1 w.2.1 w.2.2 hw_eq
        have hseq' : tx.seg.header.seq = UInt32.ofNat row.send.una.val := by rw [hseq, hsq]
        have hwv' : row.send.window.val = 0 := hwv
        have hT : isEffProbe inc.agreed inc.proto tx.seg = true := by
          unfold isEffProbe adoptedZero effectiveWindow Segment.firstDataSeq
          dsimp only
          rw [hw_eq, hdlen, hsyn_bit, hb1, hseq', hsu, ht1, heff, hwv']
          simp
        rw [hT] at hne; cases hne
      · have hkeep := hps.1 hc
        refine ⟨fun hep => absurd ?_ hc, fun _ => hkeep⟩
        unfold isEffProbe at hep
        simp only [Bool.and_eq_true, beq_iff_eq] at hep
        obtain ⟨⟨hl1, _⟩, hadz⟩ := hep
        have ht : 0 < s'.built.plan.text.val := by rw [← hdlen, hl1]; decide
        have hiu := htext_acked ht
        have hm : row.send.iss.val < row.send.max.val := by
          change row.incarnation.send.iss.val < row.incarnation.send.max.val; omega
        obtain ⟨_, _, _, _, _, hwnd, _⟩ := hrm0.snd_sync hft hm
        unfold adoptedZero effectiveWindow at hadz
        dsimp only at hadz
        cases hw_eq : (sndState inc.agreed inc.proto).wnd with
        | none => rw [hw_eq] at hadz; simp at hadz
        | some w =>
          rw [hw_eq] at hadz
          simp only [Option.map_some, Option.any_some, beq_iff_eq] at hadz
          obtain ⟨_, _, heff⟩ := hwnd hntw w.1 w.2.1 w.2.2 hw_eq
          have hb1 : s'.built.plan.flags.val.testBit 1 = false := by
            cases hb : s'.built.plan.flags.val.testBit 1 with
            | false => rfl
            | true =>
              exfalso
              have := (hff.syn_at_iss hb).2.1
              rw [this] at ht; exact absurd ht (by decide)
          refine ⟨UScalar.eq_of_val_eq (by show row.send.window.val = 0; rw [← heff]; exact hadz), ?_, ht⟩
          apply UScalar.eq_of_val_eq
          rw [UScalar.val_and]
          have hs2 : arrive.SYN.val = 2 := by unfold arrive.SYN; rfl
          rw [hs2]
          have : s'.built.plan.flags.val &&& 2 = 0 := by
            rw [show (2 : Nat) = 2 ^ 1 from rfl, Nat.and_two_pow, hb1]; rfl
          rw [this]; rfl
    · -- `idle_sent` writes `last_keep_alive` for the keep-alive alone (`sent_last_keep_alive`).
      have hn := hiff.mp hkf
      have hown := (ready.plan_facts.ka_exact hn.1 hn.2.1 hn.2.2).1
      have hon : row.incarnation.idle = .On := hidle_owed hown
      show row'.incarnation.last_keep_alive.val = tx.t
      rw [TcpLayerTopTimersBurstSent.sent_last_keep_alive _ _ _ _ s'.clock row row' s'.built _hsent
        ready.rto_ge, ite_eq_left ⟨hon, hn⟩, hxt]
    · have hn : ¬ (s'.built.plan.seq.val < row.incarnation.send.next.val ∧ s'.built.plan.text = 0#u64 ∧
          (s'.built.plan.flags &&& arrive.FIN) = 0#u8) := fun h => by
        rw [hiff.mpr h] at hkf; cases hkf
      show row'.incarnation.last_keep_alive = row.incarnation.last_keep_alive
      rw [TcpLayerTopTimersBurstSent.sent_last_keep_alive _ _ _ _ s'.clock row row' s'.built _hsent
        ready.rto_ge, ite_eq_right (fun h => hn h.2)]
  case retrans_sync => exact hretrans
  case probe_at_sync =>
    show ProbeAtSync row' inc2.agreed inc2.proto
    rw [hproto']
    exact probeAtSync_after_emit hRows hslot hcore hcur hpost hrm0 hft hnl' hseq hdlen hsyn_bit
      hfin_bit htext_acked
  case retrans_timer_ge_lastSend =>
    obtain ⟨eS, curS, tA, _, tC, tN1, tN2⟩ :=
      sent_retransmit_timer _ _ _ _ s'.clock row row' s'.built ready.rto_ge _hsent
    have farV : seq.FAR.val = 2 ^ 64 - 1 := TcpLayerTopRowPath.far_val
    have umax : U64.max = 2 ^ 64 - 1 := by simp [U64.max, UScalar.max, U64.numBits]
    have hb' := u64_le row'.incarnation.timers.retransmit
    have hclkB := u64_le s'.clock
    have hrto : 1000 ≤ row.incarnation.rtt.rto.val := ready.rto_ge
    have hrto_r : (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto ≤
        (row.incarnation.rtt.rto.val : Rat) := (hrm0.rto_sync hft).1
    have huna_max0 : row.incarnation.send.una.val ≤ row.incarnation.send.max.val := ready.una_max
    have eS_eq : eS.val = end1.val := by rw [curS.end_val, hcur.end_val]
    have seglen := segLen_eq_end curS hdlen hsyn_bit hfin_bit
    have seq_le_end : s'.built.plan.seq.val ≤ eS.val := by rw [curS.end_val]; omega
    have hsync := hRows.syn_una_iss_sync at_ row hslot hft
    have issFree : row.incarnation.send.una = row.incarnation.send.iss →
        row.incarnation.ecn.timer_hold = false := fun e => (hiss_guard (hsync.2 e) e).1
    have finLt : ∀ at0 : U64, row.incarnation.send.fin = conn.Fin.Sent at0 →
        at0.val < row.incarnation.send.max.val := fun at0 h => (hfin_past hft at0 h).2
    have hlost := hlost_of_rowsInv hRows hslot
    have occLe : (0 < s'.built.plan.text.val ∨
        (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) →
        row.incarnation.send.una.val ≤ s'.built.plan.seq.val := fun occ =>
      hheld.2.1 (runsLaw laws) f_iss_una f_una_nxt f_nxt_max occ
    have nonFar : ∀ x : U64, x ≠ seq.FAR → x.val < 2 ^ 64 - 1 := fun x hx => by
      have hb := u64_le x
      have : x.val ≠ seq.FAR.val := fun e => hx (UScalar.eq_of_val_eq e)
      omega
    refine TcpLayerTopTimersRowEmitActive.retrans_timer_ge_lastSend_after_emit hft hrm0 hcore
      (by rw [hxt, hnow]) ?_ ?_ ?_ huna_max0
    · intro _ hocc hne
      change occupies tx.seg (UInt32.ofNat row.incarnation.send.una.val) = true at hocc
      have hpos0 : 0 < tx.seg.segLen := by
        unfold occupies at hocc
        rw [TcpLayerAcceptable.inRange32_eq] at hocc
        have := of_decide_eq_true hocc
        omega
      have ne : eS ≠ s'.built.plan.seq := fun e => by rw [e] at seglen; omega
      have occ := curS.end_ne.mp ne
      have hle := occLe occ
      obtain ⟨seqU, _⟩ := occupies_start hocc hseq hle (by rw [seglen]; omega)
      have seqU' : s'.built.plan.seq = row.incarnation.send.una := UScalar.eq_of_val_eq seqU
      have guard : row.ecn.timer_hold = true → row.retrans.first_handoff = .Deferred →
          s'.built.plan.seq.val < row.incarnation.send.max.val := fun hold _ =>
        hheld.1 hold (ready.cold_tx_sound (by simp [coldTx, hold])) issFree hsync.1 finLt
          f_iss_una f_una_nxt hlost occ
      have hmin := tN2 ne seqU' huna_max0 guard hne
      have hlt : row'.incarnation.timers.retransmit.val < 2 ^ 64 - 1 := nonFar _ hne
      have key : s'.clock.val + row.incarnation.rtt.rto.val ≤ row'.incarnation.timers.retransmit.val := by
        rw [umax, farV] at hmin
        omega
      rw [hnow]
      have key' : ((s'.clock.val + row.incarnation.rtt.rto.val : Nat) : Rat) ≤
          (row'.incarnation.timers.retransmit.val : Rat) := by exact_mod_cast key
      push_cast at key'
      have goal : (s'.clock.val : Rat) + (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto ≤
          (row'.incarnation.timers.retransmit.val : Rat) := by linarith
      exact goal
    · intro _ hlt hne
      by_cases hT : row.incarnation.timers.retransmit = seq.FAR
      · exfalso
        have hlt' : row'.incarnation.timers.retransmit.val < 2 ^ 64 - 1 := nonFar _ hne
        rcases harm hlt with h | h | h
        · exact h hT
        · rcases h with sat | ⟨hold, _⟩
          · rcases tA with e | e
            · exact hne (e.trans hT)
            · have sat' : seq.FAR.val ≤ s'.clock.val + max 1000 row.incarnation.rtt.rto.val := sat
              have : max 1000 row.incarnation.rtt.rto.val = row.incarnation.rtt.rto.val := by omega
              rw [this, farV] at sat'
              rw [umax, farV] at e
              omega
          · have hC : row.incarnation.timers.retransmit.val ≤ row'.incarnation.timers.retransmit.val := tC hold
            rw [hT, farV] at hC
            omega
        · rw [h] at hft; exact hft
      · exact ⟨hT, tN1 hT⟩
    · intro heq hlt'
      have hmax' : row'.incarnation.send.max.val = max eS.val row.incarnation.send.max.val := curS.max_val
      have hseq_le : s'.built.plan.seq.val ≤ row.incarnation.send.max.val := ready.plan_facts.seq_le_max
      have eSgt : row.incarnation.send.max.val < eS.val := by
        change row.incarnation.send.una.val = row.incarnation.send.max.val at heq
        change row.incarnation.send.una.val < row'.incarnation.send.max.val at hlt'
        omega
      have ne : eS ≠ s'.built.plan.seq := fun e => by rw [e] at eSgt; omega
      have occ := curS.end_ne.mp ne
      have hle := occLe occ
      change row.incarnation.send.una.val = row.incarnation.send.max.val at heq
      have seqU : s'.built.plan.seq.val = row.incarnation.send.una.val := by omega
      have hpos : 0 < tx.seg.segLen := by rw [seglen]; omega
      have hown : occupies tx.seg (UInt32.ofNat s'.built.plan.seq.val) = true := occupies_own_start hseq hpos
      rw [seqU] at hown
      refine ⟨?_, hown⟩
      unfold streamSend
      rw [hno_rst]
      have kaf : keepAliveForm (sndState inc.agreed inc.proto) tx.seg = false := by
        unfold keepAliveForm
        cases hs : tx.seg.header.flags.syn
        · cases hf : tx.seg.header.flags.fin
          · have tpos : 0 < s'.built.plan.text.val := by
              unfold Segment.segLen at hpos; rw [hs, hf, hdlen] at hpos; simpa using hpos
            have issLt : row.incarnation.send.iss.val < row.incarnation.send.max.val := by
              have := htext_acked tpos; omega
            obtain ⟨_, _, hnxt0, _⟩ := hrm0.snd_sync hft issLt
            have hq : (tx.seg.header.seq == (sndState inc.agreed inc.proto).nxt - 1) = false := by
              rw [hnxt0, hseq, seqU, heq]; exact ofNat_ne_sub_one _
            simp [hq]
          · simp
        · simp
      rw [kaf]; rfl
  case karn_sync => exact hkarn
  case stream_closed =>
    exact (TcpLayerTopStreamClosed.closures_kept_one (nm := 0) (l := []) (l' := []) (e := .sent tx more) trivial)
      hrm0.stream_closed
  -- Unconditionally untouched fields (contradict `htf`):
  case in_names | not_ended | not_awaiting_rst | not_pending_abort | no_abort_call
     | no_pending_obl | settings_reads | settings_sync | path_room =>
    cases htf
  -- Unconditionally discharged touched fields:
  case no_owed_rst =>
    dsimp only [Fld.holds, TcpLayerTopFrame.appendOwn_agreed]
    rw [hproto']; exact no_owed_rst_snoc_sent inc.agreed inc.proto tx hno_rst hrm0.no_owed_rst
  case sent_le_now =>
    dsimp only [Fld.holds]
    rw [hproto', hcore.now_eq]
    intro t ht
    unfold bytesSent
    rw [TcpLayerTopTimersSendRfc.txs_snoc_sent, List.filter_append, List.map_append, List.sum_append,
      List.filter_append, List.map_append, List.sum_append]
    have h1 := hrm0.sent_le_now t ht
    unfold bytesSent at h1
    rw [h1]
    have hle1 : tx.t ≤ t := by rw [hxt, ← hnow]; exact ht
    have hle2 : tx.t ≤ row.now.val := by rw [hxt, ← hnow]
    simp [hle1, hle2]
  case pair_eq =>
    intro _; dsimp only [conn.Conn.ends, TcpLayerTopFrame.appendOwn_pair]
    rw [hcore.ends_eq]; exact hrm0.pair_eq hft
  case listening_eq =>
    dsimp only [Fld.holds]
    have hlc := (hobs' .calls (by decide)).1
    have hl0 := hrm0.listening_eq
    have hl0_f : listening (entries inc.log) = false := by
      rw [hl0]; cases hs : row.state <;> simp [HasFourTuple, hs] at hft ⊢
    have h1 : listening (entries inc2.log) = false := hlc.trans hl0_f
    rw [h1]
    cases hs : row'.state <;> simp [HasFourTuple, hs] at hft' ⊢
  case listen_sync =>
    intro hl'; exact absurd hl' hnl'
  case syn_recv_passive =>
    intro hsr'
    obtain ⟨hsr, hre⟩ := hsr_imp hsr'
    dsimp only [conn.Conn.opened]
    rw [hproto', hcore.opened_eq, hre]
    have hpo : passiveOpen (inc.proto ++ [.sent tx]) = passiveOpen inc.proto := by
      unfold passiveOpen
      rw [TcpLayerTopTimersSendRfc.peerSyn_snoc_sent]
    rw [hpo]; exact hrm0.syn_recv_passive hsr
  case syn_recv_reopened =>
    intro hsr' hreo
    obtain ⟨hsr, hre⟩ := hsr_imp hsr'
    rw [hre]; exact hrm0.syn_recv_reopened hsr hreo
  case syn_recv_not_resumed =>
    intro hsr'
    exact hrm0.syn_recv_not_resumed (hsr_imp hsr').1
  case syn_recv_listen_carried =>
    intro hsr' hop' hftw'
    obtain ⟨hsr, hre⟩ := hsr_imp hsr'
    dsimp only [conn.Conn.opened] at hop'
    rw [hcore.opened_eq] at hop'
    rw [hre] at hftw'
    have hns : phase inc.agreed inc.proto ≠ .start := by
      have hp := hrm0.phase_eq
      rw [hp]; unfold rowPhase; rw [hsr]; intro h; cases h
    have hlc_eq : listenCarried inc2.agreed inc2.log = listenCarried inc.agreed inc.log := by
      dsimp only [inc2, TcpLayerTopFrame.appendOwn_agreed]
      rw [hlog']
      apply listenCarried_snoc_sent_ne_start inc.agreed inc.log tx more
      rw [TcpLayerTopHandshakeSynRecvRstObsEnd.entries_snoc_sent,
        TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent]
      exact phase_ne_start_snoc_sent inc.agreed inc.proto tx hns
    have hawaits := hobs' .awaits (by decide)
    simp only [Obs.Kept, TcpLayerTopFrame.keptOf] at hawaits
    dsimp only [Fld.holds, conn.Conn.ends, TcpLayerTopFrame.appendOwn_start]
    rw [hlc_eq, hawaits, hcore.bound_eq, hcore.ends_eq]
    exact hrm0.syn_recv_listen_carried hsr hop' hftw'
  case agreed_scaling_sync =>
    intro _ hnss'
    dsimp only [conn.Conn.agreed]
    rw [hproto', TcpLayerTopTimersSendRfc.peerSyns_snoc_sent, hcore.agreed_eq]
    exact hrm0.agreed_scaling_sync hft (fun h => hnss' (hss_iff.mpr h))
  case live_sync =>
    intro _
    have hlive := (hobs' .live (by decide)).2.2.2.2
    have hcalls := (hobs' .calls (by decide)).2.1
    exact ⟨hlive (hrm0.live_sync hft).1, fun hss' => hcalls.trans ((hrm0.live_sync hft).2 (hss_iff.mp hss'))⟩
  case fin_called_iff =>
    intro _
    have hcl := (hobs' .calls (by decide)).2.2.1
    dsimp only [conn.Conn.send]
    rw [hcl, hpost.fin_eq]
    by_cases hfb : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
    · rw [hfb]; simp only [↓reduceIte]
      have hbit0 : s'.built.plan.flags.val.testBit 0 = true := by rw [hbit0_iff]; exact hfb
      have howed : row.incarnation.send.fin ≠ conn.Fin.None := (hfinOk hbit0).1
      exact ⟨fun _ => (hrm0.fin_called_iff hft).mp howed, fun _ h => by cases h⟩
    · have hff0 : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
        Bool.eq_false_iff.mpr hfb
      rw [hff0]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact hrm0.fin_called_iff hft
  case fin_in_closing =>
    intro hcl'
    dsimp only [conn.Conn.send]
    rw [hpost.fin_eq]
    by_cases hfb : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
    · rw [hfb]; simp only [↓reduceIte]; intro h; cases h
    · have hff0 : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
        Bool.eq_false_iff.mpr hfb
      have hst_eq : row'.state = row.state := by
        change row'.incarnation.state = row.incarnation.state
        rw [hpost.state_eq, hff0]; rfl
      rw [hff0]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hst_eq] at hcl'
      exact hrm0.fin_in_closing hcl'
  case fin_sent_iff =>
    intro _
    dsimp only [conn.Conn.send]
    rw [hproto', TcpLayerTopTimersSendRfc.ourFinSeq_snoc_sent, hpost.fin_eq, hfin_bit, hno_rst, hbit0_iff]
    simp only [Bool.not_false, Bool.and_true]
    by_cases hfb : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
    · rw [hfb]; simp only [↓reduceIte]
      have hbit0 : s'.built.plan.flags.val.testBit 0 = true := by rw [hbit0_iff]; exact hfb
      have ⟨howed, hbit1, huna_le, _, _⟩ := hfinOk hbit0
      have hfinseq : finSeqOf tx.seg = UInt32.ofNat (s'.built.plan.seq.val + s'.built.plan.text.val) := by
        unfold finSeqOf Segment.segLen
        rw [hdlen, hsyn_bit, hbit1, hfin_bit, hbit0, hseq]
        simp [UInt32.ofNat_add]
      have hat_val : (UScalar.mk (ty := .U64) (BitVec.ofNat 64 (s'.built.plan.seq.val + s'.built.plan.text.val))).val =
          s'.built.plan.seq.val + s'.built.plan.text.val := by
        change (BitVec.ofNat 64 (s'.built.plan.seq.val + s'.built.plan.text.val)).toNat = _
        rw [BitVec.toNat_ofNat]
        have hlt : s'.built.plan.seq.val + s'.built.plan.text.val < 2 ^ 64 := by
          have h64 : end1.val < 2 ^ 64 := by simpa [UScalarTy.numBits] using end1.hBounds
          have hev := hcur.end_val
          omega
        exact Nat.mod_eq_of_lt hlt
      refine ⟨fun at' h => ?_, fun h => by rcases h with h | h <;> cases h⟩
      obtain rfl := conn.Fin.Sent.inj h
      rw [hat_val, hfinseq]
      cases hf0 : row.incarnation.send.fin with
      | None => exact absurd hf0 howed
      | Queued =>
        rw [(hrm0.fin_sent_iff hft).2 (Or.inr hf0)]; rfl
      | Sent at0 =>
        rw [(hrm0.fin_sent_iff hft).1 at0 hf0]
        simp only [Option.some_or, Option.some.injEq]
        rw [hfin_resent_at at0 hf0 hbit0]
    · have hff0 : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
        Bool.eq_false_iff.mpr hfb
      rw [hff0]; simp only [Bool.false_eq_true, ↓reduceIte, Option.or_none]
      exact hrm0.fin_sent_iff hft
  case unsent_syn_no_syns =>
    intro _ hmeq
    dsimp only [conn.Conn.send] at hmeq
    rw [hcur.max_val, hcore.send_iss_eq] at hmeq
    have hmeq0 : row.incarnation.send.max.val = row.incarnation.send.iss.val := by omega
    have hsyn_f : tx.seg.isSyn = false := by
      unfold Segment.isSyn
      rw [hsyn_bit]
      by_contra ht
      have hb1 : s'.built.plan.flags.val.testBit 1 = true := Bool.eq_true_of_not_eq_false ht
      obtain ⟨hseq_iss, _, _⟩ := hff.syn_at_iss hb1
      have hs_b : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true := by
        rw [← hbit1_iff]; exact hb1
      have hev := hcur.end_val
      rw [hseq_iss, hs_b] at hev; simp only [↓reduceIte] at hev
      omega
    rw [hproto', TcpLayerTopTimersSendRfc.ourSyns_snoc_sent, hsyn_f,
      TcpLayerTopInv.peerSyn_snoc_nonRx_keep _ _ (fun _ h => by cases h)]
    obtain ⟨hns0, hmw0, hwu0⟩ := hrm0.unsent_syn_no_syns hft hmeq0
    refine ⟨by simpa using hns0, ?_, ?_⟩
    · show row'.incarnation.send.max_window.val = _
      rw [hcore.send_max_window_eq]; exact hmw0
    · show WndUnsetSync row'.incarnation.send.wl1 row'.incarnation.recv.irs
        row'.incarnation.send.wl2 row'.incarnation.send.iss _ none
      rw [hcore.send_wl1_eq, hcore.recv_irs_eq, hcore.send_wl2_eq, hcore.send_iss_eq]
      exact hwu0
  case rcv_sync =>
    exact rcv_sync_after_emit hrm0 hcore hpost hloc hno_rst hack_iff hack_val hwin_le hedge_lt' hearly_fin
  case rx_ack_window_sync =>
    intro _
    have hrx : ((rxs (inc.proto ++ [.sent tx])).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)) =
        ((rxs inc.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)) := by
      rw [TcpLayerTopTimersSendRfc.rxs_snoc_sent]
    dsimp only [Fld.holds, conn.Conn.has_rx_ack_window, conn.Conn.last_rx_ack_window]
    simp only [show (Inc.appendOwn inc [.entry (.sent tx more)]).proto = inc.proto ++ [.sent tx] from hproto',
      hrx, hcore.has_rx_ack_window_eq, hcore.last_rx_ack_window_eq]
    simpa only [conn.Conn.has_rx_ack_window, conn.Conn.last_rx_ack_window] using hrm0.rx_ack_window_sync hft
  case rx_urgent_sync =>
    intro _ hnss' hrf'
    have hrc : rcvUpOffset inc.agreed (inc.proto ++ [.sent tx]) = rcvUpOffset inc.agreed inc.proto := by
      unfold rcvUpOffset
      rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hrs_eq : receivedStream (entries inc2.log) = receivedStream (entries inc.log) := by
      rw [hentries']; unfold receivedStream; congr 1; rw [List.filterMap_append]; exact List.append_nil _
    dsimp only [Fld.holds, TcpLayerTopFrame.appendOwn_agreed, conn.Conn.recv, conn.Conn.recv_cold] at hrf' ⊢
    rw [hcore.recv_fin_eq] at hrf'
    rw [hproto', hrc, hrs_eq, hcore.recv_cold_eq, hcore.recv_urgent_eq, hcore.recv_irs_eq]
    exact hrm0.rx_urgent_sync hft (fun h => hnss' (hss_iff.mpr h)) hrf'
  case rx_urgent_floor =>
    intro _ hnss' hrf'
    have hrc : rcvUpOffset inc.agreed (inc.proto ++ [.sent tx]) = rcvUpOffset inc.agreed inc.proto := by
      unfold rcvUpOffset
      rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hrs_eq : receivedStream (entries inc2.log) = receivedStream (entries inc.log) := by
      rw [hentries']; unfold receivedStream; congr 1; rw [List.filterMap_append]; exact List.append_nil _
    dsimp only [Fld.holds, TcpLayerTopFrame.appendOwn_agreed, conn.Conn.recv, conn.Conn.recv_cold] at hrf' ⊢
    rw [hcore.recv_fin_eq] at hrf'
    rw [hproto', hrc, hrs_eq, hcore.recv_cold_eq, hcore.recv_urgent_eq, hcore.recv_irs_eq]
    exact hrm0.rx_urgent_floor hft (fun h => hnss' (hss_iff.mpr h)) hrf'
  case agreed_sync =>
    intro _ hnss'
    have hnss : row.state ≠ .SynSent := fun h => hnss' (hss_iff.mpr h)
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hrm0.agreed_sync hft hnss
    dsimp only [conn.Conn.agreed, conn.Conn.ends, TcpLayerTopFrame.appendOwn_agreed]
    rw [hcore.agreed_eq, hcore.ends_eq, hproto', TcpLayerTopTimersSendRfc.established_snoc_sent]
    refine ⟨a1, a2, a3, a4, a5, fun hest hcross' => ?_⟩
    have hsyn_f : tx.seg.isSyn = false := by
      unfold Segment.isSyn
      rw [hsyn_bit]
      by_contra h1
      have hb1 : s'.built.plan.flags.val.testBit 1 = true := by
        cases h : s'.built.plan.flags.val.testBit 1 with
        | true => rfl
        | false => exact absurd h h1
      rcases hff.syn_only_at_unacked hb1 with hss | hni
      · exact hnss hss
      · have hiss_lt_una : row.incarnation.send.iss.val < row.incarnation.send.una.val := by
          unfold established at hest
          simp only [Bool.and_eq_true] at hest
          have hlt_max : row.incarnation.send.iss.val < row.incarnation.send.max.val := by
            by_contra hge
            have heq : row.incarnation.send.max.val = row.incarnation.send.iss.val := by omega
            have hnil := (hrm0.unsent_syn_no_syns hft heq).1
            have hsf0 := (sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto hnil).2
            rw [hsf0] at hest; cases hest.2
          have hsa := (hrm0.snd_sync hft hlt_max).2.2.2.1
          rw [hest.2] at hsa
          exact of_decide_eq_true hsa.symm
        have : row.incarnation.send.next.val = row.incarnation.send.iss.val := congrArg UScalar.val hni
        omega
    have hos_eq : ourSyns (inc.proto ++ [.sent tx]) = ourSyns inc.proto := by
      rw [TcpLayerTopTimersSendRfc.ourSyns_snoc_sent, hsyn_f]; simp
    have hcr_eq : crossingSyns (inc.proto ++ [.sent tx]) = crossingSyns inc.proto := by
      unfold crossingSyns; rw [hos_eq, TcpLayerTopTimersSendRfc.rxs_snoc_sent]
    have hcs_eq : crossingOptionsSettled (inc.proto ++ [.sent tx]) = crossingOptionsSettled inc.proto := by
      unfold crossingOptionsSettled
      have hcas : crossingAckSeen (inc.proto ++ [.sent tx]) = crossingAckSeen inc.proto := by
        have hnis : tx.seg.isInitialSyn = false := by
          unfold Segment.isInitialSyn; unfold Segment.isSyn at hsyn_f; simp [hsyn_f]
        exact TcpProtoSpec.Progress.crossingAckSeen_snoc_sent _ tx hnis
      rw [hcas, hos_eq, TcpLayerTopTimersSendRfc.peerSyns_snoc_sent]
    rw [hcr_eq] at hcross'; rw [hcs_eq]; exact a6 hest hcross'
  case receive_mss_ok =>
    intro _; dsimp only [conn.Conn.agreed]; rw [hcore.agreed_eq]; exact hrm0.receive_mss_ok hft
  case syn_unacked_no_text =>
    intro _ hui' hfw1'
    dsimp only [conn.Conn.send] at hui'
    rw [hcore.send_una_eq, hcore.send_iss_eq] at hui'
    rw [hcore.send_buffer_eq]
    rcases hcore.state_step with e | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, e2⟩
    · exact hrm0.syn_unacked_no_text hft hui' (e.symm.trans hfw1')
    · -- `row.state = .SynReceived → row'.state = .FinWait1` (only when FIN bit is set!)
      have hfb : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true := by
        by_contra hnf
        have hff0 : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
          Bool.eq_false_iff.mpr hnf
        have hs := hpost.state_eq; rw [hff0] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
        change row'.incarnation.state = .FinWait1 at hfw1'
        rw [hfw1', e1] at hs; cases hs
      exact hsr_fin_buf e1 hui' (by rw [hbit0_iff]; exact hfb)
    · -- `row.state = .Established` contradicts `hui' : una = iss` via `syn_una_iss_sync`!
      exfalso
      rcases (hRows.syn_una_iss_sync at_ row hslot hft).2 hui' with h | h | h | h <;>
        (change row.incarnation.state = _ at h; rw [e1] at h; cases h)
    · change row'.incarnation.state = .FinWait1 at hfw1'; rw [e2] at hfw1'; cases hfw1'
  case early_fin_below_edge =>
    intro _ hrf'
    have hrf0 : row.recv.fin = false := by
      dsimp only [conn.Conn.recv] at hrf' ⊢
      rw [hcore.recv_fin_eq] at hrf'
      exact hrf'
    rcases hrm0.early_fin_below_edge hft hrf0 with h | ⟨hns, h⟩
    · left
      dsimp only [conn.Conn.recv_cold] at h ⊢
      rw [hcore.recv_cold_eq]
      exact h
    · right
      refine ⟨fun hs => hns (hss_iff.mp hs), ?_⟩
      dsimp only [conn.Conn.recv_cold, conn.Conn.recv] at h ⊢
      rw [hcore.recv_cold_eq]
      omega
  case syn_unacked_fin_sent =>
    intro _ hui' hst'
    dsimp only [conn.Conn.send] at hui' ⊢
    rw [hcore.send_una_eq, hcore.send_iss_eq] at hui'
    rw [hpost.fin_eq]
    split
    · intro h; cases h
    · rename_i hnf
      have hs := hpost.state_eq
      simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hs
      have hst : row.state = .FinWait1 ∨ row.state = .Closing := by
        change row.incarnation.state = _ ∨ row.incarnation.state = _
        rw [← hs]; exact hst'
      exact hrm0.syn_unacked_fin_sent hft hui' hst
  case syn_ack_peer_sync =>
    intro _ hst' hui'
    dsimp only [conn.Conn.send, conn.Conn.recv] at hui' ⊢
    rw [hcore.send_una_eq, hcore.send_iss_eq] at hui'
    rw [hproto', TcpLayerTopTimersSendRfc.peerSyn_snoc_sent, hcore.recv_next_eq]
    have hst : row.state = .SynReceived := by
      rcases hcore.state_step with e | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨_, e2⟩
      · exact e.symm.trans hst'
      · exact e1
      · exfalso
        rcases (hRows.syn_una_iss_sync at_ row hslot hft).2 hui' with h | h | h | h <;>
          (change row.incarnation.state = _ at h; rw [e1] at h; cases h)
      · change row'.incarnation.state = _ at hst'; rw [e2] at hst'; cases hst'
    exact hrm0.syn_ack_peer_sync hft hst hui'
  case ecn_setup_syn_ack =>
    intro _ hecn' hui'
    dsimp only [conn.Conn.agreed, conn.Conn.send] at hecn' hui'
    rw [hcore.agreed_eq] at hecn'; rw [hcore.send_una_eq, hcore.send_iss_eq] at hui'
    rw [hproto', TcpLayerTopTimersSendRfc.peerSyns_snoc_sent]
    exact hrm0.ecn_setup_syn_ack hft hecn' hui'
  case urgent_sync =>
    intro _
    dsimp only [TcpLayerTopFrame.appendOwn_agreed, conn.Conn.send_cold, conn.Conn.send]
    rw [hentries', hproto', TcpLayerTopHandshakeSynRecvRstObsEnd.urgentEndOffset_snoc_sent,
      ackedStreamOffset_snoc_sent, hcore.send_cold_urgent_eq, hcore.send_cold_urgent_active_eq,
      hcore.send_iss_eq]
    exact hrm0.urgent_sync hft
  case ack_timer_unacked =>
    intro _ hnss' hta'
    dsimp only [conn.Conn.timers, conn.Conn.recv] at hta' ⊢
    by_cases ha : (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8
    · exact absurd (hpost.ack_set ha).2.2.1 hta'
    · obtain ⟨_, _, hta_eq, hun_eq, _⟩ := hpost.ack_clear (Classical.not_not.mp ha)
      rw [hta_eq] at hta'; rw [hun_eq]
      exact hrm0.ack_timer_unacked hft (fun h => hnss' (hss_iff.mpr h)) hta'
  case syn_probe_unanswered =>
    intro _ hui'
    dsimp only [conn.Conn.send, conn.Conn.probe_answered] at hui' ⊢
    rw [hcore.send_una_eq, hcore.send_iss_eq] at hui'
    cases hpa : row'.incarnation.probe_answered
    · rfl
    · have := hpost.probe_answered_le hpa
      have h0 := hrm0.syn_probe_unanswered hft hui'
      change row.incarnation.probe_answered = .No at h0
      rw [h0] at this; cases this
  case tw_una_max =>
    intro htw'
    have htw : row.state = .TimeWait := htw_iff.mp htw'
    have hum0 := hrm0.tw_una_max htw
    obtain ⟨htxt0, hsf0⟩ := hff.tw_ack_only htw
    have heq_end : end1.val = s'.built.plan.seq.val := by
      rw [hcur.end_val, htxt0, hsf0]; simp
    have hsq : s'.built.plan.seq.val ≤ row.incarnation.send.max.val := ready.plan_facts.seq_le_max
    refine ⟨UScalar.eq_of_val_eq (by
      dsimp only [conn.Conn.send]; rw [hcore.send_una_eq, hcur.max_val]
      have h1 : row.incarnation.send.una.val = row.incarnation.send.max.val := congrArg UScalar.val hum0
      omega), ?_⟩
    dsimp only [conn.Conn.keep_alive_owed]
    exact hpost.keep_alive_owed_no (hrm0.tw_probe_clear htw)
  case tw_retransmit_clear =>
    intro htw'
    have htw : row.state = .TimeWait := htw_iff.mp htw'
    obtain ⟨htxt0, hsf0⟩ := hff.tw_ack_only htw
    have hret0 : row.timers.retransmit = seq.FAR := hrm0.tw_retransmit_clear htw
    have heq_end : end1 = s'.built.plan.seq := UScalar.eq_of_val_eq (by
      rw [hcur.end_val, htxt0, hsf0]; simp)
    dsimp only [conn.Conn.timers] at hret0 ⊢
    exact (hpost.retransmit_kept_empty heq_end).trans hret0
  case rto_sync =>
    exact rto_sync_after_emit hrm0 hcore
  case last_send_rto =>
    exact last_send_rto_after_emit hrm0 hcore hcur ready.plan_facts.seq_le_max hseq_ge
      (le_trans f_iss_una (le_trans f_una_nxt f_nxt_max)) ready.una_max (span_of_room f_max_span) hend_span
      hseq hdlen hsyn_bit hfin_bit
  case send_buf_bytes =>
    intro _
    have hss_eq : sendStream (entries inc2.log) = sendStream (entries inc.log) := by
      rw [hentries']; unfold sendStream; congr 1; rw [List.filterMap_append]; exact List.append_nil _
    have hts_eq : textStart row' = textStart row := by
      unfold textStart; dsimp only [conn.Conn.send]; rw [hcore.send_una_eq, hcore.send_iss_eq]
    have hfa_eq : (match row'.send.fin with | .Sent at' => if at'.val < row'.send.una.val then 1 else 0 | _ => 0) =
        (match row.send.fin with | .Sent at' => if at'.val < row.send.una.val then 1 else 0 | _ => 0) := by
      dsimp only [conn.Conn.send]
      rw [hcore.send_una_eq, hpost.fin_eq]
      by_cases hfb : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
      · rw [hfb]; simp only [↓reduceIte]
        have hbit0 : s'.built.plan.flags.val.testBit 0 = true := by rw [hbit0_iff]; exact hfb
        have ⟨_, _, huna_le, _, _⟩ := hfinOk hbit0
        have hat_val : (UScalar.mk (ty := .U64) (BitVec.ofNat 64 (s'.built.plan.seq.val + s'.built.plan.text.val))).val =
            s'.built.plan.seq.val + s'.built.plan.text.val := by
          change (BitVec.ofNat 64 (s'.built.plan.seq.val + s'.built.plan.text.val)).toNat = _
          rw [BitVec.toNat_ofNat]
          have hlt : s'.built.plan.seq.val + s'.built.plan.text.val < 2 ^ 64 := by
            have h64 : end1.val < 2 ^ 64 := by simpa [UScalarTy.numBits] using end1.hBounds
            have hev := hcur.end_val
            omega
          exact Nat.mod_eq_of_lt hlt
        rw [hat_val]
        have hnot_lt : ¬ (s'.built.plan.seq.val + s'.built.plan.text.val < row.incarnation.send.una.val) := by omega
        simp only [hnot_lt, ↓reduceIte]
        cases hf0 : row.incarnation.send.fin with
        | None | Queued => rfl
        | Sent at0 =>
          have hge := hff.fin_sent_at_ge hbit0 at0 hf0
          have hnot_lt0 : ¬ (at0.val < row.incarnation.send.una.val) := by omega
          simp [hnot_lt0]
      · have hff0 : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
          Bool.eq_false_iff.mpr hfb
        rw [hff0]; rfl
    have h0 := hrm0.send_buf_bytes hft
    dsimp only [Fld.holds, conn.Conn.send] at h0 ⊢
    rw [hss_eq, hts_eq, hcore.send_buffer_eq, hcore.send_iss_eq, hcore.send_una_eq]
    have hfa_eq' : (match row'.incarnation.send.fin with | .Sent at' => if at'.val < row.incarnation.send.una.val then 1 else 0 | _ => 0) =
        (match row.incarnation.send.fin with | .Sent at' => if at'.val < row.incarnation.send.una.val then 1 else 0 | _ => 0) := by
      dsimp only [conn.Conn.send] at hfa_eq; rw [hcore.send_una_eq] at hfa_eq; exact hfa_eq
    rcases h0 with ⟨h0a, h0b⟩
    have hfin_eq : (match row'.incarnation.send.fin with | .Sent at' => if at'.val < row.incarnation.send.una.val then 1 else 0 | _ => 0) =
        (match row.incarnation.send.fin with | .Sent at' => if at'.val < row.incarnation.send.una.val then 1 else 0 | _ => 0) := hfa_eq'
    cases hf' : row'.incarnation.send.fin <;> cases hf : row.incarnation.send.fin <;>
      simp only [hf', hf] at hfin_eq h0a h0b ⊢
    all_goals
      try rw [hfin_eq]
      exact ⟨h0a, h0b⟩
  case recv_buf_bytes =>
    intro _ hnss'
    have hrs_eq : receivedStream (entries inc2.log) = receivedStream (entries inc.log) := by
      rw [hentries']; unfold receivedStream; congr 1; rw [List.filterMap_append]; exact List.append_nil _
    have hrcvd : rcvdData inc.agreed (inc.proto ++ [.sent tx]) = rcvdData inc.agreed inc.proto := by
      unfold rcvdData; rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.map_append, List.sum_append]; simp
    have hacc : acceptedBytes inc.agreed (inc.proto ++ [.sent tx]) = acceptedBytes inc.agreed inc.proto := by
      unfold acceptedBytes; rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hpo : peerOctets inc.agreed (inc.proto ++ [.sent tx]) = peerOctets inc.agreed inc.proto :=
      congrArg RecvOctets.stream (recvOctets_snoc_sent_of_eq inc.agreed inc.proto tx
        (emitSendLocal_receiveState_snoc inc.agreed inc.proto row s'.built.plan.seq tx hloc))
    dsimp only [Fld.holds, TcpLayerTopFrame.appendOwn_agreed, conn.Conn.recv, conn.Conn.recv_cold]
    rw [hproto', hrs_eq, hrcvd, hacc, hpo, hcore.recv_buffer_eq, hcore.recv_next_eq, hcore.recv_fin_eq, hcore.recv_irs_eq,
      hcore.recv_cold_eq]
    exact hrm0.recv_buf_bytes hft (fun h => hnss' (hss_iff.mpr h))
  case recv_early_bytes =>
    intro _ hnss'
    have hacc : acceptedBytes inc.agreed (inc.proto ++ [.sent tx]) = acceptedBytes inc.agreed inc.proto := by
      unfold acceptedBytes; rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hro : recvOctets inc.agreed (inc.proto ++ [.sent tx]) = recvOctets inc.agreed inc.proto :=
      recvOctets_snoc_sent_of_eq inc.agreed inc.proto tx
        (emitSendLocal_receiveState_snoc inc.agreed inc.proto row s'.built.plan.seq tx hloc)
    dsimp only [Fld.holds, TcpLayerTopFrame.appendOwn_agreed, conn.Conn.recv]
    rw [hproto', hacc, hro, hcore.early_eq, hcore.recv_buffer_eq, hcore.recv_next_eq, hcore.recv_irs_eq]
    exact hrm0.recv_early_bytes hft (fun h => hnss' (hss_iff.mpr h))
  case early_above_next =>
    intro _
    dsimp only [conn.Conn.recv]
    rw [hcore.early_eq, hcore.recv_next_eq]
    exact hrm0.early_above_next hft
  case kept_fin_backed =>
    intro _ hks'
    rw [hkf] at hks'
    dsimp only [conn.Conn.recv_cold]
    rw [hcore.early_eq, hcore.recv_cold_eq]
    exact hrm0.kept_fin_backed hft hks'

end TouchedFields

#print axioms emit_win_le_nonSyn
#print axioms emit_win_le

#print axioms emit_crossingSyns_of_snoc

#print axioms rowMatchesInc_after_emit_of_minimal

end TcpLayerTopTimersRowEmitResidual
