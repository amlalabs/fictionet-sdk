import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Row
import TcpLayer.Lemmas.Row.PeerFinSynAcked
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Row.Emit.Active.WrittenEqAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowMatchesIncAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowSackCongAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PlanFlags.PlanAckFlagFacts
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentAckStep
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentPostSpec
import TcpLayer.Lemmas.Timers.Rto.Rfc.DeferredSynR2Readback
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Lemmas.Cookie.Tag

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
open TcpLayerTopRowsInvPlus (RecordsInv RowRecords RowsInvPlus TcpTopInvPlus
  recordsInv_after)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len)
open TcpLayerTopTimersBurstSent (PlanFacts SentCursor sent_cursor sent_retransmit_timer
  sent_retransmit_armed sent_retransmit_armed_of_finite_hold sent_established_fin_frame)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry)
open TcpLayerTopTimersSendEndpoint (SentEndpointObl)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved emitChangedParts rowSendMore emitCallsEvs
  AuxTraceChainOk prepare_row_origin_spec emit_row_exec_spec emit_row_wire_spec)
open TcpLayerTopTimersRowEmitInputs (emitSendLocal emitSendLocal_held_ok
  emitSendLocal_receiveState_snoc emitSendLocal_window_syn emitSendLocal_window_nonSyn
  write_ports_rst_and_data emit_ports_from_pair emit_open_local_addr emit_ipFields_of_routeFree
  emit_ipFields_of_kept emit_open_source_sel_of_no_wildcard emit_locAddr_of_consistent
  emit_finAfter_obl emit_isn_non_first_syn emit_isn_seated_at_clock emit_sendUrg_of_inactive
  emit_sentObl_nonStream reopenOkUntimed_snoc_sent_opened emitAuxNil emitBaseKeptObs
  emit_obs_kept_base sentCore_four_not_tw rowPathCong_after_emit
  rowSackCong_after_emit recordsInv_after_emit)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section TouchedFields

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! # TcpLayerTopTimersRowEmitResidual: RowMatchesInc after the emit from the minimal residual -/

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
    (hrm0 : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hcore : SentCorePreserved row row')
    (hsyn_sack : tx.seg.isSyn = true → row.agreed.sack = conn.Sack.On →
      tx.seg.hasSackPermitted = true) :
    Fld.holds deviceMtu lwB lwE l' nm row' (Inc.appendOwn inc [.entry (.sent tx more)]) .agreed_sack_sync := by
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
theorem keepAliveForm_facts {st : SndState} {sg : Segment}
    (h : keepAliveForm st sg = true) :
    st.synAcked = true ∧ st.una = st.nxt ∧ sg.header.seq = st.nxt - 1 := by
  unfold keepAliveForm at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2, h.1.2⟩

/-- Bit 4 of a flag byte is the `ACK` mask: a set bit 4 makes `flags &&& ACK` nonzero. -/
theorem and_ack_ne_zero_of_bit4 {f : U8} (h : f.val.testBit 4 = true) :
    (f &&& arrive.ACK) ≠ 0#u8 := by
  have hm : arrive.ACK.val = 2 ^ 4 := arrive.ACK_val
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
    (hrm0 : RowMatchesInc deviceMtu lwB lwE l nm row inc)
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
    have hs2 : arrive.SYN.val = 2 ^ 1 := arrive.SYN_val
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
    (hrm0 : RowMatchesInc deviceMtu lwB lwE l nm row inc)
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
    (hrm0 : RowMatchesInc deviceMtu lwB lwE l nm row inc)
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

variable {M Bf Rn Rw Ow : Type}

/-- `state_sync` after `Layer.emit` (`state_sync_after_emit`), its premises from the prepared
plan: the FIN bit moves the state as `SentPost.state_eq` says; a FIN-bearing plan has no SYN,
starts at or past SND.UNA and ends within `hend_span` of it (`FinOk`, `SentCursor`), was
called for (`FinOk`), is not planned in SYN-SENT (`synSent_only`), TIME-WAIT
(`occupied_not_time_wait`) or FIN-WAIT-2 (our FIN is acknowledged there, `hfw2`, and a FIN
goes again only at its own position or past SND.NXT, `fin_sent_at_ge`); the peer's FIN is not
taken in SYN-RECEIVED (`synRecv_recv_fin_false`), ESTABLISHED (`est_recv_fin`) or FIN-WAIT-1,
and is in CLOSE-WAIT (`RecvFinState`). -/
theorem emit_touched_state_sync
   {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
    {at_ : Usize} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {tx : Tx} {more : SendMore} {end1 : U64}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s' cs l)
    (hslot : SlotSome mem s' at_ row)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len)
    (hfinOk : TcpLayerSegmentFin.FinOk row s'.built.plan)
    (hcur : SentCursor row s'.built.plan row' end1)
    (hpost : SentPost (bufLaw laws) row row' s'.built s'.clock end1)
    (hff : PlanFlagFacts row s'.built.plan)
    (hrm0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hloc : tx.loc = emitSendLocal inc.agreed inc.proto row s'.built.plan.seq tx.seg)
    (hno_rst : tx.seg.header.flags.rst = false)
    (hseq : tx.seg.header.seq = UInt32.ofNat s'.built.plan.seq.val)
    (hdlen : tx.seg.data.length = s'.built.plan.text.val)
    (hsyn_bit : tx.seg.header.flags.syn = s'.built.plan.flags.val.testBit 1)
    (hfin_bit : tx.seg.header.flags.fin = s'.built.plan.flags.val.testBit 0)
    (hbit0_iff : s'.built.plan.flags.val.testBit 0 =
      (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8))
    (hend_span : end1.val - row.incarnation.send.una.val ≤ 1073741826)
    {staleOffer : Nat → List (Option Bool)} {handedOff : Bool}
    (htr0 : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key
      (rowNet row.ends.network) 0 tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened
      staleOffer handedOff (cookie := inc.own.any Ev.isRebuilt))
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
    Fld.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ row) row'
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

/-- The segment's length is the plan's sequence extent (`SentCursor.end_val`). -/
theorem segLen_eq_end {B E : Type} {c c1 : conn.Conn B E} {pl : output.Plan} {e : U64}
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
      have : arrive.SYN.val = 2 ^ 1 := arrive.SYN_val
      rw [this, Nat.and_two_pow, hb]; rfl
    · symm; apply bne_iff_ne.mpr; intro h0
      have hs0 := (syn_fin_syn_eq _).mp h0
      have hv := congrArg UScalar.val hs0; rw [UScalar.val_and] at hv
      have : arrive.SYN.val = 2 ^ 1 := arrive.SYN_val
      rw [this, Nat.and_two_pow, hb] at hv; simp at hv
  have hf_iff : pl.flags.val.testBit 0 = (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) := by
    cases hb : pl.flags.val.testBit 0
    · symm; apply Bool.eq_false_iff.mpr; intro hne
      apply bne_iff_ne.mp hne; apply (syn_fin_fin_eq _).mpr
      apply UScalar.eq_of_val_eq; rw [UScalar.val_and]
      have : arrive.FIN.val = 2 ^ 0 := arrive.FIN_val
      rw [this, Nat.and_two_pow, hb]; rfl
    · symm; apply bne_iff_ne.mpr; intro h0
      have hf0 := (syn_fin_fin_eq _).mp h0
      have hv := congrArg UScalar.val hf0; rw [UScalar.val_and] at hv
      have : arrive.FIN.val = 2 ^ 0 := arrive.FIN_val
      rw [this, Nat.and_two_pow, hb] at hv; simp at hv
  rw [hs_iff, hf_iff]; omega

/-- A segment at `s` that occupies the position `u ≤ s`, within half the sequence space,
starts at `u`. -/
theorem occupies_start {seg : TcpProtoSpec.Segment} {s u : Nat}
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
theorem occupies_own_start {seg : TcpProtoSpec.Segment} {s : Nat}
    (hseq : seg.header.seq = UInt32.ofNat s) (hpos : 0 < seg.segLen) :
    occupies seg (UInt32.ofNat s) = true := by
  unfold occupies
  rw [TcpLayerAcceptable.inRange32_eq, hseq]
  simp only [UInt32.toNat_ofNat', decide_eq_true_eq]
  omega

theorem u64_le (x : U64) : x.val ≤ 2 ^ 64 - 1 := by
  have h64 : x.val < 2 ^ 64 := by simpa [UScalarTy.numBits] using x.hBounds
  omega

theorem ofNat_ne_sub_one (m : Nat) :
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

/-- `RowMatchesInc.ts_sync` across `Layer.emit`, for any events appended to the
calls log: `ts_sync_after_emit` fed from the sent row (`SentPost.ts_sent`), the
held-below byte room (`HeldBelow`) and the SYN-SENT stamps (`hstamps_ss`). -/
theorem ts_sync_of_emit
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
    (hrm0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (hxt : tx.t = s'.clock.val)
    (hno_rst : tx.seg.header.flags.rst = false)
    (hdlen : tx.seg.data.length = s'.built.plan.text.val)
    (hack_iff : tx.seg.header.flags.ack = true ↔ (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8)
    (hack_val : tx.seg.header.flags.ack = true → tx.seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val)
    (hheld : HeldBelow mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s'.built.plan)
    (hstamps_ss : row.state = .SynSent → row.agreed.stamps = .Off) :
    Fld.holds deviceMtu (bufLaw laws) (runsLaw laws) l2 nm row'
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
theorem probeAtSync_after_emit
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {tx : Tx} {end1 : U64}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s' cs l)
    (hslot : SlotSome mem s' at_ row)
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row s'.built.plan row' end1)
    (hpost : SentPost (bufLaw laws) row row' s'.built s'.clock end1)
    (hrm0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hft : HasFourTuple row.state) (hnl' : row'.state ≠ .Listen)
    (hseq : tx.seg.header.seq = UInt32.ofNat s'.built.plan.seq.val)
    (hdlen : tx.seg.data.length = s'.built.plan.text.val)
    (hsyn_bit : tx.seg.header.flags.syn = s'.built.plan.flags.val.testBit 1)
    (hfin_bit : tx.seg.header.flags.fin = s'.built.plan.flags.val.testBit 0)
    (htext_acked : 0 < s'.built.plan.text.val →
      row.incarnation.send.iss.val < row.incarnation.send.una.val)
    (hplan_bounds : (row.incarnation.send.una.val ≤ s'.built.plan.seq.val ∨
        s'.built.plan.seq.val + 1 = row.incarnation.send.una.val) ∧
      s'.built.plan.seq.val ≤ row.incarnation.send.max.val) :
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
  have hconverse : HasFourTuple row'.state → row'.state ≠ .TimeWait →
      probeLatched inc.agreed (inc.proto ++ [.sent tx]) = true →
      row'.retrans.probe_at = row'.send.una := by
    intro _ _ hlatch'
    rw [probeLatched_snoc] at hlatch'
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hlatch'
    rcases hlatch' with hold | ⟨⟨⟨⟨⟨hz, hsa'⟩, hnx⟩, hfd⟩, hlen⟩, hsl⟩
    · have hpa0 : row.retrans.probe_at = row.send.una :=
        TcpLayerTopFrame.probeAt_of_latched hrm0.probe_at_sync hft htw hold
      rcases hpost.probe_at_sent.1 with hkeep | ⟨_, _, hpm, _, _, _, hset⟩
      · show row'.incarnation.retrans.probe_at = row'.incarnation.send.una
        rw [hkeep, hcur.una]; exact hpa0
      · show row'.incarnation.retrans.probe_at = row'.incarnation.send.una
        rw [hset, hpm, hcur.una]
    · have htx1 : s'.built.plan.text = 1#u64 := UScalar.eq_of_val_eq (by
        have : (1#u64 : U64).val = 1 := rfl; omega)
      have htext : 0 < s'.built.plan.text.val := by rw [htx1]; decide
      have hsa : row.incarnation.send.iss.val < row.incarnation.send.una.val := htext_acked htext
      have hwf := (hRows.slot_wf at_ row hslot).connected hft
      have hlt : row.send.iss.val < row.send.max.val := by
        have h1 := hwf.una_le_next; have h2 := hwf.next_le_max
        dsimp only [conn.Conn.send] at h1 h2 ⊢; omega
      obtain ⟨_, huna_eq, hnxt_eq, _, _, hwnd, _⟩ := hrm0.snd_sync hft hlt
      have hw0 : row.incarnation.send.window = 0#u64 := by
        have hsome := TcpLayerTopTimersRtoRfc.sndState_wnd_isSome_of_synAcked _ _ hsa'
        unfold adoptedZero effectiveWindow at hz
        cases hw_eq : (sndState inc.agreed inc.proto).wnd with
        | none => rw [hw_eq] at hsome; cases hsome
        | some w =>
          obtain ⟨_, _, heff⟩ := hwnd htw w.1 w.2.1 w.2.2 hw_eq
          simp only [hw_eq, Option.map_some, Option.any_some, heff, beq_iff_eq] at hz
          exact UScalar.eq_of_val_eq hz
      have hnc : (match row.incarnation.state with | .Closed | .Listen | .SynSent => false | _ => true) = true := by
        have hnotSs : row.state ≠ .SynSent := fun hss0 => by
          have e := (hRows.syn_una_iss_sync at_ row hslot hft).1 (Or.inl hss0)
          have e' := congrArg UScalar.val e
          change row.incarnation.send.una.val = row.incarnation.send.iss.val at e'
          omega
        cases hst0 : row.incarnation.state with
        | Closed => change row.state = .Closed at hst0; rw [hst0] at hft; exact hft.elim
        | Listen => change row.state = .Listen at hst0; rw [hst0] at hft; exact hft.elim
        | SynSent => exact absurd hst0 hnotSs
        | _ => rfl
      have hsynF : tx.seg.header.flags.syn = false := by
        unfold Segment.segLen at hsl
        cases hs0 : tx.seg.header.flags.syn <;> cases hf0 : tx.seg.header.flags.fin <;> simp_all
      have hfinF : tx.seg.header.flags.fin = false := by
        unfold Segment.segLen at hsl
        cases hs0 : tx.seg.header.flags.syn <;> cases hf0 : tx.seg.header.flags.fin <;> simp_all
      have hs0 : (s'.built.plan.flags &&& arrive.SYN) = 0#u8 := by
        apply UScalar.eq_of_val_eq
        rw [UScalar.val_and, arrive.SYN_val]
        have hh := Nat.and_two_pow s'.built.plan.flags.val 1
        rw [show (2 : Nat) ^ 1 = 2 from rfl, ← hsyn_bit, hsynF] at hh
        simpa using hh
      have hf0 : (s'.built.plan.flags &&& arrive.FIN) = 0#u8 := by
        apply UScalar.eq_of_val_eq
        rw [UScalar.val_and, arrive.FIN_val]
        have hh := Nat.and_two_pow s'.built.plan.flags.val 0
        rw [show (2 : Nat) ^ 0 = 1 from rfl, ← hfin_bit, hfinF] at hh
        simpa using hh
      have hspan : row.incarnation.send.max.val - row.incarnation.send.una.val < 2 ^ 32 := by
        have hsr := hwf.send_room.1
        change row.incarnation.send.max.val - row.incarnation.send.una.val +
          TcpLayerTopInv.finRoom row.send.fin ≤ 1073741826 at hsr
        omega
      have hpm : row.incarnation.send.max = row.incarnation.send.una := by
        rw [hnxt_eq, huna_eq] at hnx
        have he := congrArg UInt32.toNat hnx
        simp only [UInt32.toNat_ofNat'] at he
        have hle : row.incarnation.send.una.val ≤ row.incarnation.send.max.val :=
          le_trans hwf.una_le_next hwf.next_le_max
        dsimp only [conn.Conn.send] at he
        apply UScalar.eq_of_val_eq
        omega
      have hsq : s'.built.plan.seq = row.incarnation.send.max := by
        unfold Segment.firstDataSeq at hfd
        rw [hsynF, hseq, huna_eq] at hfd
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hfd
        have hpmv : row.incarnation.send.max.val = row.incarnation.send.una.val := congrArg UScalar.val hpm
        apply UScalar.eq_of_val_eq
        rcases hplan_bounds.1 with hge | hka
        · omega
        · exfalso
          have he := congrArg UInt32.toNat hfd
          simp only [UInt32.toNat_ofNat'] at he
          dsimp only [conn.Conn.send] at he
          omega
      show row'.incarnation.retrans.probe_at = row'.incarnation.send.una
      rw [hpost.probe_at_sent.2 hw0 hnc hs0 hpm hsq htx1 hf0, hpm, hcur.una]
  rcases hpost.probe_at_sent.1 with hkeep | ⟨hw, hs, hpm, hsq, htx, hfn, hset⟩
  · refine TcpLayerTopFrame.probeAt_holds (fun _ _ => ?_) (fun hl => absurd hl hnl') hconverse
    rw [hkeep, hcur.una]
    rcases TcpLayerTopFrame.probeAt_of_live hrm0.probe_at_sync hft htw with h0 | ⟨⟨s1, s2⟩, h1, h2⟩
    · exact Or.inl h0
    · refine Or.inr ⟨⟨fun e => ?_, fun e => ?_⟩, h1, fun he =>
        ⟨by
          have hlt0 : row.incarnation.send.una.val < row.incarnation.send.max.val := (h2 he).1
          have hmax0 : row.incarnation.send.max.val ≤ row'.incarnation.send.max.val := hmax
          show row.incarnation.send.una.val < row'.incarnation.send.max.val
          omega, probeLatched_snoc_sent _ _ _ (h2 he).2⟩⟩
      · rcases hpre (Or.inl e) with e' | e'
        · exact s1 e'
        · exact s2 e'
      · rcases hpre (Or.inr e) with e' | e'
        · exact s1 e'
        · exact s2 e'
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
      have hs2 : arrive.SYN.val = 2 := arrive.SYN_val
      have h := congrArg UScalar.val hs
      rw [UScalar.val_and, hs2] at h
      have hh := Nat.and_two_pow s'.built.plan.flags.val 1
      rw [show (2 : Nat) ^ 1 = 2 from rfl] at hh
      cases hb : s'.built.plan.flags.val.testBit 1 <;> simp_all
    have hfinF : tx.seg.header.flags.fin = false := by
      rw [hfin_bit]
      have hs1 : arrive.FIN.val = 1 := arrive.FIN_val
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
      fun e => hnot (hpre (Or.inr e))⟩, ?_, fun _ => ⟨?_, hlatch⟩⟩) (fun hl => absurd hl hnl') hconverse
    · show row'.incarnation.retrans.probe_at.val ≤ row'.incarnation.send.una.val
      omega
    · show row'.incarnation.send.una.val < row'.incarnation.send.max.val
      have h1 : (1#u64 : U64).val = 1 := rfl
      omega

end TouchedFields

#print axioms emit_win_le_nonSyn
#print axioms emit_win_le

#print axioms emit_crossingSyns_of_snoc

end TcpLayerTopTimersRowEmitResidual
