import TcpLayerTopTimersRowEmitInputs
import TcpLayerTopDataGeneralGoReadsReopens
import TcpLayerTopDataSend
import TcpLayerTopHandshakeHostReadsSwap
import TcpLayerTopTimersEmitRow
import TcpLayerTopHandshakeConnSpecs
import TcpLayerTopHandshakeConnOps
import TcpLayerTopHandshakeSynRecvRstObs
import TcpLayerTopHandshakeSynRecvCrossingAgreed
import TcpLayerTopHandshakeSynRecvRstObsEnd
import TcpLayerTopHandshakeSynRecvRstTrace
import TcpLayerTopHandshakeSynSentDropRow
import TcpLayerTopTimersTickShared
import TcpLayerTopTimersRowEmitActive
import TcpLayerTopRowPeerFinSynAcked
import TcpProtoSpec.Progress
import TcpLayerTopTimersRowEmitResidualPlanFlags
import TcpLayerTopTimersRowEmitResidualTos
import TcpLayerTopTimersRowEmitResidualSentPostSpec

/-! # TcpLayerTopTimersRowEmitResidual: the row's ECN state after the emit of a prepared row -/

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

/-- A send retains a saturated hold or allocates it at the effective send clock. -/
theorem ecn_hold_clock_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {row row' : conn.Conn Bf Rn}
    {b : output.Built} {beforeClock now endSeq : U64}
    (run : output.Conn.sent bR bM eR eM row b now = ok row')
    (post : SentPost lwB row row' b now endSeq) (core : SentCorePreserved row row')
    (rtoLower : 1000 ≤ row.rtt.rto.val) (rtoUpper : row.rtt.rto.val ≤ 60000)
    (prior : EcnHoldClock row beforeClock) (clockMono : beforeClock.val ≤ now.val) :
    EcnHoldClock row' now := by
  obtain ⟨_, _, timer, _, _⟩ := sent_retransmit_timer bR bM eR eM now row row' b rtoLower run
  intro four live held far
  have beforeFour := core.hasFourTuple_iff.mp four
  have beforeLive : row.state ≠ .TimeWait := by
    intro waiting
    change row.incarnation.state = .TimeWait at waiting
    rcases core.state_step with same | ⟨transition, _⟩ | ⟨transition, _⟩ | ⟨transition, _⟩
    · exact live (same.trans waiting)
    · rw [waiting] at transition; cases transition
    · rw [waiting] at transition; cases transition
    · rw [waiting] at transition; cases transition
  rcases timer with retained | allocated
  · exact (prior beforeFour beforeLive (post.ecn_hold_le held) (retained.symm.trans far)).trans clockMono
  · change row'.timers.retransmit.val =
      min (now.val + min row.rtt.rto.val seq.FAR.val) U64.max at allocated
    rw [far] at allocated
    apply rto_clock_near_max rtoUpper
    omega

/-- The ECN data end (`TcpLayerTier1.eceDataEnd`, SND.MAX less a sent FIN) does not fall across
`output.Conn.sent`. Without a FIN in the plan the row's FIN is kept (`SentPost.fin_eq`) and SND.MAX
only rises. A FIN that was already sent stays one below SND.MAX. A queued FIN the plan sends sits at
SND.NXT, past the SYN (`PlanFlagFacts.fin_queued_at_next`), and so at or past SND.MAX: above ISS
the queued text ends there (`FinOk`, `RowsInv.send_max_le_buf`); at ISS the send buffer is empty
(`hfin_cursor`) and SND.MAX is at most ISS + 1. -/
theorem eceDataEnd_mono_after_emit {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {lwB : PoolProofs.Lawful bR bM}
    {row row' : conn.Conn B E} {b : output.Built} {now end1 : U64}
    (hcur : SentCursor row b.plan row' end1)
    (hpost : SentPost lwB row row' b now end1)
    (hff : PlanFlagFacts row b.plan)
    (hfinOk : TcpLayerSegmentFin.FinOk row b.plan)
    (hiss_next : row.send.iss.val ≤ row.send.next.val)
    (hmax_buf : row.send.max.val ≤ textStart row + row.send_buffer.len.val +
      (match row.send.fin with | .Sent at' => if row.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (hfin_cursor : b.plan.flags.val.testBit 0 = true →
      row.incarnation.send.iss.val < row.incarnation.send.una.val ∨
      (b.plan.text.val = 0 ∧ row.send_buffer.len.val = 0 ∧
        textStart row ≤ row.incarnation.send.max.val)) :
    (TcpLayerTier1.eceDataEnd row.send).val ≤ (TcpLayerTier1.eceDataEnd row'.send).val := by
  have hmax'v : row'.send.max.val = max end1.val row.send.max.val := hcur.max_val
  by_cases hfin_b : (((b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
  · have hbit0 : b.plan.flags.val.testBit 0 = true := by
      have hne0 : (b.plan.flags &&& arrive.FIN) ≠ 0#u8 := by
        intro h0; exact (bne_iff_ne.mp hfin_b) ((syn_fin_fin_eq _).mpr h0)
      have hv : (b.plan.flags &&& arrive.FIN).val ≠ 0 := fun h0 => hne0 (UScalar.eq_of_val_eq h0)
      rw [UScalar.val_and] at hv
      have hf1 : arrive.FIN.val = 2 ^ 0 := by unfold arrive.FIN; decide
      rw [hf1, Nat.and_two_pow] at hv
      cases hb : b.plan.flags.val.testBit 0 <;> simp [hb] at hv; rfl
    obtain ⟨howed, _, huna_le, hend_ge, _⟩ := hfinOk hbit0
    have hend1 : b.plan.seq.val + b.plan.text.val + 1 ≤ end1.val := by
      rw [hcur.end_val]; repeat' split
      all_goals omega
    have hfin' : row'.send.fin =
        conn.Fin.Sent (UScalar.mk (BitVec.ofNat 64 (b.plan.seq.val + b.plan.text.val))) := by
      change row'.incarnation.send.fin = _; rw [hpost.fin_eq, hfin_b]; rfl
    rw [TcpLayerTier1.eceDataEnd_val_of_sent hfin']
    cases hf0 : row.send.fin with
    | Sent x => rw [TcpLayerTier1.eceDataEnd_val_of_sent hf0]; omega
    | None => exact absurd hf0 howed
    | Queued =>
      rw [TcpLayerTier1.eceDataEnd_of_fin_queued hf0]
      obtain ⟨hseq, hnext_ne⟩ := hff.fin_queued_at_next hbit0 hf0
      have hseqv : b.plan.seq.val = row.send.next.val := by rw [hseq]
      have hne : row.send.next.val ≠ row.send.iss.val := fun h => hnext_ne (UScalar.eq_of_val_eq h)
      simp only [hf0, Nat.add_zero] at hmax_buf
      have huna_le' : row.send.una.val ≤ b.plan.seq.val := huna_le
      have hend_ge' : row.send.una.val + row.send_buffer.len.val ≤ b.plan.seq.val + b.plan.text.val :=
        hend_ge
      unfold textStart at hmax_buf hfin_cursor
      rcases hfin_cursor hbit0 with hlt | ⟨_, hbuf0, _⟩
      · have hlt' : row.send.iss.val < row.send.una.val := hlt
        omega
      · omega
  · have hfin_f : (((b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
      Bool.eq_false_iff.mpr hfin_b
    have hfin' : row'.send.fin = row.send.fin := by
      change row'.incarnation.send.fin = _; rw [hpost.fin_eq, hfin_f]; rfl
    cases hf0 : row.send.fin with
    | Sent x =>
      rw [TcpLayerTier1.eceDataEnd_val_of_sent hf0, TcpLayerTier1.eceDataEnd_val_of_sent (hfin'.trans hf0)]
      omega
    | None =>
      rw [TcpLayerTier1.eceDataEnd_of_fin_none hf0, TcpLayerTier1.eceDataEnd_of_fin_none (hfin'.trans hf0)]
      omega
    | Queued =>
      rw [TcpLayerTier1.eceDataEnd_of_fin_queued hf0,
        TcpLayerTier1.eceDataEnd_of_fin_queued (hfin'.trans hf0)]
      omega

/-- A sent FIN at or above SND.UNA lies below SND.MAX. The spec's SND.NXT after our FIN is the FIN
plus one (`TcpProtoSpec.SendStream.nxt_eq_of_ourFinSeq`, through `fin_sent_iff`), the row's SND.MAX
is that SND.NXT (`snd_sync`), and the FIN ends the buffered text (`slot_wf`), so it is within 2^31
of SND.MAX: the two agree modulo 2^32 only as FIN + 1 = SND.MAX. -/
theorem finSent_lt_max {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {net : Network} {cfg : LocalConfig} {at0 : U64}
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (events : ∀ pe ∈ withPrefix inc.proto, EventOk net cfg inc.agreed pe)
    (hft : HasFourTuple row.state)
    (hiss : row.send.iss.val < row.send.max.val)
    (hum : row.send.una.val ≤ row.send.max.val)
    (hfin : row.send.fin = conn.Fin.Sent at0)
    (hat : at0.val = textStart row + row.send_buffer.len.val)
    (hbuf : row.send_buffer.len.val < 2147483648) :
    at0.val < row.send.max.val := by
  have hseq := (hrm0.fin_sent_iff hft).1 at0 hfin
  have hnxt := TcpProtoSpec.SendStream.nxt_eq_of_ourFinSeq events hseq
  have hsync := hrm0.snd_sync hft hiss
  dsimp only at hsync
  obtain ⟨-, -, hnx, -⟩ := hsync
  have e : UInt32.ofNat row.send.max.val = UInt32.ofNat at0.val + 1 := hnx.symm.trans hnxt
  have hv := congrArg UInt32.toNat e
  simp only [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_one, Nat.reducePow] at hv
  unfold textStart at hat
  omega

/-- The planned data was selected after the native send cursor passed ISS. -/
theorem prepared_text_has_iss {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row : conn.Conn B E} {built : output.Built} {len : Usize}
    (ready : PreparedRowReady bR bM eR eM row built len)
    (positive : 0 < built.plan.text.val) :
    row.send.iss.val < row.send.max.val := by
  obtain ⟨source, send, -, plan⟩ := ready.plan_origin positive
  have cursor := plan_text_after_syn_cursor bR bM eR eM source built.plan plan positive
  have sendFields : source.incarnation.send = row.incarnation.send := send
  rw [sendFields] at cursor
  have ne : row.send.next.val ≠ row.send.iss.val :=
    fun eq => cursor (UScalar.eq_of_val_eq eq)
  exact Nat.lt_of_lt_of_le
    (Nat.lt_of_le_of_ne ready.iss_next (Ne.symm ne)) ready.next_max

/-- The send sequence of a positive payload is inside the live text, even
before the SYN is acknowledged. A data octet at ISS would be neither a
retransmission nor in the forward range starting at the logged SND.NXT. -/
theorem prepared_text_starts_in_stream {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn B E} {inc : Inc Msg}
    {built : output.Built} {len : Usize} {net : Network} {cfg : LocalConfig} {tx : Tx}
    (ready : PreparedRowReady bR bM eR eM row built len)
    (matched : RowMatchesInc lwB lwE l nm row inc)
    (shape : ShapeOk (entries inc.log))
    (events : ∀ pe ∈ withPrefix inc.proto, EventOk net cfg inc.agreed pe)
    (span : TcpLayerSegmentFin.PlanTextSpan row built.plan)
    (sendOk : SendOk net cfg inc.agreed inc.proto tx)
    (seqEq : tx.seg.header.seq = UInt32.ofNat built.plan.seq.val)
    (textEq : tx.seg.data.length = built.plan.text.val)
    (synBit : tx.seg.header.flags.syn = built.plan.flags.val.testBit 1)
    (noRst : tx.seg.header.flags.rst = false)
    (flight : row.send.max.val - row.send.una.val ≤ 1073741826)
    (positive : 0 < built.plan.text.val) :
    textStart row ≤ built.plan.seq.val := by
  obtain ⟨start, _, noSynPlan⟩ := span positive
  have unaSeq : row.send.una.val ≤ built.plan.seq.val := start
  unfold textStart
  apply Nat.max_le.mpr
  refine ⟨unaSeq, ?_⟩
  by_contra outside
  have issUna := ready.iss_una
  have atIss : built.plan.seq.val = row.send.iss.val := by omega
  have unaIss : row.send.una.val = row.send.iss.val := by omega
  have issMax := prepared_text_has_iss ready positive
  obtain ⟨iss, _, nxt, synAcked, _, _⟩ := matched.snd_sync ready.live issMax
  have unacked : (sndState inc.agreed inc.proto).synAcked = false := by
    rw [synAcked, unaIss]; simp
  have noSyn := synBit.trans noSynPlan
  have dataSeq : tx.seg.firstDataSeq = UInt32.ofNat row.send.iss.val := by
    simp [Segment.firstDataSeq, seqEq, atIss, noSyn]
  have notKeepAlive : keepAliveForm (sndState inc.agreed inc.proto) tx.seg = false := by
    simp [keepAliveForm, unacked]
  rcases TcpLayerTopDataSend.seqState_ackedStreamOffset (entries inc.log) shape events with
    ⟨missing, _, _, _⟩ | ⟨s, u, first, stream, _⟩
  · change (sndState inc.agreed inc.proto).iss = none at missing
    rw [iss] at missing
    cases missing
  · change (sndState inc.agreed inc.proto).iss = some s at first
    have sEq := Option.some.inj (first.symm.trans iss)
    subst s
    change TcpProtoSpec.SendStream.HasIss _ _ inc.proto _ _ u at stream
    have uZero := stream.uZero unacked
    have sentBound := stream.span
    have absent : (sentOctets inc.agreed inc.proto).find?
        (fun octet => octet.seq == UInt32.ofNat row.send.iss.val) = none := by
      apply List.find?_eq_none.mpr
      intro octet member equal
      obtain ⟨m, _, position, limit, _⟩ := stream.octets octet member
      have seqMatch := beq_iff_eq.mp equal
      rw [position] at seqMatch
      have zeroPos : UInt32.ofNat row.send.iss.val + UInt32.ofNat 0 =
          UInt32.ofNat row.send.iss.val + UInt32.ofNat (1 + m) := by
        simpa using seqMatch.symm
      have := TcpProtoSpec.SendStream.pos_inj _ zeroPos (by omega) (by omega)
      omega
    have rule := sendOk.2.1.1
    change SendSequenceOk inc.agreed inc.proto tx.seg at rule
    unfold SendSequenceOk at rule
    simp only [notKeepAlive, Bool.false_eq_true, ↓reduceIte] at rule
    have firstByte : 0 < tx.seg.data.length := by rw [textEq]; exact positive
    have hit := ((rule noRst).2.1 0 firstByte).1
    simp only [show UInt32.ofNat 0 = 0 from rfl, UInt32.add_zero, dataSeq, absent, iss,
      Option.some_ne_none, false_or, nxt] at hit
    rw [TcpLayerAcceptable.inRange32_eq, decide_eq_true_eq,
      TcpLayerArrive.ofNat32, TcpLayerArrive.ofNat32] at hit
    have payload := TcpProtoSpec.SendStream.data_le sendOk
    rw [unaIss] at flight
    have addition : row.send.max.val % 4294967296 =
        (row.send.iss.val + (row.send.max.val - row.send.iss.val)) % 4294967296 := by
      congr 1
      omega
    rw [addition] at hit
    omega

/-- A plan cannot extend the stream once a FIN is sent. The buffer ends at
the FIN and a positive payload cannot come from a buffer whose FIN was ACKed. -/
theorem prepared_text_before_sent_fin {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn B E} {inc : Inc Msg}
    {built : output.Built} {len : Usize} {net : Network} {cfg : LocalConfig} {finAt : U64}
    (ready : PreparedRowReady bR bM eR eM row built len)
    (matched : RowMatchesInc lwB lwE l nm row inc)
    (events : ∀ pe ∈ withPrefix inc.proto, EventOk net cfg inc.agreed pe)
    (span : TcpLayerSegmentFin.PlanTextSpan row built.plan)
    (position : (row.send.una.val ≤ finAt.val → finAt.val = textStart row + row.send_buffer.len.val) ∧
      (finAt.val < row.send.una.val → row.send_buffer.len.val = 0))
    (bufBound : ∀ at' : U64, row.send.fin = conn.Fin.Sent at' → row.send.una.val ≤ at'.val →
      row.send_buffer.len.val < 2147483648)
    (fin : row.send.fin = conn.Fin.Sent finAt) (positive : 0 < built.plan.text.val) :
    built.plan.seq.val + built.plan.text.val < row.send.max.val := by
  obtain ⟨start, endBound, _⟩ := span positive
  have unaBound : row.send.una.val ≤ finAt.val := by
    by_contra late
    have empty := position.2 (by omega)
    have before : row.incarnation.send.una.val = row.send.una.val := rfl
    omega
  have whereFin := position.1 unaBound
  have below := finSent_lt_max matched events ready.live (prepared_text_has_iss ready positive)
    ready.una_max fin whereFin (bufBound finAt fin unaBound)
  have startBound : row.incarnation.send.una.val ≤ textStart row := by
    unfold textStart conn.Conn.send
    omega
  omega

/-- Only a row that has acknowledged its SYN can extend the stream. In the
pre-ACK closing states either the buffer is empty or a FIN already ends it. -/
theorem prepared_new_text_has_syn_ack {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {built : output.Built} {len : Usize} {net : Network} {cfg : LocalConfig}
    (rows : RowsInv mem laws config key s cs l) (slot : SlotSome mem s at_ row)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row built len)
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (flags : PlanFlagFacts row built.plan) (span : TcpLayerSegmentFin.PlanTextSpan row built.plan)
    (events : ∀ pe ∈ withPrefix inc.proto, EventOk net cfg inc.agreed pe)
    (finPosition : ∀ at', row.send.fin = conn.Fin.Sent at' →
      (row.send.una.val ≤ at'.val → at'.val = textStart row + row.send_buffer.len.val) ∧
      (at'.val < row.send.una.val → row.send_buffer.len.val = 0))
    (bufBound : ∀ at' : U64, row.send.fin = conn.Fin.Sent at' → row.send.una.val ≤ at'.val →
      row.send_buffer.len.val < 2147483648)
    (closing : row.state = .Closing → row.send.una = row.send.iss → row.send.fin ≠ .Queued)
    (positive : 0 < built.plan.text.val)
    (extendsStream : row.send.max.val < built.plan.seq.val + built.plan.text.val) :
    row.send.iss.val < row.send.una.val := by
  have four := ready.live
  by_contra late
  have before := ready.iss_una
  have same : row.send.una = row.send.iss := UScalar.eq_of_val_eq (by omega)
  rcases (rows.syn_una_iss_sync at_ row slot four).2 same with sent | received | waiting | crossed
  · rw [(flags.synSent_only sent).1] at positive
    exact Nat.lt_irrefl 0 positive
  · rw [flags.synRecv_no_text received] at positive
    exact Nat.lt_irrefl 0 positive
  · have empty := matched.syn_unacked_no_text four same waiting
    obtain ⟨start, finish, _⟩ := span positive
    rw [empty] at finish
    have z : (0#usize : Usize).val = 0 := rfl
    omega
  · cases fin : row.send.fin with
    | None => exact (matched.fin_in_closing (Or.inr (Or.inr (Or.inl crossed)))) fin
    | Queued => exact closing crossed same fin
    | Sent at' =>
      have beforeFin := prepared_text_before_sent_fin ready matched events span
        (finPosition at' fin) bufBound fin positive
      omega

/-- In a SYN-acknowledged row with no FIN sent, the log counts the ACKed text
and exactly the native flight. The flight bound disambiguates the serial difference. -/
theorem ackedPlusFlight_eq_sentNew_of_noFin {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {net : Network} {cfg : LocalConfig}
    (hft : HasFourTuple row.state) (matched : RowMatchesInc lwB lwE l nm row inc)
    (shape : ShapeOk (entries inc.log))
    (events : ∀ pe ∈ withPrefix inc.proto, EventOk net cfg inc.agreed pe)
    (synAcked : row.send.iss.val < row.send.una.val)
    (inRange : row.send.una.val ≤ row.send.max.val)
    (flight : row.send.max.val - row.send.una.val < 4294967296)
    (noFin : row.send.fin = .None ∨ row.send.fin = .Queued) :
    ackedStreamOffset inc.agreed inc.proto + (row.send.max.val - row.send.una.val) =
      sentNew inc.agreed (entries inc.log) := by
  have noFinLog := (matched.fin_sent_iff hft).2 noFin
  obtain ⟨iss, una, nxt, acked, _, _⟩ := matched.snd_sync hft (by omega)
  rcases TcpLayerTopDataSend.seqState_ackedStreamOffset (entries inc.log) shape events with
    ⟨missing, _, _, _⟩ | ⟨s, u, _, stream, offset⟩
  · change (sndState inc.agreed inc.proto).iss = none at missing
    rw [missing] at iss
    cases iss
  · change TcpProtoSpec.SendStream.HasIss _ _ inc.proto s _ u at stream
    change u = ackedStreamOffset inc.agreed inc.proto +
      (if (sndState inc.agreed inc.proto).synAcked then 1 else 0) at offset
    have limit : u ≤ 1 + sentNew inc.agreed (entries inc.log) := by
      simpa [noFinLog] using stream.uLe
    have nxtLog : (sndState inc.agreed inc.proto).nxt =
        s + UInt32.ofNat (1 + sentNew inc.agreed (entries inc.log)) := by
      simpa [noFinLog] using stream.nxt
    have span := stream.span
    have logFlight : ((sndState inc.agreed inc.proto).nxt -
        (sndState inc.agreed inc.proto).una).toNat =
        1 + sentNew inc.agreed (entries inc.log) - u := by
      rw [nxtLog, stream.una]
      exact TcpProtoSpec.SendStream.sub_pos_le s limit (by omega)
    have rowFlight : ((sndState inc.agreed inc.proto).nxt -
        (sndState inc.agreed inc.proto).una).toNat = row.send.max.val - row.send.una.val := by
      rw [nxt, una, UInt32.toNat_sub, TcpLayerArrive.ofNat32, TcpLayerArrive.ofNat32]
      have wrap : row.send.max.val % 4294967296 =
          (row.send.una.val + (row.send.max.val - row.send.una.val)) % 4294967296 := by
        congr 1
        omega
      omega
    simp only [acked, decide_eq_true synAcked, ↓reduceIte] at offset
    omega

/-- The native data end covers the emitted text. In a retransmission with
an existing FIN, the text still has to end before the old SND.MAX. -/
theorem dataEnd_covers_text_after_emit {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {lwB : PoolProofs.Lawful bR bM}
    {row row' : conn.Conn B E} {built : output.Built} {now endSeq : U64}
    (cursor : SentCursor row built.plan row' endSeq)
    (post : SentPost lwB row row' built now endSeq)
    (beforeFin : ∀ at', row.send.fin = conn.Fin.Sent at' →
      built.plan.seq.val + built.plan.text.val < row.send.max.val) :
    built.plan.seq.val + built.plan.text.val ≤ (TcpLayerTier1.eceDataEnd row'.send).val := by
  have endVal := cursor.end_val
  by_cases fin : (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
  · have sent : row'.send.fin =
        conn.Fin.Sent (UScalar.mk (BitVec.ofNat 64 (built.plan.seq.val + built.plan.text.val))) := by
      change row'.incarnation.send.fin = _
      rw [post.fin_eq, fin]
      rfl
    rw [TcpLayerTier1.eceDataEnd_val_of_sent sent, cursor.max_val]
    simp only [fin, ↓reduceIte] at endVal
    omega
  · have noFin : (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
      Bool.eq_false_iff.mpr fin
    have kept : row'.send.fin = row.send.fin := by
      change row'.incarnation.send.fin = _
      rw [post.fin_eq, noFin]
      rfl
    cases old : row.send.fin with
    | None =>
      rw [TcpLayerTier1.eceDataEnd_of_fin_none (kept.trans old), cursor.max_val]
      omega
    | Queued =>
      rw [TcpLayerTier1.eceDataEnd_of_fin_queued (kept.trans old), cursor.max_val]
      omega
    | Sent at' =>
      rw [TcpLayerTier1.eceDataEnd_val_of_sent (kept.trans old), cursor.max_val]
      have bound := beforeFin at' old
      change built.plan.seq.val + built.plan.text.val < row.incarnation.send.max.val at bound
      omega

/-- A row clears CWR exactly on the same new, non-probe data send as its log. -/
theorem sent_cwr_matches_update {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {lwB : PoolProofs.Lawful bR bM}
    {row row' : conn.Conn B E} {built : output.Built} {now endSeq : U64}
    {a : Agreed} {p : List Event} {segment : Segment}
    (post : SentPost lwB row row' built now endSeq)
    (synBit : segment.header.flags.syn = built.plan.flags.val.testBit 1)
    (newCount : newOctets a p segment =
      built.plan.seq.val + built.plan.text.val - max row.send.max.val built.plan.seq.val)
    (probeZero : 0 < built.plan.text.val →
      row.send.max.val < built.plan.seq.val + built.plan.text.val →
      (isProbe a p segment = true ↔ row.send.window.val = 0))
    (maxFar : row.send.max.val < seq.FAR.val) :
    let clear := !segment.header.flags.syn && newData a p segment && !isProbe a p segment
    (row.agreed.ecn = .On → row'.ecn.cwr_owed = if clear then false else row.ecn.cwr_owed) ∧
    (row.agreed.ecn = .Off → row'.ecn.cwr_owed = row.ecn.cwr_owed) := by
  intro clear
  have noSyn : (built.plan.flags &&& arrive.SYN) = 0#u8 ↔ segment.header.flags.syn = false := by
    rw [synBit]
    have synMask : arrive.SYN.val = 2 ^ 1 := by unfold arrive.SYN; decide
    constructor
    · intro zero
      have value := congrArg UScalar.val zero
      rw [UScalar.val_and, synMask, Nat.and_two_pow] at value
      cases hb : built.plan.flags.val.testBit 1 <;> simp_all
    · intro hb
      apply UScalar.eq_of_val_eq
      rw [UScalar.val_and, synMask, Nat.and_two_pow, hb]
      rfl
  have newText : newData a p segment = true ↔ 0 < built.plan.text.val ∧
      row.send.max.val < min (built.plan.seq.val + built.plan.text.val) seq.FAR.val := by
    rw [TcpLayerTopTimersRowEmitActive.newData_iff_newOctets_pos, newCount]
    omega
  constructor
  · intro on
    change row'.incarnation.ecn.cwr_owed = _
    rw [post.ecn_cwr_eq]
    unfold sentCwrAfter
    change row.incarnation.agreed.ecn = .On at on
    by_cases owed : row.incarnation.ecn.cwr_owed = true
    · simp only [owed, on, true_and]
      have clearIff :
          (built.plan.flags &&& arrive.SYN = 0#u8 ∧ 0 < built.plan.text.val ∧
            row.incarnation.send.max.val < min (built.plan.seq.val + built.plan.text.val) seq.FAR.val ∧
            0 < row.incarnation.send.window.val) ↔ clear = true := by
        dsimp only [clear]
        simp only [Bool.and_eq_true, Bool.not_eq_true']
        constructor
        · rintro ⟨syn, positive, beyond, usable⟩
          refine ⟨⟨noSyn.mp syn, newText.mpr ⟨positive, beyond⟩⟩, ?_⟩
          apply Bool.eq_false_iff.mpr
          intro probe
          have extendsStream : row.send.max.val < built.plan.seq.val + built.plan.text.val := by
            exact Nat.lt_of_lt_of_le beyond (Nat.min_le_left _ _)
          have zero := (probeZero positive extendsStream).mp probe
          change row.incarnation.send.window.val = 0 at zero
          omega
        · rintro ⟨⟨syn, data⟩, noProbe⟩
          obtain ⟨positive, beyond⟩ := newText.mp data
          refine ⟨noSyn.mpr syn, positive, beyond, Nat.pos_of_ne_zero ?_⟩
          intro zero
          have extendsStream := Nat.lt_of_lt_of_le beyond (Nat.min_le_left _ _)
          have probe := (probeZero positive extendsStream).mpr zero
          rw [probe] at noProbe
          cases noProbe
      by_cases clears : clear = true
      · rw [ite_eq_left (clearIff.mpr clears), ite_eq_left clears]
      · rw [ite_eq_right (fun native => clears (clearIff.mp native)), ite_eq_right clears]
    · have noDebt := Bool.eq_false_iff.mpr owed
      simp only [noDebt, Bool.false_eq_true, false_and, ↓reduceIte]
      split <;> rfl
  · intro off
    change row'.incarnation.ecn.cwr_owed = _
    rw [post.ecn_cwr_eq]
    change row.incarnation.agreed.ecn = .Off at off
    simp [sentCwrAfter, off]

private theorem peerSyns_nil_of_no_peer_syn {p : List Event} (missing : peerSyn p = none) :
    peerSyns p = [] := by
  have noSyn : ∀ r ∈ rxs p, ¬ (r.seg.isSyn && r.d.action == .process) = true := by
    exact List.find?_eq_none.mp missing
  have first : (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) = none := by
    apply List.find?_eq_none.mpr
    intro r hr initial
    unfold Segment.isInitialSyn at initial
    simp only [Bool.and_eq_true] at initial
    exact noSyn r hr ((Bool.and_eq_true ..).mpr ⟨initial.1.1, initial.2⟩)
  unfold peerSyns
  dsimp only
  rw [first, List.findSome?_eq_none_iff.mpr ?_]
  · rfl
  · intro pe selected
    obtain ⟨rest, shape⟩ :=
      TcpLayerTopHandshakeSynSentAgreedEventCommon.mem_withPrefix_split selected
    have prefixMissing : peerSyn pe.1 = none :=
      TcpLayerTopHandshakeHostLog.peerSyn_none_of_append (shape ▸ missing)
    cases event : pe.2 with
    | received r =>
      have member : r ∈ rxs p := by
        apply List.mem_filterMap.mpr
        refine ⟨.received r, ?_, rfl⟩
        rw [shape, ← event]
        exact List.mem_append_right _ List.mem_cons_self
      have notCrossing := TcpLayerTopHandshakeSynSentDropSpec.crossingSynAck_false_of_peerSyn_none prefixMissing r
      by_cases ack : r.seg.isSynAck = true
      · have isSyn : r.seg.isSyn = true := by
          unfold Segment.isSynAck at ack
          exact ((Bool.and_eq_true ..).mp ack).1
        have notProcessed : ¬ (r.d.action == .process) = true :=
          fun processed => noSyn r member ((Bool.and_eq_true ..).mpr ⟨isSyn, processed⟩)
        simp [ack, notCrossing, Bool.eq_false_iff.mpr notProcessed]
      · simp [Bool.eq_false_iff.mpr ack]
    | _ => rfl

/-- A setup SYN in an active open precedes the peer SYN. A setup SYN-ACK
uses the negotiated ECN setting. -/
theorem ecn_setup_agreed_after_write {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn B E} {inc : Inc Msg}
    {built : output.Built} {len : Usize} {out out' : Slice U8} {seg : Segment}
    (matched : RowMatchesInc lwB lwE l nm row inc)
    (ready : PreparedRowReady bR bM eR eM row built len)
    (span : TcpLayerSegmentFin.PlanTextSpan row built.plan)
    (flags : PlanFlagFacts row built.plan)
    (synBit : seg.header.flags.syn = built.plan.flags.val.testBit 1)
    (write : output.Conn.write bR bM eR eM row built out = ok (true, out'))
    (encoded : Encodes (rowNet row.ends.network) seg (tcpOcts out'.val)) :
    seg.isEcnSetup = true →
      ((peerSyns inc.proto).any (·.isEcnSetup) = true ∨
        (!(peerSyns inc.proto).any (·.isNonEcnSetup) = true ∧ (peerSyn inc.proto).isSome = true)) →
      row.agreed.ecn = .On := by
  intro setup peerSetup
  have syn : seg.header.flags.syn = true := by
    unfold Segment.isEcnSetup Segment.isEcnSetupSyn Segment.isEcnSetupSynAck
      Segment.isInitialSyn Segment.isSynAck at setup
    cases hb : seg.header.flags.syn <;> simp_all
  have echo : seg.header.flags.ece = true := by
    unfold Segment.isEcnSetup Segment.isEcnSetupSyn Segment.isEcnSetupSynAck at setup
    cases hb : seg.header.flags.ece <;> simp_all
  have planned := flags.syn_flags (synBit.symm.trans syn)
  by_cases active : row.incarnation.state = .SynSent
  · have missing : peerSyn inc.proto = none :=
      TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent active matched
    rcases peerSetup with peerEcn | ⟨_, existsPeer⟩
    · rw [peerSyns_nil_of_no_peer_syn missing] at peerEcn
      cases peerEcn
    · rw [missing] at existsPeer
      cases existsPeer
  · have synAckFlags : built.plan.flags = arrive.SYN ||| arrive.ACK := by
      cases state : row.incarnation.state <;>
        first | exact (active state).elim | simpa only [state] using planned
    have noUrg : built.plan.flags.val.testBit 5 = false := by rw [synAckFlags, UScalar.val_or]; unfold arrive.SYN arrive.ACK; decide
    have noEce : built.plan.flags.val.testBit 6 = false := by rw [synAckFlags, UScalar.val_or]; unfold arrive.SYN arrive.ACK; decide
    have noCwr : built.plan.flags.val.testBit 7 = false := by rw [synAckFlags, UScalar.val_or]; unfold arrive.SYN arrive.ACK; decide
    have ackBit : built.plan.flags.val.testBit 4 = true := by rw [synAckFlags, UScalar.val_or]; unfold arrive.SYN arrive.ACK; decide
    obtain ⟨_, _, _, _, _, emittedEce, _, _⟩ :=
      TcpLayerTopTimersRowEmitActive.write_wire_facts bR bM eR eM row built len out out'
        seg ready span noUrg noEce noCwr write encoded
    rw [emittedEce, synBit.symm.trans syn, ackBit] at echo
    change row.incarnation.agreed.ecn = .On
    cases agreed : row.incarnation.agreed.ecn <;> simp_all [TcpLayerTopTimersRowEmitActive.ecnIsOn]

/-- The SYN bit of a plan's SYN/FIN flags is flag bit 1. -/
theorem planSyn_bit1 {f : U8}
    (h : (((f &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true) :
    f.val.testBit 1 = true := by
  have hne0 : (f &&& arrive.SYN) ≠ 0#u8 := by
    intro h0; exact (bne_iff_ne.mp h) ((syn_fin_syn_eq _).mpr h0)
  have hv : (f &&& arrive.SYN).val ≠ 0 := fun h0 => hne0 (UScalar.eq_of_val_eq h0)
  rw [UScalar.val_and] at hv
  have hf1 : arrive.SYN.val = 2 ^ 1 := by unfold arrive.SYN; decide
  rw [hf1, Nat.and_two_pow] at hv
  cases hb : f.val.testBit 1 <;> simp [hb] at hv; rfl

/-- The FIN bit of a plan's SYN/FIN flags is flag bit 0. -/
theorem planFin_bit0 {f : U8}
    (h : (((f &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true) :
    f.val.testBit 0 = true := by
  have hne0 : (f &&& arrive.FIN) ≠ 0#u8 := by
    intro h0; exact (bne_iff_ne.mp h) ((syn_fin_fin_eq _).mpr h0)
  have hv : (f &&& arrive.FIN).val ≠ 0 := fun h0 => hne0 (UScalar.eq_of_val_eq h0)
  rw [UScalar.val_and] at hv
  have hf1 : arrive.FIN.val = 2 ^ 0 := by unfold arrive.FIN; decide
  rw [hf1, Nat.and_two_pow] at hv
  cases hb : f.val.testBit 0 <;> simp [hb] at hv; rfl

/-- A sent segment moves the data end, counted from ISS + 1 at least, by at most the new data
octets it carries (the marker clause of `RowMatchesInc.ecn_sync` across a send, RFC 3168
section 6.1.2). Natively `Conn::sent` (src/output.rs) moves SND.MAX to cover the segment's end
(`SentCursor.max_val`) and records a FIN at its sequence number (`SentPost.fin_eq`). The plan
starts at or before SND.MAX (`hseq`, `PlanFacts.seq_le_max`); a SYN plan is at ISS with no text
(`hsyn`, `PlanFlagFacts.syn_at_iss`); once our FIN is sent a segment ends at or before SND.MAX, or
is the SYN (`hafter`). -/
theorem eceDataEnd_after_emit_le {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {lwB : PoolProofs.Lawful bR bM}
    {row row' : conn.Conn B E} {b : output.Built} {now end1 : U64} {n : Nat}
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row b.plan row' end1)
    (hpost : SentPost lwB row row' b now end1)
    (hseq : b.plan.seq.val ≤ row.send.max.val)
    (hsyn : b.plan.flags.val.testBit 1 = true →
      b.plan.seq = row.incarnation.send.iss ∧ b.plan.text = 0#u64 ∧ b.plan.flags.val.testBit 0 = false)
    (hafter : ∀ at0, row.send.fin = conn.Fin.Sent at0 →
      end1.val ≤ max row.send.max.val (row.send.iss.val + 1))
    (hn : n = b.plan.seq.val + b.plan.text.val - max row.send.max.val b.plan.seq.val) :
    max (TcpLayerTier1.eceDataEnd row'.send).val (row'.send.iss.val + 1) ≤
      max (TcpLayerTier1.eceDataEnd row.send).val (row.send.iss.val + 1) + n := by
  have hmax' : row'.send.max.val = max end1.val row.send.max.val := hcur.max_val
  have hiss' : row'.send.iss.val = row.send.iss.val := congrArg UScalar.val hcore.send_iss_eq
  -- a SYN plan is at ISS with no text
  have hsynv : (((b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true →
      b.plan.seq.val = row.send.iss.val ∧ b.plan.text.val = 0 := by
    intro h
    obtain ⟨a1, a2, -⟩ := hsyn (planSyn_bit1 h)
    exact ⟨congrArg UScalar.val a1, by rw [a2]; rfl⟩
  -- the segment's end: ISS + 1 (+ 1 with a FIN) for the SYN, else the plan's end and its FIN
  have hendS : (((b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true →
      end1.val ≤ row.send.iss.val + 1 +
        (if (((b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
          then 1 else 0) := by
    intro hs
    obtain ⟨e1, e2⟩ := hsynv hs
    rw [hcur.end_val]; repeat' split
    all_goals omega
  have hendN : (((b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false →
      end1.val = b.plan.seq.val + b.plan.text.val +
        (if (((b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
          then 1 else 0) := by
    intro hs
    rw [hcur.end_val, hs]
    simp
  by_cases hfb : (((b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
  · have hs' : row'.send.fin =
        conn.Fin.Sent (UScalar.mk (BitVec.ofNat 64 (b.plan.seq.val + b.plan.text.val))) := by
      change row'.incarnation.send.fin = _; rw [hpost.fin_eq, hfb]; rfl
    rw [TcpLayerTier1.eceDataEnd_val_of_sent hs', hmax', hiss']
    rw [ite_eq_left hfb] at hendS hendN
    cases hf : row.send.fin with
    | Sent at0 =>
      have h0 := hafter at0 hf
      rw [TcpLayerTier1.eceDataEnd_val_of_sent hf]
      omega
    | None | Queued =>
      rw [TcpLayerTier1.eceDataEnd_of_not_sent (send := row.send) (fun x hx => by rw [hf] at hx; cases hx)]
      cases hsb : (((b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8)
      · have h0 := hendN hsb
        omega
      · have h0 := hendS hsb
        omega
  · have hs' : row'.send.fin = row.send.fin := by
      change row'.incarnation.send.fin = _
      rw [hpost.fin_eq, ite_eq_right hfb]
    rw [ite_eq_right hfb] at hendS hendN
    cases hf : row.send.fin with
    | Sent at0 =>
      have h0 := hafter at0 hf
      rw [TcpLayerTier1.eceDataEnd_val_of_sent (hs'.trans hf), TcpLayerTier1.eceDataEnd_val_of_sent hf,
        hmax', hiss']
      omega
    | None | Queued =>
      rw [TcpLayerTier1.eceDataEnd_of_not_sent (send := row'.send) (fun x hx => by rw [hs', hf] at hx; cases hx),
        TcpLayerTier1.eceDataEnd_of_not_sent (send := row.send) (fun x hx => by rw [hf] at hx; cases hx),
        hmax', hiss']
      cases hsb : (((b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8)
      · have h0 := hendN hsb
        omega
      · have h0 := hendS hsb
        omega

theorem row_ecn_after_emit_of_prepared {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {out out' : Slice U8} {tx : Tx} {more : SendMore} {end1 now : U64}
    (rows : RowsInv mem laws config key s' cs l) (slot : SlotSome mem s' at_ row)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len)
    (span : TcpLayerSegmentFin.PlanTextSpan row s'.built.plan)
    (finOk : TcpLayerSegmentFin.FinOk row s'.built.plan)
    (flags : PlanFlagFacts row s'.built.plan)
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (write : output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built out = ok (true, out'))
    (sent : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok row')
    (core : SentCorePreserved row row')
    (cursor : SentCursor row s'.built.plan row' end1)
    (post : SentPost (bufLaw laws) row row' s'.built s'.clock end1)
    (encoded : Encodes (rowNet row.ends.network) tx.seg (tcpOcts out'.val))
    (seqEq : tx.seg.header.seq = UInt32.ofNat s'.built.plan.seq.val)
    (textEq : tx.seg.data.length = s'.built.plan.text.val)
    (synBit : tx.seg.header.flags.syn = s'.built.plan.flags.val.testBit 1)
    (finBit : tx.seg.header.flags.fin = s'.built.plan.flags.val.testBit 0)
    (noRst : tx.seg.header.flags.rst = false)
    (wireEct : tx.ect = ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1)))
    (trace : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key
      (rowNet row.ends.network) 0 tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened)
    (sendOk : SendOk (rowNet row.ends.network) (tcpLocalConfigOf config.receive_bytes key)
      inc.agreed inc.proto tx)
    (extent : end1.val - row.incarnation.send.una.val ≤ 1073741826)
    (bufBound : ∀ at' : U64, row.send.fin = conn.Fin.Sent at' → row.send.una.val ≤ at'.val →
      row.send_buffer.len.val < 2147483648)
    (closing : row.state = .Closing → row.send.una = row.send.iss → row.send.fin ≠ .Queued)
    (finCursor : tx.seg.header.flags.fin = true →
      row.incarnation.send.iss.val < row.incarnation.send.una.val ∨
      (s'.built.plan.text.val = 0 ∧ row.send_buffer.len.val = 0 ∧
        textStart row ≤ row.incarnation.send.max.val))
    (finResent : ∀ at0, row.incarnation.send.fin = conn.Fin.Sent at0 →
      s'.built.plan.flags.val.testBit 0 = true →
      s'.built.plan.seq.val + s'.built.plan.text.val = at0.val) :
    Fld.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ row) row'
      (Inc.appendOwn inc [.entry (.sent tx more)]) .ecn_sync := by
  have four : HasFourTuple row.state := ready.live
  have := ((rows.slot_wf at_ row slot).connected four).edge_lt_limit
  have := ((rows.slot_wf at_ row slot).connected four).irs_le_next
  have := ((rows.slot_wf at_ row slot).connected four).irs_min
  have := ((rows.slot_wf at_ row slot).connected four).keep_alive_from
  have := ((rows.slot_wf at_ row slot).connected four).last_heard
  have := ((rows.slot_wf at_ row slot).connected four).max_window_limit
  have := ((rows.slot_wf at_ row slot).connected four).next_le_edge
  have := ((rows.slot_wf at_ row slot).connected four).outstanding_since
  have := ((rows.slot_wf at_ row slot).connected four).receive_shift_le
  have := ((rows.slot_wf at_ row slot).connected four).rto_max
  have := ((rows.slot_wf at_ row slot).connected four).rto_min
  have := ((rows.slot_wf at_ row slot).connected four).send_shift_le
  have := ((rows.slot_wf at_ row slot).connected four).send_window_limit
  have := ((rows.slot_wf at_ row slot).connected four).una_since
  have := ((rows.slot_wf at_ row slot).connected four).window_fits_shift
  have := ((rows.slot_wf at_ row slot).connected four).window_limit
  have flight := ((rows.slot_wf at_ row slot).connected four).send_room
  have finPosition := ((rows.slot_wf at_ row slot).connected four).fin_sent
  have events := trace.events_ok
  have maxFar : row.send.max.val < seq.FAR.val :=
    Nat.lt_trans ready.max_lt (by unfold seq.LIMIT seq.FAR; decide)
  have newCount : newOctets inc.agreed inc.proto tx.seg =
      s'.built.plan.seq.val + s'.built.plan.text.val - max row.send.max.val s'.built.plan.seq.val := by
    apply TcpLayerTopTimersRowEmitActive.newOctets_of_sentBefore four matched noRst seqEq textEq
    · intro syn
      exact (flags.syn_at_iss (synBit.symm.trans syn)).2.1
    · exact prepared_text_starts_in_stream ready matched trace.1 events span sendOk seqEq textEq synBit noRst (span_of_room flight)
    · intro _
      exact ready.plan_facts.seq_le_max
    · intro positive
      have enough := (span positive).2.1
      have before : row.incarnation.send.una.val ≤ textStart row := by
        unfold textStart conn.Conn.send
        omega
      omega
    · intro _
      have ends := cursor.end_val
      change s'.built.plan.seq.val + s'.built.plan.text.val ≤ row.incarnation.send.una.val + 2147483648
      omega
    · omega
  have beforeFin (at' : U64) (fin : row.send.fin = .Sent at')
      (positive : 0 < s'.built.plan.text.val) :
      s'.built.plan.seq.val + s'.built.plan.text.val < row.send.max.val :=
    prepared_text_before_sent_fin ready matched events span (finPosition at' fin) bufBound fin positive
  have probeZero (positive : 0 < s'.built.plan.text.val)
      (extendsStream : row.send.max.val < s'.built.plan.seq.val + s'.built.plan.text.val) :
      (isProbe inc.agreed inc.proto tx.seg = true ↔ row.send.window.val = 0) := by
    have nonempty : tx.seg.data ≠ [] := by
      intro empty
      rw [empty, List.length_nil] at textEq
      omega
    exact TcpLayerTopTimersRowEmitActive.isProbe_iff_zero_window_of_synAcked four matched
      (prepared_text_has_iss ready positive)
      (prepared_new_text_has_syn_ack rows slot ready matched flags span events finPosition bufBound
        closing positive extendsStream)
      (ready.occupied_not_time_wait (Or.inl positive)) tx.seg nonempty
  have acknowledged (_ : row.send.una.val < row.ecn.reduced_until.val)
      (newText : 0 < newOctets inc.agreed inc.proto tx.seg) :
      ackedStreamOffset inc.agreed inc.proto + (row.ecn.reduced_until.val - row.send.una.val) ≤
        sentNew inc.agreed (entries inc.log) := by
    rw [newCount] at newText
    have positive : 0 < s'.built.plan.text.val := by omega
    have extendsStream : row.send.max.val < s'.built.plan.seq.val + s'.built.plan.text.val := by omega
    have noFin : row.send.fin = .None ∨ row.send.fin = .Queued := by
      cases fin : row.send.fin with
      | None => exact Or.inl rfl
      | Queued => exact Or.inr rfl
      | Sent at' => exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt extendsStream) (beforeFin at' fin positive))
    have synAcked := prepared_new_text_has_syn_ack rows slot ready matched flags span events finPosition bufBound
      closing positive extendsStream
    have allText := ackedPlusFlight_eq_sentNew_of_noFin four matched trace.1 events synAcked
      ready.una_max (by omega) noFin
    obtain ⟨_, _, _, _, _, _, _, _, _, marker, _⟩ := matched.ecn_sync four
    rw [TcpLayerTier1.ecnReductionCeiling_eq_max (synAcked.trans_le ready.una_max)] at marker
    omega
  have newTextSynSent (newText : 0 < newOctets inc.agreed inc.proto tx.seg) :
      row.send.iss.val < row.send.max.val := by
    rw [newCount] at newText
    exact (prepared_new_text_has_syn_ack rows slot ready matched flags span events finPosition bufBound
      closing (by omega) (by omega)).trans_le ready.una_max
  have covered : newOctets inc.agreed inc.proto tx.seg = 0 ∨
      s'.built.plan.seq.val + s'.built.plan.text.val ≤ (TcpLayerTier1.eceDataEnd row'.send).val := by
    rcases Nat.eq_zero_or_pos (newOctets inc.agreed inc.proto tx.seg) with noText | newText
    · exact Or.inl noText
    · rw [newCount] at newText
      exact Or.inr (dataEnd_covers_text_after_emit cursor post (fun at' fin => beforeFin at' fin (by omega)))
  have monotone := eceDataEnd_mono_after_emit cursor post flags finOk ready.iss_next
    (rows.send_max_le_buf at_ row slot four) (fun bit => finCursor (finBit.trans bit))
  obtain ⟨tos, tosRun, tosEq⟩ := prepare_row_tx_tos now hd at_ row rows prep selected slot
  have actualEct : tx.ect = ((tos.val % 4 == 2) || (tos.val % 4 == 1)) := by
    rw [wireEct, tosEq]
  -- once our FIN is sent a segment ends at or before SND.MAX, or is the SYN
  have afterFin : ∀ at0, row.send.fin = conn.Fin.Sent at0 →
      end1.val ≤ max row.send.max.val (row.send.iss.val + 1) := by
    intro at0 fin
    have endVal := cursor.end_val
    by_cases finB : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
    · -- the FIN again, at its own position (`fin_resent_at`), past SND.UNA and below SND.MAX
      have bit0 := planFin_bit0 finB
      obtain ⟨_, bit1, unaSeq, _, _⟩ := finOk bit0
      have atEq := finResent at0 fin bit0
      have noSyn : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false := by
        cases h : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8)
        · rfl
        · rw [planSyn_bit1 h] at bit1; cases bit1
      have unaAt : row.send.una.val ≤ at0.val := by
        change row.incarnation.send.una.val ≤ at0.val; omega
      have issMax : row.send.iss.val < row.send.max.val := by
        rcases finCursor (finBit.trans bit0) with h | ⟨_, _, h⟩
        · have := ready.una_max
          change row.incarnation.send.iss.val < row.incarnation.send.una.val at h
          change row.incarnation.send.una.val ≤ row.incarnation.send.max.val at this
          change row.incarnation.send.iss.val < row.incarnation.send.max.val
          omega
        · unfold textStart at h
          change max row.incarnation.send.una.val (row.incarnation.send.iss.val + 1) ≤
            row.incarnation.send.max.val at h
          change row.incarnation.send.iss.val < row.incarnation.send.max.val
          omega
      have atMax := TcpLayerTopTimersRowEmitResidual.finSent_lt_max matched events four issMax
        ready.una_max fin ((finPosition at0 fin).1 unaAt) (bufBound at0 fin unaAt)
      rw [endVal, noSyn, ite_eq_left finB]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · rw [endVal, ite_eq_right finB]
      by_cases synB : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true
      · obtain ⟨e1, e2, -⟩ := flags.syn_at_iss (planSyn_bit1 synB)
        have v1 := congrArg UScalar.val e1
        have v2 : s'.built.plan.text.val = 0 := by rw [e2]; rfl
        rw [ite_eq_left synB]
        change s'.built.plan.seq.val + s'.built.plan.text.val + 1 + 0 ≤
          max row.incarnation.send.max.val (row.incarnation.send.iss.val + 1)
        omega
      · rw [ite_eq_right synB]
        have seqLe := ready.plan_facts.seq_le_max
        rcases Nat.eq_zero_or_pos s'.built.plan.text.val with noText | positive
        · change s'.built.plan.seq.val + s'.built.plan.text.val + 0 + 0 ≤
            max row.incarnation.send.max.val (row.incarnation.send.iss.val + 1)
          omega
        · have hb := beforeFin at0 fin positive
          change s'.built.plan.seq.val + s'.built.plan.text.val < row.incarnation.send.max.val at hb
          change s'.built.plan.seq.val + s'.built.plan.text.val + 0 + 0 ≤
            max row.incarnation.send.max.val (row.incarnation.send.iss.val + 1)
          omega
  have dataEndLe := eceDataEnd_after_emit_le core cursor post ready.plan_facts.seq_le_max
    flags.syn_at_iss afterFin newCount
  obtain ⟨_, _, _, _, timer, _⟩ := sent_retransmit_timer _ _ _ _ s'.clock row row' s'.built ready.rto_ge sent
  exact TcpLayerTopTimersRowEmitActive.ecn_sync_after_emit four matched core cursor
    (fun ect => prepare_row_tx_ect now hd at_ row rows prep selected slot (wireEct ▸ ect))
    (TcpLayerTopTimersRowEmitActive.ect_clears_cwr _ _ _ _ tosRun actualEct synBit newCount probeZero)
    acknowledged (ecn_setup_agreed_after_write matched ready span flags synBit write encoded)
    (sent_cwr_matches_update post synBit newCount probeZero maxFar)
    post.ecn_ece_eq post.ecn_hold_kept post.ecn_reduced_eq (fun _ => timer)
    newCount newTextSynSent monotone covered dataEndLe

end TouchedFields

#print axioms finSent_lt_max

end TcpLayerTopTimersRowEmitResidual
