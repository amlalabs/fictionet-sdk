import TcpLayerTopRoundEmitBound
import TcpLayerTopRowRecoveryAck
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
import TcpLayerTopTimersRowEmitResidualRowFlags
import TcpLayerTopTimersRowEmitResidualPostSlot
import TcpLayerTopTimersRowEmitResidualRowEcn
import TcpLayerTopTimersRowEmitResidualTouched
import TcpLayerTopStreamR2
import TcpLayerTopStreamCwndBnd
import TcpLayerTopStreamRetx
import TcpLayerTopStreamR1Emit
import TcpLayerTopNoRttCleared
import TcpLayerTopTimersRowEmitResidualSynAckTs
import TcpLayerTopTimersRowEmitResidualReopens
import TcpLayerTopTimersRowEmitResidualMinimalDefs
import TcpLayerTopTimersRowEmitResidualUrgent
import TcpLayerTopTimersRowEmitResidualAgreed
import TcpLayerTopTimersRowEmitResidualHackAllow
import TcpLayerTopTimersRowEmitResidualKarn
import TcpLayerTopStreamFirstSyn
import TcpLayerTopStreamEceHold
import TcpLayerTopStreamGoBackEmit
import TcpLayerTopTimersRowEmitStreamSendData
import TcpLayerTopEmitSendOk

/-! # TcpLayerTopTimersRowEmitResidual: the row-emit step and RecordsInv from the minimal residual -/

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

/-- The first `<SYN,ACK>` the row emits carries Timestamps exactly when they are agreed, and
the row is past SYN-SENT: a SYN plan with ACK is `SYN ||| ACK` (`syn_flags`, never in SYN-SENT),
whose TS option is `stamps` (`write_wire_facts`). -/
theorem syn_ack_ts_stamps_of_emit {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (b : output.Built) (len : Usize) (out out' : Slice U8) (seg : Segment)
    (ready : PreparedRowReady iR iM eR eM row b len)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row b.plan)
    (hwr : output.Conn.write iR iM eR eM row b out = ok (true, out'))
    (hencs : Encodes (rowNet row.ends.network) seg (tcpOcts out'.val))
    (hff : PlanFlagFacts row b.plan)
    (hsyn : seg.header.flags.syn = b.plan.flags.val.testBit 1)
    (hack_bit : seg.header.flags.ack = b.plan.flags.val.testBit 4)
    (hsa : seg.isSynAck = true) :
    row.incarnation.state ≠ .SynSent ∧
      (!seg.tsValues.isEmpty) = (match row.incarnation.agreed.stamps with
        | .On => true | .Off => false) := by
  have hsy0 : seg.isSyn = true := by
    unfold Segment.isSynAck at hsa; exact (Bool.and_eq_true _ _ |>.mp hsa).1
  have hsy : seg.header.flags.syn = true := by unfold Segment.isSyn at hsy0; exact hsy0
  have hack1 : seg.header.flags.ack = true := by
    unfold Segment.isSynAck at hsa; exact (Bool.and_eq_true _ _ |>.mp hsa).2
  have hbit1 : b.plan.flags.val.testBit 1 = true := by rw [← hsyn]; exact hsy
  have hfl := hff.syn_flags hbit1
  have hnss : row.incarnation.state ≠ .SynSent := by
    intro h0
    rw [h0] at hfl
    have hb4 : b.plan.flags.val.testBit 4 = false := by rw [hfl]; unfold arrive.SYN; decide
    rw [hack_bit, hb4] at hack1; cases hack1
  have hsa_fl : b.plan.flags = arrive.SYN ||| arrive.ACK := by
    rw [hfl]; cases h0 : row.incarnation.state <;> simp_all
  have hb5 : b.plan.flags.val.testBit 5 = false := by
    rw [hsa_fl, UScalar.val_or]; unfold arrive.SYN arrive.ACK; decide
  have hb6 : b.plan.flags.val.testBit 6 = false := by
    rw [hsa_fl, UScalar.val_or]; unfold arrive.SYN arrive.ACK; decide
  have hb7 : b.plan.flags.val.testBit 7 = false := by
    rw [hsa_fl, UScalar.val_or]; unfold arrive.SYN arrive.ACK; decide
  have hb4 : b.plan.flags.val.testBit 4 = true := by
    rw [hsa_fl, UScalar.val_or]; unfold arrive.SYN arrive.ACK; decide
  obtain ⟨_, _, _, hts, _⟩ := TcpLayerTopTimersRowEmitActive.write_wire_facts _ _ _ _ row
    b len out out' seg ready hspan hb5 hb6 hb7 hwr hencs
  refine ⟨hnss, ?_⟩
  rw [hts, hbit1, hb4]
  cases row.incarnation.agreed.stamps <;> rfl

section ValidSentAndMinimalResidual

/-- The first SYN,ACK among the sent segments is the first SYN,ACK among our SYNs. -/
private theorem find_synAck_ourSyns (xs : List Tx) (first : Tx)
    (h : xs.find? (fun u => u.seg.isSynAck) = some first) :
    ((xs.map (·.seg)).filter (·.isSyn)).find? (·.isSynAck) = some first.seg := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    simp only [List.find?_cons] at h
    simp only [List.map_cons, List.filter_cons]
    by_cases hy : y.seg.isSynAck = true
    · simp only [hy] at h
      obtain rfl := Option.some.inj h
      have hs : y.seg.isSyn = true := by
        unfold Segment.isSynAck at hy; unfold Segment.isSyn; exact (Bool.and_eq_true _ _ |>.mp hy).1
      simp [hs, hy]
    · simp only [hy] at h
      by_cases hs : y.seg.isSyn = true
      · simp [hs, hy, ih h]
      · simp [hs, ih h]

/-- With no SYN,ACK among the sent segments and no initial SYN among our SYNs, we sent no SYN. -/
private theorem ourSyns_nil_of_none (xs : List Tx)
    (h1 : xs.find? (fun u => u.seg.isSynAck) = none)
    (h2 : ((xs.map (·.seg)).filter (·.isSyn)).any (·.isInitialSyn) = false) :
    (xs.map (·.seg)).filter (·.isSyn) = [] := by
  rw [List.filter_eq_nil_iff]
  intro s hs hsyn
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hs
  have hna : ¬ y.seg.isSynAck = true := by
    have := List.find?_eq_none.mp h1 y hy
    simpa using this
  have hni : y.seg.isInitialSyn = false := by
    rw [List.any_eq_false] at h2
    have := h2 y.seg (List.mem_filter.mpr ⟨hs, hsyn⟩)
    simpa using this
  unfold Segment.isSynAck at hna
  unfold Segment.isInitialSyn at hni
  unfold Segment.isSyn at hsyn
  cases hk : y.seg.header.flags.ack <;> simp_all

/-- `keepAliveForm`'s parts: SYN acknowledged, SND.UNA = SND.NXT, SEG.SEQ = SND.NXT - 1. -/
private theorem keepAliveForm_parts {st : SndState} {sg : Segment}
    (h : keepAliveForm st sg = true) :
    st.synAcked = true ∧ st.una = st.nxt ∧ sg.header.seq = st.nxt - 1 := by
  unfold keepAliveForm at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2, h.1.2⟩

/-- A segment of keep-alive form (RFC 9293 section 3.8.4) that the row emits is the native
keep-alive plan (`plan_new`): SEG.SEQ = SND.NXT - 1 with SND.MAX = SND.UNA, no text, a bare ACK. -/
theorem emit_keepAlive_plan {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {pl : output.Plan} {seg : Segment}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hc3 : (row.incarnation.send.una.val ≤ pl.seq.val ∧
      (row.incarnation.send.next.val ≤ pl.seq.val ∨ 0 < pl.text.val ∨
        (pl.flags &&& arrive.FIN) ≠ 0#u8)) ∨
      (pl.seq.val + 1 = row.incarnation.send.next.val ∧
        row.incarnation.send.max = row.incarnation.send.una ∧
        pl.text.val = 0 ∧ pl.flags = arrive.ACK))
    (hseq : seg.header.seq = UInt32.ofNat pl.seq.val)
    (hle : pl.seq.val ≤ row.incarnation.send.max.val)
    (hiss_una : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (_huna_nxt : row.incarnation.send.una.val ≤ row.incarnation.send.next.val)
    (_hnxt_max : row.incarnation.send.next.val ≤ row.incarnation.send.max.val)
    (hspan : row.incarnation.send.max.val - row.incarnation.send.una.val +
      finRoom row.incarnation.send.fin ≤ 1073741826)
    (hka : keepAliveForm (sndState inc.agreed inc.proto) seg = true) :
    pl.seq.val + 1 = row.incarnation.send.next.val ∧ row.incarnation.send.max = row.incarnation.send.una ∧
      pl.text.val = 0 ∧ pl.flags = arrive.ACK := by
  have a_iss : row.send.iss.val = row.incarnation.send.iss.val := rfl
  have a_una : row.send.una.val = row.incarnation.send.una.val := rfl
  have a_max : row.send.max.val = row.incarnation.send.max.val := rfl
  obtain ⟨hsa, hun, hsq⟩ := keepAliveForm_parts hka
  rcases hc3 with ⟨hge, _⟩ | h
  · exfalso
    by_cases hm : row.send.iss.val < row.send.max.val
    · obtain ⟨_, hsu, hsn, _⟩ := hrm0.snd_sync hft hm
      rw [hsu, hsn] at hun
      have hu := congrArg UInt32.toNat hun
      rw [TcpLayerArrive.ofNat32, TcpLayerArrive.ofNat32] at hu
      have hmu : row.incarnation.send.max.val = row.incarnation.send.una.val := by omega
      rw [hseq, hsn] at hsq
      have hq := congrArg UInt32.toNat hsq
      rw [TcpLayerArrive.ofNat32, UInt32.toNat_sub, TcpLayerArrive.ofNat32] at hq
      have h1v : (1 : UInt32).toNat = 1 := rfl
      rw [h1v] at hq
      omega
    · have hmi : row.send.max.val = row.send.iss.val := by omega
      have hnil := (hrm0.unsent_syn_no_syns hft hmi).1
      rw [TcpProtoSpec.sndState_synAcked_false_of_ourSyns_nil _ _ hnil] at hsa
      cases hsa
  · exact h

/-- **Build `RowEmitStepResidual` from `RowEmitMinimalStep`**, composing `SentPost`, `PostSlot`,
`rowMatchesInc_after_emit_of_minimal` (`rowMatchesInc_frame`), `syn_ack_ts_after_emit`,
`reopens_ok_after_emit`, `valid_sent_of_minimal`, and `sent_obl_of_minimal`! -/
theorem rowEmitStepResidual_of_minimal {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {end1 : U64}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s' cs l)
    (hNB : NotBeforeInv mem laws s' cs l)
    (hDue : DueInv mem laws s' cs l)
    (hslot : SlotSome mem s' at_ row)
    (hslot'' : SlotSome mem s'' at_ row')
    (hclk : s''.clock = s'.clock)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len)
    (hfinOk : TcpLayerSegmentFin.FinOk row s'.built.plan)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row s'.built.plan)
    (hnow : row.now = s'.clock)
    (hwr : output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built out = ok (true, out'))
    (hsent : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok row')
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row s'.built.plan row' end1)
    (hpost : SentPost (bufLaw laws) row row' s'.built s'.clock end1)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hrm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hencs : TcpProtoSpec.Encodes (rowNet row.ends.network) seg (tcpOcts out'.val))
    (hseq : seg.header.seq = UInt32.ofNat s'.built.plan.seq.val)
    (hack : seg.header.flags.ack = true → seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val)
    (hdlen : seg.data.length = s'.built.plan.text.val)
    (hsyn : seg.header.flags.syn = s'.built.plan.flags.val.testBit 1)
    (hfin : seg.header.flags.fin = s'.built.plan.flags.val.testBit 0)
    (hrelE : ∃ h, TcpLayerTopInv.TcpTopRel mem laws config key s' l h)
    (hprep : ∃ (s0 : Tcp M Bf Rn Rw Ow) (now0 : U64),
      (tcpTakes mem).LayerInst.prepare s0 now0 = ok (some hd, s'))
    (hsel : s'.prepared = .Row at_)
    (hmin : RowEmitMinimalStep mem laws config key s' s'' cs l at_ row row' init inc hd out' seg end1)
    (hreads : RowReads row inc)
    (hrecRow : RowRecovery row inc)
    (hsackRow : RowSackCong (runsLaw laws) row inc)
    (htw_live : ∀ c, SlotSome mem s' at_ c → TcpLayerTopInv.DeferredTwLive s'.clock c) :
    RowEmitStepResidual mem laws config key s' s'' cs l at_ row row' init inc hd out' seg := by
  let nm := slotRecordId at_ row
  let loc := emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg
  let tx : Tx :=
    { t := s'.clock.val, seg := seg, bytes := tcpOcts out'.val,
      ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1)),
      dontFragment := true
      loc := emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg
      isnChosenAt := TcpLayerTopTimersRowEmit.emitIsnChosenAt row seg }
  let more := rowSendMore row inc.pair
  let evs := emitCallsEvs nm inc.pair s'.clock.val tx more emitAuxNil
  let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
  have hft : HasFourTuple row.state := ready.live
  have hcnq : row.state = .Closing → row.send.una = row.send.iss → row.send.fin ≠ conn.Fin.Queued :=
    fun hc hu => hrm0.syn_unacked_fin_sent hft hu (Or.inr hc)
  have hplanF : PlanFlagFacts row s'.built.plan ∧
      HeldBelow mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row s'.built.plan := by
    obtain ⟨s0, now0, hp0⟩ := hprep
    exact prepare_row_plan_facts laws now0 hd at_ row hp0 hsel hslot
  have hff : PlanFlagFacts row s'.built.plan := hplanF.1
  have hsendP : SendOk (rowNet row.ends.network) (tcpLocalConfigOf config.receive_bytes key)
      inc.agreed inc.proto tx :=
    TcpLayerTopEmitSendOk.sendOk_of_ctx ⟨hR, hRows, hNB, hDue, hslot, hslot'', hclk, ready, hfinOk,
      hspan, hnow, hwr, hsent, hcore, hcur, hpost, hcs_nm, hrm0, hencs, hseq, hack, hdlen, hsyn,
      hfin, hrelE, hprep, hsel, hreads, hrecRow, hsackRow, htw_live⟩
  obtain ⟨_, hrel⟩ := hrelE
  have hclkInv := hrel.clock_inv
  have hroute_free : userRoute (entries inc.log) = none ∧ returnRoutes (entries inc.log) = [] := by
    obtain ⟨hr1, hr2⟩ := TcpLayerTopRouteFree.routeFree_of_kept hrel.kept.below hrel.kept.above hR
      hrm0.in_names inc (by rw [hcs_nm]; simp)
    exact ⟨hr2, hr1⟩
  have hno_wild : ∀ t b r, Entry.user t (.openActive none b r) ∉ entries inc.log :=
    TcpLayerTopRouteFree.noWildOpen_of_kept hrel.kept.below hrel.kept.above hR
      hrm0.in_names inc (by rw [hcs_nm]; simp)
  have hht_le : ∀ y ∈ entries inc.log, y.time ≤ s'.clock.val :=
    TcpLayerTopDataRelOnTime.inc_entries_time_le_of_host_le hR hclkInv.host_time_le
      hrm0.in_names inc (by rw [hcs_nm]; simp)
  have hpt_init : ∀ d ∈ init, ∀ ev ∈ d.proto, ev.time ≤ s'.clock.val := fun d hdm =>
    TcpLayerTopDataRelOnTime.inc_proto_time_le_of_host_le hR hclkInv.host_time_le
      hrm0.in_names d (by rw [hcs_nm]; exact List.mem_append_left _ hdm)
  have hpair_eq := hrm0.pair_eq hft
  have hbuf : ∃ st, mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref row.send_buffer.storage = ok st :=
    ⟨_, (bufLaw laws).as_ref row.send_buffer.storage⟩
  obtain ⟨hsrcP, hdstP, hrst_bit, hack_bit⟩ := emit_ports_from_pair mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len out out' seg inc.pair
    ready hspan hbuf hpair_eq hwr hencs
  have hack_iff : seg.header.flags.ack = true ↔ (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8 := by
    rw [hack_bit]
    have masked :
        (s'.built.plan.flags &&& arrive.ACK).val =
          if s'.built.plan.flags.val.testBit 4 then 16 else 0 := by
      rw [UScalar.val_and, show arrive.ACK.val = 2 ^ 4 by unfold arrive.ACK; decide, Nat.and_two_pow]
      cases s'.built.plan.flags.val.testBit 4 <;> rfl
    constructor
    · intro bit zero
      have value := congrArg UScalar.val zero
      rw [masked, bit] at value
      exact (by decide : (16 : Nat) ≠ 0) value
    · intro nonzero
      cases bit : s'.built.plan.flags.val.testBit 4
      · exfalso
        apply nonzero
        apply UScalar.eq_of_val_eq
        rw [masked, bit]; rfl
      · rfl
  have hno_rst : seg.header.flags.rst = false := hrst_bit.trans hff.no_rst
  have hsrcRow : seg.header.srcPort = UInt16.ofNat row.ends.local_port.val := by
    rw [hsrcP, ← hpair_eq]
    unfold endsToPair
    cases row.incarnation.ends.network <;> rfl
  have hdstRow : seg.header.dstPort = UInt16.ofNat row.ends.remote_port.val := by
    rw [hdstP, ← hpair_eq]
    unfold endsToPair
    cases row.incarnation.ends.network <;> rfl
  have hnet_eq : network inc.pair = some (rowNet row.ends.network) := by
    rw [← hpair_eq]
    unfold endsToPair rowNet network
    cases row.incarnation.ends.network <;> rfl
  have htr0 : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key
      (rowNet row.ends.network) 0 tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened := by
    have hrec0 := hR.1 nm hrm0.in_names
    rw [hcs_nm] at hrec0
    obtain ⟨net0, hnet0, _, htr⟩ := hrec0.2.2.2.2.2.2.2.2 inc (by simp)
    obtain rfl : net0 = rowNet row.ends.network := Option.some.inj (hnet0.symm.trans hnet_eq)
    exact htr
  rcases id htr0 with
    ⟨_, _, _, _, hvu0,
     _, _, _, _, _,
     hR1, _, _, _, _,
     _, _, _, _, _,
     _, _, _, _, _,
     _, _, _, _, hLR,
     _, _, _, _, _,
     _, _, _, _, _,
     _, _, _, _, _, _, _⟩
  have hports_mem := TcpLayerTopRecoverable.hostReads_entries_ports_localAddr hR hrm0.in_names inc
    (by rw [hcs_nm]; simp)
  have hports0 : ∀ y ∈ inc.proto.filterMap (fun e => match e with
      | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
      | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
      | _ => none),
      y = (seg.header.srcPort, seg.header.dstPort) := by
    intro q hq
    rw [hsrcP, hdstP]
    obtain ⟨e, he, hfe⟩ := List.mem_filterMap.mp hq
    obtain ⟨en, hen, hev⟩ := List.mem_filterMap.mp he
    cases en with
    | sent y n =>
      simp [Entry.event?] at hev; subst hev
      simp only [Option.some.injEq] at hfe
      have h1 := hports_mem.1 y n hen; rw [← hfe, h1.1, h1.2.1]
    | received y n =>
      simp [Entry.event?] at hev; subst hev
      simp only [Option.some.injEq] at hfe
      have h1 := hports_mem.2 y n hen; rw [← hfe, h1.1, h1.2.1]
    | wire w =>
      simp [Entry.event?] at hev; subst hev
      have hsh := htr0.1 (.wire w) hen
      cases w <;> simp at hsh hfe
    | user _ uc =>
      cases uc <;> simp [Entry.event?] at hev
      subst hev; simp at hfe
    | _ => simp [Entry.event?] at hev
  have hloc_eq : inc.pair.localSocket.address = (rowNet row.ends.network).localAddress := by
    rw [← hpair_eq]
    unfold endsToPair rowNet
    cases row.incarnation.ends.network <;> rfl
  have hloc_cons :
      (∀ i y n, i < (entries inc.log).length → (entries inc.log)[i]? = some (.sent y n) →
        n.localAddress = (rowNet row.ends.network).localAddress) ∧
      (∀ i y n, i < (entries inc.log).length → (entries inc.log)[i]? = some (.received y n) →
        n.localAddress = (rowNet row.ends.network).localAddress) := by
    refine ⟨fun i y n _ hi => ?_, fun i y n _ hi => ?_⟩
    · rw [← hloc_eq]; exact (hports_mem.1 y n (List.mem_of_getElem? hi)).2.2
    · rw [← hloc_eq]; exact (hports_mem.2 y n (List.mem_of_getElem? hi)).2.2
  have ht_proto : ∀ ev ∈ inc.proto, ev.time ≤ tx.t := by
    intro ev hev
    obtain ⟨e, he, hproj⟩ := List.mem_filterMap.mp hev
    have hte : ev.time = e.time := by
      cases e with
      | wire w => simp [Entry.event?] at hproj; subst hproj; rfl
      | sent x m => simp [Entry.event?] at hproj; subst hproj; rfl
      | received x m => simp [Entry.event?] at hproj; subst hproj; rfl
      | user t c =>
        cases c <;> simp [Entry.event?] at hproj
        subst hproj; rfl
      | _ => simp [Entry.event?] at hproj
    rw [hte]; exact hht_le e he
  -- The agreement after the segment (RFC 7323 sections 2.2, 2.3, 3.2): a segment without SYN
  -- leaves it, SYN-SENT has no peer SYN, and a `<SYN,ACK>` carries the row's options.
  have hag' : AgreedOk (rowNet row.ends.network).version
      (tcpLocalConfigOf config.receive_bytes key).rcvShiftWanted (inc.proto ++ [.sent tx])
      inc.agreed := by
    have hag0 := TcpLayerTopHandshakeReclaim.agreedOk_of_validTraceUntimed hvu0
    cases hb1 : s'.built.plan.flags.val.testBit 1
    · have hns : tx.seg.isSyn = false := by
        change seg.header.flags.syn = false; rw [hsyn, hb1]
      exact TcpLayerTopTimersRowEmitActive.agreedOk_after_emit_nonSyn hag0 hns
    · by_cases hss : row.state = .SynSent
      · exact TcpLayerTopTimersRowEmitActive.agreedOk_after_emit_synSent
          (TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent hss hrm0)
      · have hfl : s'.built.plan.flags = arrive.SYN ||| arrive.ACK := by
          have h := hff.syn_flags hb1
          have hss' : row.incarnation.state ≠ .SynSent := hss
          cases hst : row.incarnation.state <;> simp only [hst] at h <;>
            first | exact (hss' hst).elim | exact h
        have hb5 : s'.built.plan.flags.val.testBit 5 = false := by
          rw [hfl, UScalar.val_or]; unfold arrive.SYN arrive.ACK; decide
        have hb6 : s'.built.plan.flags.val.testBit 6 = false := by
          rw [hfl, UScalar.val_or]; unfold arrive.SYN arrive.ACK; decide
        have hb7 : s'.built.plan.flags.val.testBit 7 = false := by
          rw [hfl, UScalar.val_or]; unfold arrive.SYN arrive.ACK; decide
        have hb4 : s'.built.plan.flags.val.testBit 4 = true := by
          rw [hfl, UScalar.val_or]; unfold arrive.SYN arrive.ACK; decide
        obtain ⟨_, hws, _, hts, _⟩ := TcpLayerTopTimersRowEmitActive.write_wire_facts _ _ _ _ row
          s'.built hd.len out out' seg ready hspan hb5 hb6 hb7 hwr hencs
        rw [hb1, hb4] at hws hts
        have hsa : tx.seg.isSynAck = true := by
          change (seg.header.flags.syn && seg.header.flags.ack) = true
          rw [hsyn, hack_bit, hb1, hb4]; rfl
        obtain ⟨_, hrs, hss2, htsok, _⟩ := hrm0.agreed_sync hft hss
        obtain ⟨hscale, hshift, hpeer_ts⟩ := hrm0.agreed_scaling_sync hft hss
        have hrsync := hRows.receive_shift_sync at_ row hslot hft
        refine agreedOk_after_emit_synAck
          (TcpLayerTopTimersRowEmitActive.scalingIsOn row.agreed.scaling)
          (TcpLayerTopTimersRowEmitActive.stampsIsOn row.agreed.stamps) hag0 hsa ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · change seg.wsValues.isEmpty = _
          rw [hws]; cases row.incarnation.agreed.scaling <;> rfl
        · change seg.tsValues.isEmpty = _
          have h := hts
          cases hsc : row.incarnation.agreed.stamps <;>
            simp only [hsc, TcpLayerTopTimersRowEmitActive.stampsIsOn, Bool.false_or, Bool.true_or,
              Bool.and_false, Bool.not_true, Bool.or_false] at h ⊢ <;>
            cases hv : seg.tsValues.isEmpty <;> simp_all
        · cases hsc : row.agreed.scaling
          · have h := hscale.not.mp (by rw [hsc]; intro h0; cases h0)
            simp only [TcpLayerTopTimersRowEmitActive.scalingIsOn]
            cases hv : (peerSyns inc.proto).any (fun s => !s.wsValues.isEmpty)
            · rfl
            · exact absurd hv h
          · have h := hscale.mp hsc
            simp only [TcpLayerTopTimersRowEmitActive.scalingIsOn]; exact h.symm
        · intro hon
          have hsc : row.agreed.scaling = .On := by
            cases h : row.agreed.scaling
            · rw [h] at hon; cases hon
            · rfl
          refine ⟨?_, ?_⟩
          · rw [hrs]
            exact (rshift_on_off hrsync hss).1 hsc
          · obtain ⟨ps, hps, sc, hsc', he⟩ := hshift hsc
            exact ⟨ps, hps, sc, hsc', by rw [hss2]; exact he⟩
        · intro hoff
          have hsc : row.agreed.scaling = .Off := by
            cases h : row.agreed.scaling
            · rfl
            · rw [h] at hoff; cases hoff
          refine ⟨?_, ?_⟩
          · rw [hrs]
            exact (rshift_on_off hrsync hss).2 hsc
          · rw [hss2]; exact hreads.shift_off hft hss hsc
        · rw [htsok]; cases row.incarnation.agreed.stamps <;> rfl
        · intro hon
          apply hpeer_ts
          cases h : row.agreed.stamps
          · rw [h] at hon; cases hon
          · rfl
  -- RFC 7323 section 5.4 while Timestamps are agreed: in SYN-SENT no octet is sent
  -- (`SynSentFresh.bytes_zero`, `PlanFlagFacts.synSent_only`); past it the stamps are On
  -- (`agreed_sync`) and `ts_sync` across the emit bounds the octets of each millisecond.
  have hts_clock : inc.agreed.tsOk = true →
      (txs (inc.proto ++ [.sent tx])).any
        (fun t => t.seg.tsValues.any (fun q => !t.seg.header.flags.rst || q.1 != 0)) = true →
      TsClockOk (tcpLocalConfigOf config.receive_bytes key).clock 0
        (bytesSent (inc.proto ++ [.sent tx])) mslMs := by
    intro htsok _
    apply TcpLayerTopTimersRowEmitActive.tsClockOk_after_emit
    by_cases hss : row.state = .SynSent
    · have hfresh := hreads.syn_sent hss
      have htext : s'.built.plan.text = 0#u64 := (hff.synSent_only hss).1
      have hnil : seg.data = [] := by
        apply List.eq_nil_of_length_eq_zero
        rw [hdlen, htext]; rfl
      have hz : ∀ t, bytesSent (inc.proto ++ [.sent tx]) t = 0 := by
        intro t
        have h0 := hfresh.bytes_zero t
        simp only [bytesSent, txs, List.filterMap_append, List.filter_append, List.map_append,
          List.sum_append] at h0 ⊢
        rw [h0, Nat.zero_add]
        by_cases hle : tx.t ≤ t <;> simp [Event.tx?, hle, tx, hnil]
      intro t
      rw [hz t]
      split <;> simp
    · obtain ⟨_, _, _, htsok', _⟩ := hrm0.agreed_sync hft hss
      have hst0 : row.agreed.stamps = .On := by
        cases h : row.agreed.stamps
        · rw [h, htsok] at htsok'; cases htsok'
        · rfl
      have hst' : row'.agreed.stamps = .On := by
        change row'.incarnation.agreed.stamps = .On
        rw [hcore.agreed_eq]; exact hst0
      have h := ts_sync_of_emit (more := more) (tx := tx) [] ready hnow hcore hpost hrm0 rfl
        hno_rst hdlen hack_iff hack hplanF.2 (fun hss => (hreads.syn_sent hss).stamps_off)
      dsimp only [TcpLayerTopFrame.Fld.holds] at h
      obtain ⟨_, _, _, hstep, _⟩ := h (hcore.hasFourTuple_iff.mpr hft) hst'
      have hproto2 : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
      rw [hproto2] at hstep
      exact hstep
  -- RFC 5681 section 4.2: a bare ACK that is no window update spends an arrival's credit.
  have hack_allow : bareAck inc.agreed inc.proto seg = true →
      windowUpdate inc.agreed inc.proto seg = false → 0 < (ackAllowance inc.agreed inc.proto).1 := by
    have hwfA := hRows.slot_wf at_ row hslot
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, w_ftA⟩ := id hwfA
    obtain ⟨_, _, a_una_nxt, _⟩ := w_ftA hft
    obtain ⟨_, _, _, _, _, _, _, _, _, a_shift, _, _, a_next_edge, a_kept, _, a_edge_lt, _⟩ := w_ftA hft
    have hrsync := hRows.receive_shift_sync at_ row hslot hft
    exact hack_allow_of_emit hrm0 ready hspan hwr hencs hff hplanF.2 hseq hack hdlen hsyn hfin
      a_una_nxt (hRows.syn_una_iss_sync at_ row hslot hft).2 hwfA.1 a_kept a_shift
      (by change row.recv.next.val ≤ seq.LIMIT.val - 2; omega)
      (TcpLayerTopHandshakeReclaim.agreedOk_of_validTraceUntimed hvu0)
      (fun hss hsc => (rshift_on_off hrsync hss).2 hsc)
      hvu0.2.2.2.2.2.2.2.2.2.2
  -- RFC 5681 section 4.2: a bare ACK that updates the window with no credit left follows a
  -- RECEIVE that returned octets since the last ACK-bearing segment sent (`ack_owed_read`).
  have hwu_emit : bareAck inc.agreed inc.proto seg = true →
      windowUpdate inc.agreed inc.proto seg = true →
      (ackAllowance inc.agreed inc.proto).1 = 0 → ReadSinceAck (entries inc.log) := by
    have hwfA := hRows.slot_wf at_ row hslot
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, w_ftA⟩ := id hwfA
    obtain ⟨_, _, a_una_nxt, _⟩ := w_ftA hft
    exact hwu_of_emit hrm0 ready hspan hwr hencs hff hplanF.2 hseq hdlen hsyn hfin
      a_una_nxt (hRows.syn_una_iss_sync at_ row hslot hft).2 hvu0.2.2.2.2.2.2.2.2.2.2
  -- RFC 9293 section 3.10.7.4 (TIME-WAIT): the prepared row is live at the prepare's clock
  -- (`prepare_row_tw_live`), and its deadline is `min (twAnchor + 2 MSL) FAR` (`time_wait_exact`).
  have hntw : timeWait inc.agreed inc.proto = true → s'.clock.val < twAnchor inc.agreed inc.proto + 2 * mslMs := by
    intro htwS
    have hst : row.state = .TimeWait := by
      have hs := (hrm0.state_sync hft).1
      rw [htwS] at hs
      cases h : row.state <;> simp [h] at hs
      rfl
    have hne_cl : row.state ≠ .Closed := by rw [hst]; exact fun h => by cases h
    have hact : ActiveRowInc mem laws s' cs l at_ row inc :=
      ⟨hslot, hne_cl, by rw [hcs_nm]; simp, hrm0⟩
    exact (htw_live row hslot).lt_anchor hst (hNB.time_wait_exact at_ row inc hact hst)
  have hvalid_sent : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key
      (rowNet row.ends.network) 0 inc.agreed (proj (entries inc.log ++ [Entry.sent tx more])) :=
    valid_sent_of_minimal hft hrm0 hvu0 hports0 ht_proto hts_clock
      hack_allow hag' hntw hsendP
  have hvu' : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key
      (rowNet row.ends.network) 0 inc.agreed (inc.proto ++ [.sent tx]) := by
    change ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key
      (rowNet row.ends.network) 0 inc.agreed (proj (entries inc.log) ++ [.sent tx])
    rw [← TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent]; exact hvalid_sent
  have hwf0 := hRows.slot_wf at_ row hslot
  obtain ⟨_, _, _, _, _, _, w_sack, _, _, _, _, _, _, _, _, w_ft0⟩ := id hwf0
  obtain ⟨_, f_iss_una, f_una_nxt, f_nxt_max, _, f_max_span, f_wnd, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, f_fin_slot, _⟩ := w_ft0 hft
  have hfin_lt_max : ∀ at' : U64, row.send.fin = conn.Fin.Sent at' →
      at'.val < row.incarnation.send.max.val := fun at' h => (hreads.fin_past_iss hft at' h).2
  have hsr_fin_buf : row.state = .SynReceived → row.send.una = row.send.iss →
      s'.built.plan.flags.val.testBit 0 = true → row.send_buffer.len = 0#usize :=
    fun hsr _ hb => hff.synRecv_fin_empty hsr hb
  -- A FIN that goes again goes at its own position: a resend says so, and a FIN at SND.NXT with
  -- SND.NXT <= at is the whole queue (`FinOk`), whose end is at (`slot_wf`).
  have hfin_resent_at : ∀ at0, row.incarnation.send.fin = conn.Fin.Sent at0 →
      s'.built.plan.flags.val.testBit 0 = true →
      s'.built.plan.seq.val + s'.built.plan.text.val = at0.val := by
    intro at0 hs hb
    rcases hff.fin_sent_fresh hb at0 hs with h | ⟨hseqn, hni⟩
    · exact h
    rcases hff.fin_sent_at_ge hb at0 hs with h | hle
    · exact h
    have hseqv : s'.built.plan.seq.val = row.incarnation.send.next.val := by rw [hseqn]
    have hniv : row.incarnation.send.next.val ≠ row.incarnation.send.iss.val := fun e =>
      hni (UScalar.eq_of_val_eq e)
    have hiu : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := f_iss_una
    have hun : row.incarnation.send.una.val ≤ row.incarnation.send.next.val := f_una_nxt
    have hat := (f_fin_slot at0 hs).1 (by change row.incarnation.send.una.val ≤ at0.val; omega)
    unfold textStart at hat
    change at0.val = max row.incarnation.send.una.val (row.incarnation.send.iss.val + 1) +
      row.send_buffer.len.val at hat
    obtain ⟨-, -, hu_seq, hend_ge, hend_le⟩ := hfinOk hb
    by_cases hu : row.send.una = row.send.iss
    · have huv : row.incarnation.send.una.val = row.incarnation.send.iss.val := congrArg UScalar.val hu
      have hlen : row.send_buffer.len = 0#usize := by
        rcases (hRows.syn_una_iss_sync at_ row hslot hft).2 hu with h | h | h | h
        · have h0 := (hff.synSent_only h).2.1
          rw [h0] at hb; cases hb
        · exact hsr_fin_buf h hu hb
        · exact hrm0.syn_unacked_no_text hft hu h
        · exact hreads.closing_no_text h hu
      have hl : row.send_buffer.len.val = 0 := by rw [hlen]; rfl
      rcases Nat.eq_zero_or_pos s'.built.plan.text.val with ht | ht
      · omega
      · have := hend_le ht; omega
    · have hne : row.incarnation.send.una.val ≠ row.incarnation.send.iss.val := fun e =>
        hu (UScalar.eq_of_val_eq e)
      rcases Nat.eq_zero_or_pos s'.built.plan.text.val with ht | ht
      · omega
      · have := hend_le ht; omega
  -- RFC 9293 section 3.8.6.2.1: a segment ending past SND.MAX is the SYN at ISS (`syn_at_iss`),
  -- new text within the send window or the persist probe at SND.UNA = SND.MAX (`PlanOk`), or
  -- ends at SND.MAX with the FIN, which has not gone (`hfin_resent_at`, `FinPastIss`): one octet
  -- past SND.MAX, the octet `slot_wf` keeps for it (`finRoom`).
  have hceil : row.send.max.val < end1.val →
      end1.val < seq.LIMIT.val ∧ end1.val - row.send.una.val + finRoom row'.send.fin ≤ 1073741826 := by
    intro hgt
    have hev := hcur.end_val
    have hsq : s'.built.plan.seq.val ≤ row.incarnation.send.max.val := ready.plan_facts.seq_le_max
    have hsp : row.incarnation.send.max.val - row.incarnation.send.una.val +
      finRoom row.incarnation.send.fin ≤ 1073741826 := f_max_span.1
    have hwnd : row.incarnation.send.window.val ≤ 1073741824 := f_wnd
    have hiu : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := f_iss_una
    have hun : row.incarnation.send.una.val ≤ row.incarnation.send.next.val := f_una_nxt
    have hnm : row.incarnation.send.next.val ≤ row.incarnation.send.max.val := f_nxt_max
    have hr1 := finRoom_le_one row.incarnation.send.fin
    have hroom' : finRoom row'.incarnation.send.fin =
        if (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
        then 0 else finRoom row.incarnation.send.fin := by
      rw [hpost.fin_eq]; split <;> rfl
    change row.incarnation.send.max.val < end1.val at hgt
    have hfinbit : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
        s'.built.plan.flags.val.testBit 0 = true := by
      intro hfin_b
      have hne0 : (s'.built.plan.flags &&& arrive.FIN) ≠ 0#u8 := by
        intro h0; exact (bne_iff_ne.mp hfin_b) ((syn_fin_fin_eq _).mpr h0)
      have hv : (s'.built.plan.flags &&& arrive.FIN).val ≠ 0 := fun h0 => hne0 (UScalar.eq_of_val_eq h0)
      rw [UScalar.val_and] at hv
      have hf1 : arrive.FIN.val = 2 ^ 0 := by unfold arrive.FIN; decide
      rw [hf1, Nat.and_two_pow] at hv
      cases hb : s'.built.plan.flags.val.testBit 0 <;> simp [hb] at hv; rfl
    have hsynbit : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true →
        s'.built.plan.flags.val.testBit 1 = true := by
      intro hsyn_b
      have hne0 : (s'.built.plan.flags &&& arrive.SYN) ≠ 0#u8 := by
        intro h0; exact (bne_iff_ne.mp hsyn_b) ((syn_fin_syn_eq _).mpr h0)
      have hv : (s'.built.plan.flags &&& arrive.SYN).val ≠ 0 := fun h0 => hne0 (UScalar.eq_of_val_eq h0)
      rw [UScalar.val_and] at hv
      have hf1 : arrive.SYN.val = 2 ^ 1 := by unfold arrive.SYN; decide
      rw [hf1, Nat.and_two_pow] at hv
      cases hb : s'.built.plan.flags.val.testBit 1 <;> simp [hb] at hv; rfl
    -- The FIN ends at SND.MAX + 1 only when it has not gone.
    have hfin_end : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
        s'.built.plan.seq.val + s'.built.plan.text.val = row.incarnation.send.max.val →
        finRoom row.incarnation.send.fin = 1 := by
      intro hfin_b heq
      cases hf : row.incarnation.send.fin with
      | None => rfl
      | Queued => rfl
      | Sent at0 =>
        have h1 := hfin_resent_at at0 hf (hfinbit hfin_b)
        have h2 := hfin_lt_max at0 hf
        change at0.val < row.incarnation.send.max.val at h2
        omega
    -- No position the segment takes reaches `LIMIT`: it ends by the end of the send sequence
    -- space (`sendEnd`), the queue's end plus the FIN's octet, which `slot_wf` keeps below it.
    have hLim : end1.val < seq.LIMIT.val := by
      have hse : sendEnd row + 3 + isnRoom row ≤ seq.LIMIT.val := f_max_span.2
      suffices h : end1.val ≤ sendEnd row by omega
      have hterm : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
          (match row.incarnation.send.fin with
            | .Sent at' => if row.incarnation.send.una.val ≤ at'.val then 1 else 0
            | _ => 1) = 1 := by
        intro hF
        have hbit0 := hfinbit hF
        obtain ⟨_, _, huna_le, _, _⟩ := hfinOk hbit0
        cases hf : row.incarnation.send.fin with
        | None => rfl
        | Queued => rfl
        | Sent at0 =>
          dsimp only
          have hle0 : row.incarnation.send.una.val ≤ at0.val := by
            rcases hff.fin_sent_at_ge hbit0 at0 hf with h | h <;> omega
          simp only [hle0, ↓reduceIte]
      have hmb := hRows.send_max_le_buf at_ row hslot hft
      unfold sendEnd textStart at hmb ⊢
      dsimp only [conn.Conn.send] at hmb ⊢
      by_cases hS : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true
      · obtain ⟨hseq_iss, htext0, hnofin⟩ := hff.syn_at_iss (hsynbit hS)
        have hsqv : s'.built.plan.seq.val = row.incarnation.send.iss.val := by rw [hseq_iss]
        have htv : s'.built.plan.text.val = 0 := by rw [htext0]; rfl
        have hF : ¬ (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true :=
          fun h => by rw [hfinbit h] at hnofin; cases hnofin
        simp only [hS, hF, ite_true, ite_false, Bool.false_eq_true] at hev
        omega
      have hS' : ¬ (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true := hS
      simp only [hS', ite_false, Bool.false_eq_true] at hev
      by_cases hF : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
      · have ht1 := hterm hF
        simp only [hF, ↓reduceIte] at hev
        rcases Nat.eq_zero_or_pos s'.built.plan.text.val with ht0 | htpos
        · -- A FIN alone past SND.MAX goes at SND.MAX, with nothing sent past the queue.
          have heq : s'.built.plan.seq.val + s'.built.plan.text.val = row.incarnation.send.max.val := by
            omega
          have hr := hfin_end hF heq
          cases hf : row.incarnation.send.fin with
          | Sent at0 => rw [hf] at hr; simp [finRoom] at hr
          | None => rw [hf] at hmb ht1; dsimp only at hmb ht1 ⊢; omega
          | Queued => rw [hf] at hmb ht1; dsimp only at hmb ht1 ⊢; omega
        · have hsp2 := (hspan htpos).2.1
          cases hf : row.incarnation.send.fin with
          | Sent at0 =>
            simp only [hf] at ht1 ⊢
            split_ifs at ht1 ⊢
            omega
          | None => simp only [hf] at ht1 ⊢; omega
          | Queued => simp only [hf] at ht1 ⊢; omega
      · simp only [hF, Bool.false_eq_true, ite_false, ↓reduceIte] at hev
        have hterm0 : 0 ≤ (match row.incarnation.send.fin with
            | .Sent at' => if row.incarnation.send.una.val ≤ at'.val then 1 else 0
            | _ => 1) := Nat.zero_le _
        rcases Nat.eq_zero_or_pos s'.built.plan.text.val with ht0 | htpos
        · omega
        · have hsp2 := (hspan htpos).2.1
          omega
    refine ⟨hLim, ?_⟩
    change end1.val - row.incarnation.send.una.val + finRoom row'.incarnation.send.fin ≤ 1073741826
    rw [hroom']
    by_cases hS : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true
    · obtain ⟨hseq_iss, htext0, hnofin⟩ := hff.syn_at_iss (hsynbit hS)
      have hsqv : s'.built.plan.seq.val = row.incarnation.send.iss.val := by rw [hseq_iss]
      have htv : s'.built.plan.text.val = 0 := by rw [htext0]; rfl
      have hF : ¬ (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true :=
        fun h => by rw [hfinbit h] at hnofin; cases hnofin
      rw [ite_eq_right hF]
      simp only [hS, hF, ite_true, ite_false, Bool.false_eq_true] at hev
      omega
    have hS' : ¬ (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true := hS
    simp only [hS', ite_false, Bool.false_eq_true] at hev
    -- Text sent before or nothing new: the segment ends by SND.MAX, with the FIN one past it.
    have hold_end : s'.built.plan.seq.val + s'.built.plan.text.val ≤ row.incarnation.send.max.val →
        end1.val - row.incarnation.send.una.val +
          (if (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
            then 0 else finRoom row.incarnation.send.fin) ≤ 1073741826 := by
      intro hle
      by_cases hF : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
      · rw [ite_eq_left hF]; rw [ite_eq_left hF] at hev
        have heq : s'.built.plan.seq.val + s'.built.plan.text.val = row.incarnation.send.max.val := by omega
        have := hfin_end hF heq
        omega
      · rw [ite_eq_right hF]; rw [ite_eq_right hF] at hev
        omega
    rcases Nat.eq_zero_or_pos s'.built.plan.text.val with ht0 | htpos
    · exact hold_end (by omega)
    obtain ⟨source, hss, hsk, hpl⟩ := ready.plan_origin htpos
    have hsackS : TcpLayerSackInv.SackBoardInv (runsLaw laws) source := by
      have hss' : source.incarnation.send = row.incarnation.send := hss
      unfold TcpLayerSackInv.SackBoardInv; rw [hsk, hss']; exact w_sack
    have hpo := TcpLayerSegmentOut.plan_ok _ _ _ _ source s'.built.plan hpl
      (TcpLayerSackInv.hlost_of_sack_inv (runsLaw laws) hsackS)
    have hss' : source.incarnation.send = row.incarnation.send := hss
    unfold TcpLayerSegmentOut.PlanOk TcpLayerSegmentOut.LimitedTransmitPlan at hpo
    rw [hss'] at hpo
    -- New text within the send window from SND.UNA.
    have hnew : s'.built.plan.seq.val + s'.built.plan.text.val ≤
        row.incarnation.send.una.val + 1073741824 →
        end1.val - row.incarnation.send.una.val +
          (if (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
            then 0 else finRoom row.incarnation.send.fin) ≤ 1073741826 := by
      intro hle
      by_cases hF : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
      · rw [ite_eq_left hF]; rw [ite_eq_left hF] at hev; omega
      · rw [ite_eq_right hF]; rw [ite_eq_right hF] at hev; omega
    rcases hpo with ⟨hseqn, h0 | ⟨hw, -⟩ | ⟨h1, -, hmu, -⟩ | ⟨-, -, -, -, -, -, hw, -⟩⟩ | ⟨-, h0⟩ |
        ⟨-, hle, -, -⟩ | ⟨-, h0, -⟩
    · omega
    · have hmin_le := Nat.min_le_left row.incarnation.send.window.val
        source.incarnation.congestion.cwnd.val
      have hsqv : s'.built.plan.seq.val = row.incarnation.send.next.val := by rw [hseqn]
      exact hnew (by omega)
    · have hmuv : row.incarnation.send.max.val = row.incarnation.send.una.val := by rw [hmu]
      have hsqv : s'.built.plan.seq.val = row.incarnation.send.next.val := by rw [hseqn]
      exact hnew (by omega)
    · have hsqv : s'.built.plan.seq.val = row.incarnation.send.next.val := by rw [hseqn]
      exact hnew (by omega)
    · omega
    · exact hold_end (by omega)
    · omega
  have hend_span : end1.val - row.incarnation.send.una.val ≤ 1073741826 := by
    by_cases hgt : row.send.max.val < end1.val
    · have := (hceil hgt).2
      dsimp only [conn.Conn.send] at this
      omega
    · change ¬ row.incarnation.send.max.val < end1.val at hgt
      have hsp : row.incarnation.send.max.val - row.incarnation.send.una.val +
        finRoom row.incarnation.send.fin ≤ 1073741826 := f_max_span.1
      omega
  -- With the FIN bit planned the whole queue lies below the segment's end
  -- (`FinOk`), and the end is within `hend_span` of SND.UNA.
  have hbuf_fin : s'.built.plan.flags.val.testBit 0 = true →
      row.send_buffer.len.val < 2147483648 := by
    intro hbit0
    obtain ⟨-, -, -, hend_ge, -⟩ := hfinOk hbit0
    have hev := hcur.end_val
    split_ifs at hev <;> omega
  -- The queued FIN sits at the end of the queue (`slot_wf`), below SND.MAX (`FinPastIss`),
  -- and SND.MAX is within 2^30 + 2 of SND.UNA.
  have hbuf_lt : ∀ at' : U64, row.send.fin = conn.Fin.Sent at' → row.send.una.val ≤ at'.val →
      row.send_buffer.len.val < 2147483648 := by
    intro at' hs hle
    have hat := (f_fin_slot at' hs).1 hle
    have hlt := hfin_lt_max at' hs
    have hsp : row.incarnation.send.max.val - row.incarnation.send.una.val +
      finRoom row.incarnation.send.fin ≤ 1073741826 := f_max_span.1
    unfold textStart at hat
    change at'.val = max row.incarnation.send.una.val (row.incarnation.send.iss.val + 1) +
      row.send_buffer.len.val at hat
    omega
  have hseq_ka := hplanF.2.2.2.1 (runsLaw laws) f_iss_una f_una_nxt ready.next_max
  have hseq_ge : row.incarnation.send.una.val ≤ s'.built.plan.seq.val ∨
      s'.built.plan.seq.val + 1 = row.incarnation.send.una.val := by
    rcases hseq_ka with h | ⟨h1, h2, -, -⟩
    · exact Or.inl h.1
    · right
      have h2v : row.incarnation.send.max.val = row.incarnation.send.una.val := congrArg UScalar.val h2
      have hnm : row.incarnation.send.next.val ≤ row.incarnation.send.max.val := ready.next_max
      have hun : row.incarnation.send.una.val ≤ row.incarnation.send.next.val := f_una_nxt
      omega
  have hfin_cur2 : seg.header.flags.fin = true →
      row.incarnation.send.iss.val < row.incarnation.send.una.val ∨
      (s'.built.plan.text.val = 0 ∧ row.send_buffer.len.val = 0 ∧
        textStart row ≤ s'.built.plan.seq.val ∧
        s'.built.plan.seq.val ≤ row.incarnation.send.max.val) := by
    intro hf
    exact emitStep_hfin_cursor hff hfinOk ready.plan_facts.seq_le_max f_iss_una f_una_nxt
      (fun at' hf' hle => (f_fin_slot at' hf').1 hle)
      ((hRows.syn_una_iss_sync at_ row hslot hft).2) hsr_fin_buf
      (fun h1 h2 => hrm0.syn_unacked_no_text hft h2 h1) hreads.closing_no_text hfin_resent_at
      (hfin.symm.trans hf)
  have hfin_cursor : seg.header.flags.fin = true →
      row.incarnation.send.iss.val < row.incarnation.send.una.val ∨
      (s'.built.plan.text.val = 0 ∧ row.send_buffer.len.val = 0 ∧
        textStart row ≤ row.incarnation.send.max.val) := fun hf =>
    (hfin_cur2 hf).imp id (fun h => ⟨h.1, h.2.1, h.2.2.1.trans h.2.2.2⟩)
  have hurg_active :
      let loc := emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg
      row.incarnation.send_cold.urgent_active = true →
      seg.header.flags.rst = false → seg.header.flags.syn = false →
      keepAliveForm (sndState inc.agreed inc.proto) seg = false →
      ∀ iss, (sndState inc.agreed inc.proto).iss = some iss →
        match urgentEndOffset (entries inc.log) with
        | none => loc.sndUp = none
        | some off =>
          let segOff := segStreamOffset inc.agreed inc.proto seg.header.seq
          if ackedStreamOffset inc.agreed inc.proto < off ∧ segOff < off then
            if off - segOff < 2 ^ 31 then loc.sndUp = some (iss + 1 + UInt32.ofNat off)
            else
              ∃ up, loc.sndUp = some up ∧
                lt32 seg.header.seq up = true ∧ 65536 ≤ (up - seg.header.seq).toNat
          else loc.sndUp = none := by
    have hsp : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826 :=
      span_of_room (hwf0.connected hft).2.2.2.2.2.1
    refine emitStep_hurg_active (bufLaw laws) (runsLaw laws) htr0 hrm0 hft f_iss_una ready.una_max hsp
      (hRows.send_max_le_buf at_ row hslot hft) (fun at' hs => f_fin_slot at' hs)
      (hreads.fin_past_iss hft) hseq ready.plan_facts.seq_le_max hseq_ge ?_
    intro hka1
    rcases hseq_ka with hge | ⟨_, h2, htext, hfl⟩
    · exfalso
      have h1 : row.send.una.val ≤ s'.built.plan.seq.val := hge.1
      omega
    have hb5 : s'.built.plan.flags.val.testBit 5 = false := by rw [hfl]; unfold arrive.ACK; decide
    have hb6 : s'.built.plan.flags.val.testBit 6 = false := by rw [hfl]; unfold arrive.ACK; decide
    have hb7 : s'.built.plan.flags.val.testBit 7 = false := by rw [hfl]; unfold arrive.ACK; decide
    obtain ⟨_, _, _, _, _, _, _, hurgw⟩ := TcpLayerTopTimersRowEmitActive.write_wire_facts _ _ _ _ row
      s'.built hd.len out out' seg ready hspan hb5 hb6 hb7 hwr hencs
    refine ⟨congrArg UScalar.val h2, ?_, ?_, ?_, ?_⟩
    · rw [hack_bit, hfl]; unfold arrive.ACK; decide
    · rw [hfin, hfl]; unfold arrive.ACK; decide
    · rw [hurgw]
      have hnot : ¬ row.incarnation.send.una.val ≤ s'.built.plan.seq.val := by
        change ¬ row.send.una.val ≤ s'.built.plan.seq.val; omega
      simp [hnot]
    · rw [hdlen]; exact htext
  have hprev_ts : ∀ first, (txs inc.proto).find? (fun u => u.seg.isSynAck) = some first →
      (!first.seg.tsValues.isEmpty) = inc.agreed.tsOk := by
    intro first hf
    obtain ⟨hns, hts⟩ := hrm0.syn_ack_ts_stamps hft first.seg (find_synAck_ourSyns _ first hf)
    obtain ⟨_, _, _, htsOk, _⟩ := hrm0.agreed_sync hft hns
    rw [htsOk]; exact hts
  -- RFC 9293 section 3.8.4 (MUST-26, MUST-29) at a keep-alive the row emits: keep-alives are on,
  -- an interval has passed since the last processed arrival, and an RTO since the last keep-alive.
  have hka_ok : keepAliveForm (sndState inc.agreed inc.proto) seg = true →
      (keepAliveNow tcpEndpointConfig (entries inc.log)).1 = true ∧
      (∀ r, ((rxs inc.proto).filter (fun r => r.d.action == .process)).getLast? = some r →
        r.t + (keepAliveNow tcpEndpointConfig (entries inc.log)).2 ≤ s'.clock.val) ∧
      ∀ tk, lastKeepAliveTime inc.agreed inc.proto = some tk →
        (tk : Rat) + (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto ≤
          (s'.clock.val : Rat) := by
    intro hka1
    obtain ⟨hk1, hmu, htext0, hfl⟩ := emit_keepAlive_plan hft hrm0 hseq_ka hseq
      ready.plan_facts.seq_le_max f_iss_una f_una_nxt f_nxt_max f_max_span.1 hka1
    have htext : s'.built.plan.text = 0#u64 := UScalar.eq_of_val_eq (by rw [htext0]; rfl)
    have hfin0 : (s'.built.plan.flags &&& arrive.FIN) = 0#u8 := by
      rw [hfl]
      apply UScalar.eq_of_val_eq
      rw [UScalar.val_and]
      simp [arrive.ACK, arrive.FIN]
    obtain ⟨hown, hntw⟩ := ready.plan_facts.ka_exact (by omega) htext hfin0
    obtain ⟨_, hms_far, hoff, _, hdue⟩ := hNB.idle_deadlines_exact at_ row hslot
    have hms : row.keep_alive_ms ≠ seq.FAR := fun h => by
      have hno : row.incarnation.keep_alive_owed = conn.KeepAlive.No := hms_far h
      rw [hno] at hown; cases hown
    have hon : row.idle = conn.Idle.On := by
      cases hi : row.incarnation.idle with
      | On => exact hi
      | Off =>
        have hno : row.incarnation.keep_alive_owed = conn.KeepAlive.No := (hoff hi).2.2
        rw [hno] at hown; cases hown
    obtain ⟨d1, d2, d3⟩ := hdue hown hmu
    obtain ⟨_, _, _, _, s5, s6, _⟩ := hrm0.settings_sync
    obtain ⟨_, hal2, _, hal4⟩ := hrm0.alive_sync hft
    obtain ⟨_, hkf_rx, hkf_t⟩ := hal2 hon
    have hnow_v : row.now.val = s'.clock.val := by rw [hnow]
    refine ⟨?_, ?_, ?_⟩
    · rw [s5]; exact bne_iff_ne.mpr hms
    · intro r hr
      have hmem := List.mem_of_getLast? hr
      rw [s6 hms]
      have := hkf_rx r hmem
      omega
    · intro tk htk
      have hlk := hal4 hntw tk htk
      have hrto_r : (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto ≤
          (row.incarnation.rtt.rto.val : Rat) := (hrm0.rto_sync hft).1
      by_cases hfar : row.last_keep_alive = seq.FAR
      · exfalso
        have := hkf_t tk htk
        rw [hfar] at hlk
        omega
      · have h3 := d3 hfar
        have h4 : ((row.last_keep_alive.val : Nat) : Rat) + (row.incarnation.rtt.rto.val : Rat) ≤
            (s'.clock.val : Rat) := by
          rw [← hnow_v]; exact_mod_cast h3
        rw [← hlk]
        linarith
  have htext_acked : 0 < s'.built.plan.text.val →
      row.incarnation.send.iss.val < row.incarnation.send.una.val := by
    intro hpos
    obtain ⟨_, f_iss_una, _⟩ := hwf0.connected hft
    dsimp only [conn.Conn.send] at f_iss_una
    by_contra hle
    have hu : row.send.una = row.send.iss := UScalar.eq_of_val_eq (by
      show row.incarnation.send.una.val = row.incarnation.send.iss.val
      omega)
    obtain ⟨hsu, hse, _⟩ := hspan hpos
    have hlen0 : row.send_buffer.len.val = 0 := by
      rcases (hRows.syn_una_iss_sync at_ row hslot hft).2 hu with h | h | h | h
      · have h0 := (hff.synSent_only h).1
        rw [h0] at hpos
        simp at hpos
      · have h0 := hff.synRecv_no_text h
        rw [h0] at hpos
        simp at hpos
      · rw [hrm0.syn_unacked_no_text hft hu h]; rfl
      · rw [hreads.closing_no_text h hu]; rfl
    omega
  have hrecS := hR.1 nm hrm0.in_names
  rw [hcs_nm] at hrecS
  have hno_rtt_clear : ∀ e ∈ entries inc.log ++ [.sent tx more], ∀ t, e ≠ .rttCleared t := by
    have old := TcpLayerTopNoRttCleared.noRttCleared_of_hostReads hR hrel.no_rtt_cleared
      hrm0.in_names (inc := inc) (by rw [hcs_nm]; simp)
    intro e he t
    rcases List.mem_append.mp he with before | appended
    · exact old e before t
    · rw [List.mem_singleton] at appended
      subst e
      intro impossible
      cases impossible
  have episodeEstablished (episode : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true) :
      established inc.agreed inc.proto = true := by
    by_contra unestablished
    obtain ⟨_, records⟩ := TcpLayerTopRowRecoveryAck.congestionRecords_of_hostReads
      (inc := inc) hR hrm0.in_names (by rw [hcs_nm]; simp)
    have none := TcpLayerTopDataGeneralGoReactInputs.lossEpisode_none_before_establishment records
      (Bool.eq_false_iff.mpr unestablished) hrm0.no_pending_obl
    rw [none] at episode
    cases episode
  have round := TcpLayerTopRoundEmit.row_recovery_round_ok (x := tx) (more := more)
    hRows hslot hft hreads ready hrecRow hrecRow.spec_round hrm0 episodeEstablished hdlen hsyn hfin hLR.2.1

  have noTextInTimeWait (wait : row.state = .TimeWait) : tx.seg.data = [] :=
    List.eq_nil_of_length_eq_zero (by rw [hdlen, (hff.tw_ack_only wait).1]; rfl)
  have dataWindow : DataWindowOk inc.agreed inc.proto tx.seg := by
    have rules := hsendP.2.1
    unfold SendRules at rules
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, window, _⟩ := rules
    exact window
  have cwnd := TcpLayerTopStreamCwndBnd.row_cwndBnd_new (x := tx) hRows hslot hft ready
    hspan hcur hend_span hrm0 hvu0 dataWindow hseq hdlen hsyn
    (TcpLayerTopStreamCwndBndRow.floor_of_row hreads.cwnd_floor hft)
    (TcpLayerTopStreamCwndBndRow.pos_of_row hreads.cwnd_floor hreads.mss_pos
      hreads.fast_una_le hrecRow hft)
    noTextInTimeWait (TcpLayerTopStreamCwndBndRow.hlt_of_row hrecRow.lt_credit hft)
    (TcpLayerTopStreamCwndBnd.row_initial_count hRows hslot ready hspan hcur hend_span
      hrm0 hrecRow hno_rst hseq hdlen hsyn)
  have hsent_obl : SentEndpointObl (rowNet row.ends.network) (tcpLocalConfigOf config.receive_bytes key)
      tcpEndpointConfig inc.agreed (entries inc.log) tx more inc.start.isReopened :=
    sent_obl_of_minimal hft hrm0 hfinOk ready.plan_facts.seq_le_max hbuf_fin hnet_eq rfl hno_rst
      hseq hdlen hsyn hfin hR1 hLR hno_wild hroute_free hloc_cons
      hfin_cursor hka_ok hwu_emit hurg_active
      (TcpLayerTopStreamFirstSyn.emit_first_syn_isn tx hRows hclkInv hslot ready.live ready.syn_seated hff
        hcs_nm hrm0 hreads hsrcRow hdstRow hseq hsyn rfl rfl rfl)
      (TcpLayerTopStreamGoBack.row_timResend_new (x := tx) hRows hslot hft hsackRow hrecRow ready
        hspan hcur hrm0 hseq hdlen hsyn htext_acked)
      (TcpLayerTopStreamEceHold.emit_eceTim_new hRows hslot ready hspan hff hrm0 hcur hend_span
        hseq hdlen hsyn hno_rst htr0 hsendP)
      (fun hinit => TcpLayerTopTimersRowEmit.openedActively_of_initial_send hrm0 ready.live hrecS
        (show (init ++ [inc])[init.length]? = some inc by simp) hvalid_sent hinit)
      (TcpLayerTopTimersRowEmitStreamPush.emit_push_new _ _ _ _ row s'.built hd.len out out' hff ready
        hspan hbuf hwr tcpEndpointConfig inc.agreed (entries inc.log) tx more hencs hdlen)
      (TcpLayerTopTimersRowEmitStreamSendData.emit_sendData_new s'.built hd.len out out' tx hrm0 hft
        hwf0.2.1 hff ready hspan hwr hencs hseq hdlen hsyn ready.plan_facts.seq_le_max
        (span_of_room f_max_span) f_iss_una (hRows.syn_una_iss_sync at_ row hslot hft).2
        (fun h1 h2 => hrm0.syn_unacked_no_text hft h2 h1) hreads.closing_no_text)
      (by
        obtain ⟨s0, now0, hp0⟩ := hprep
        exact TcpLayerTopStreamR2.row_r2_new (x := tx) hRows hslot hft hrecRow ready hplanF.2 hcur
          hend_span (TcpLayerTopStreamResendGate.prepare_resend_gate laws now0 hd at_ row hp0 hsel hslot)
          hrm0 hseq hdlen hsyn hfin rfl)
      (TcpLayerTopStreamRetx.row_retxTim_new (x := tx) hRows hslot hft hsackRow hrecRow hreads
        ready hff hplanF.2 hspan hfinOk hcur hend_span hrm0 hseq hdlen hsyn hfin hack_bit htext_acked)
      (fun _ => TcpLayerTopStreamR1.row_r1_ok hRows hslot hft hrecRow hreads hsackRow ready hff
        hplanF.2 hfinOk hcur hend_span hrm0 hseq hdlen hsyn hfin hack_bit htext_acked hR1 hrecRow.r1)
      (TcpLayerTopTimersSendEndpoint.entryTimesOk_snoc_sent htr0.2.1 hht_le)
      hno_rtt_clear
      round
      (by
        dsimp only
        intro stream data live
        obtain ⟨c, seen, len, count, bound⟩ := cwnd stream data live
        refine ⟨c, seen, len, ?_, bound⟩
        intro first entered fresh ordinary
        have old := count first entered fresh ordinary
        convert old using 2
        apply iff_of_eq
        congr 3)
      noTextInTimeWait
  have hfirst_ts : (txs inc.proto).find? (fun u => u.seg.isSynAck) = none →
      seg.isSynAck = true → (ourSyns inc.proto).any (·.isInitialSyn) = false →
      ∀ syn, peerInitialSyn inc.proto = some syn →
        inc.agreed.tsOk =
          (passiveSynOffer inc.agreed (entries inc.log) inc.start.isReopened && !syn.tsValues.isEmpty) := by
    intro hnone hsa hnoinit syn hp
    have hsa' := hsa
    unfold Segment.isSynAck at hsa'
    obtain ⟨hs1, ha1⟩ := Bool.and_eq_true _ _ |>.mp hsa'
    have hbit1 : s'.built.plan.flags.val.testBit 1 = true := by rw [← hsyn]; exact hs1
    have hns : row.state ≠ .SynSent := by
      intro hss
      have hfl := hff.syn_flags hbit1
      have hss' : row.incarnation.state = .SynSent := hss
      rw [hss'] at hfl
      have hne := hack_iff.mp ha1
      rw [hfl] at hne
      exact hne (by unfold arrive.SYN arrive.ACK; decide)
    have hnx : row.incarnation.send.next = row.incarnation.send.iss :=
      (hff.syn_only_at_unacked hbit1).resolve_left hns
    have hun : row.send.una = row.send.iss := by
      apply UScalar.eq_of_val_eq
      have h1 : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := f_iss_una
      have h2 : row.incarnation.send.una.val ≤ row.incarnation.send.next.val := f_una_nxt
      have h3 := congrArg UScalar.val hnx
      change row.incarnation.send.una.val = row.incarnation.send.iss.val
      omega
    have hnil : ourSyns inc.proto = [] := ourSyns_nil_of_none _ hnone hnoinit
    obtain ⟨pre, e, hfd, hv⟩ := hrm0.syn_ack_ts_offer hft hun hns hnil syn hp
    obtain ⟨_, _, _, htsOk, _⟩ := hrm0.agreed_sync hft hns
    rw [htsOk, passiveSynOffer_of_find hfd]
    exact hv
  have hsyn_ack_ts : seg.isSynAck = true → (ourSyns inc.proto).any (·.isInitialSyn) = false →
      ∀ syn, peerInitialSyn inc.proto = some syn →
        (!seg.tsValues.isEmpty) =
          (match (txs inc.proto).find? (fun u => u.seg.isSynAck) with
           | some first => !first.seg.tsValues.isEmpty
           | none => passiveSynOffer inc.agreed (entries inc.log) inc.start.isReopened &&
               !syn.tsValues.isEmpty) :=
    syn_ack_ts_after_emit ready hspan hrm0 hwr hencs hsyn hack_iff hff
      hprev_ts hfirst_ts
  have hrec := hR.1 nm hrm0.in_names
  rw [hcs_nm] at hrec
  have hreop_first : inc.start = .reopened → seg.isSyn = true →
      (sndState inc.agreed inc.proto).iss = none →
      ∀ prev, init.getLast? = some prev →
        ReopenIsnOk prev.agreed prev.proto seg.header.seq := by
    intro hreop hsynSeg hissNone prev hprev
    -- Our SYN is unsent in the log: SND.MAX = ISS on the row, no SYN of ours, SYN not acknowledged.
    have hmaxiss : row.send.max.val = row.send.iss.val := by
      by_cases hlt : row.send.iss.val < row.send.max.val
      · have h := (hrm0.snd_sync hft hlt).1
        rw [hissNone] at h; cases h
      · have h1 := ready.iss_una
        have h2 := ready.una_max
        omega
    have hnoSyns : ourSyns inc.proto = [] := (hrm0.unsent_syn_no_syns hft hmaxiss).1
    have hnotAcked := sndState_synAcked_false_of_ourSyns_nil inc.agreed inc.proto hnoSyns
    have hvalid0 : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key
        (rowNet row.ends.network) 0 inc.agreed inc.proto := htr0.2.2.2.2.1
    have hnoFin : ourFinSeq inc.proto = none := by
      cases hf : ourFinSeq inc.proto with
      | none => rfl
      | some f =>
        have h := TcpProtoSpec.SendStream.iss_isSome_of_ourFinSeq hvalid0.2.2.2.2.2.2.2.2.2.2 hf
        rw [hissNone] at h; cases h
    have hnotSync : phase inc.agreed inc.proto ≠ .synchronized := by
      intro h
      unfold phase at h
      rw [ite_eq_right (by simp [established, hnotAcked, hnoFin])] at h
      split at h
      · cases h
      · split at h <;> cases h
    -- So the row is in SYN-RECEIVED: SYN-SENT with nothing sent is phase `start`, which a
    -- reopened log never is.
    have hst : row.state = .SynReceived := by
      have hph := hrm0.phase_eq
      cases hs : row.state
      case SynReceived => rfl
      case SynSent =>
        have hstart : phase inc.agreed inc.proto = .start := by
          rw [hph]; simp [rowPhase, hs, hmaxiss]
        have hnr := TcpLayerTopTimersRowEmit.not_reopened_of_early_phase hrec
          (show (init ++ [inc])[init.length]? = some inc by simp) (Or.inl hstart)
        rw [hreop] at hnr; cases hnr
      all_goals first
        | exact absurd hft (by rw [hs]; exact id)
        | exact absurd (show phase inc.agreed inc.proto = .synchronized by
            rw [hph]; simp [rowPhase, hs]) hnotSync
    have hftw : row.reopen.from_tw = true := hrm0.syn_recv_reopened hst hreop
    have hne_cl : row.state ≠ .Closed := by rw [hst]; exact fun h => by cases h
    have hlast0 : (cs (slotRecordId at_ row)).getLast? = some inc := by rw [hcs_nm]; simp
    have hact0 : ActiveRowInc mem laws s' cs l at_ row inc := ⟨hslot, hne_cl, hlast0, hrm0⟩
    obtain ⟨-, -, sv, pre, prev', -, hcs_split, hbody, hseat⟩ :=
      hRows.reopen_saved_sync at_ row inc hact0 hftw
    have hsplit : init ++ [inc] = pre ++ [prev', inc] := hcs_nm.symm.trans hcs_split
    have hinit : init = pre ++ [prev'] := by
      have h1 : init ++ [inc] = (pre ++ [prev']) ++ [inc] := by
        rw [hsplit]; simp [List.append_assoc]
      exact List.append_inj_left' h1 rfl
    have hprev_eq : prev = prev' := by
      have h := hprev
      rw [hinit] at h
      simp at h
      exact h.symm
    subst hprev_eq
    -- The saved TIME-WAIT log: SND.NXT = the saved SND.MAX before the reopening SYN.
    unfold TcpLayerTopTimersTickSlot.ReopenBody at hbody
    dsimp only at hbody
    obtain ⟨hpair, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hpm, -, hisslt, -, -, -, -, -,
      hnxt, -⟩ := hbody
    -- The last event of that log is the reopening SYN, which leaves the send state alone.
    have hre : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (pre ++ [prev, inc]) := by
      have h := hrec.2.2.2.1
      rw [hsplit] at h
      exact h
    have hlastPair := incReopens_last_pair pre prev inc hre hreop (rowNet row.ends.network)
      (by rw [hpair]; exact hnet_eq)
    obtain ⟨x, _, _, hlast, hxreop, _⟩ := hlastPair.2.2.1
    have hproto : prev.proto = prev.proto.dropLast ++ [.received x] := by
      obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hlast
      rw [hys]; simp
    have hnxt' : (sndState prev.agreed prev.proto).nxt = UInt32.ofNat row.reopen.prev_max.val := by
      have hsnoc : sndState prev.agreed (prev.proto.dropLast ++ [.received x]) =
          sndState prev.agreed prev.proto.dropLast := by
        rw [TcpProtoSpec.ZeroWindow.sndState_append]
        unfold sndStep
        simp [hxreop]
      rw [hproto, hsnoc, hpm]; exact hnxt
    -- The ISS was seated above the saved SND.MAX - 1 (`ReopenSeatIss`; the prepared row's SYN
    -- is not still to be seated).
    have hlt : lt32 (UInt32.ofNat ((row.reopen.prev_max.val - 1) % 4294967296))
        (UInt32.ofNat row.send.iss.val) = true := by
      unfold TcpLayerTopInv.ReopenSeatIss at hseat
      rcases hseat with ⟨hdue, hmx⟩ | hlt
      · exact (ready.syn_seated ⟨hdue, Or.inr hst, hmx⟩).elim
      · exact hlt
    have hbit : s'.built.plan.flags.val.testBit 1 = true := by
      rw [← hsyn]; exact hsynSeg
    rw [hseq, (hff.syn_at_iss hbit).1]
    exact TcpLayerTopTimersRowEmitActive.reopenIsnOk_of_reopen_seat
      (by rw [hpm]; omega) hnxt' hlt
  have hreopens : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (init ++ [inc2]) :=
    reopens_ok_after_emit hrec.2.2.2.1 hrec.2.1 hrec.2.2.1 hpt_init hno_rst
      (fun net hnet => by rw [hnet_eq] at hnet; obtain rfl := Option.some.inj hnet; exact hvu')
      hreop_first
  have hecn : Fld.holds (bufLaw laws) (runsLaw laws) (l ++ evs) nm row' inc2 .ecn_sync := by
    obtain ⟨s0, now0, prep⟩ := hprep
    exact row_ecn_after_emit_of_prepared hRows hslot prep hsel ready hspan hfinOk hff hrm0
      hwr hsent hcore hcur hpost hencs hseq hdlen hsyn hfin hno_rst rfl htr0
      hsendP hend_span hbuf_lt hcnq hfin_cursor hfin_resent_at
  have hsyn_sack : seg.isSyn = true → row.agreed.sack = conn.Sack.On →
      seg.hasSackPermitted = true := by
    intro hsyn_t hon
    have hbit1 : s'.built.plan.flags.val.testBit 1 = true := by
      unfold Segment.isSyn at hsyn_t
      rwa [hsyn] at hsyn_t
    have hor : s'.built.plan.flags = arrive.SYN ∨ s'.built.plan.flags = arrive.SYN ||| arrive.ACK := by
      rw [hff.syn_flags hbit1]
      cases row.incarnation.state <;> simp
    have hbits : s'.built.plan.flags.val.testBit 5 = false ∧
        s'.built.plan.flags.val.testBit 6 = false ∧ s'.built.plan.flags.val.testBit 7 = false := by
      rcases hor with e | e <;> rw [e]
      · unfold arrive.SYN; decide
      · rw [UScalar.val_or]; unfold arrive.SYN arrive.ACK; decide
    obtain ⟨_, _, hsp, _⟩ := TcpLayerTopTimersRowEmitActive.write_wire_facts _ _ _ _ row s'.built
      hd.len out out' seg ready hspan hbits.1 hbits.2.1 hbits.2.2 hwr hencs
    have hon' : row.incarnation.agreed.sack = conn.Sack.On := hon
    rw [hsp, hbit1, hon']
    simp
  have hsyn_ws : seg.isSynAck = true →
      (seg.wsValues.isEmpty = true ↔ row.agreed.scaling = conn.Scaling.Off) := by
    intro hsa
    have hsa2 : seg.header.flags.syn = true ∧ seg.header.flags.ack = true :=
      Bool.and_eq_true _ _ |>.mp hsa
    have hsyn_t : seg.isSyn = true := hsa2.1
    have hack_t : seg.header.flags.ack = true := hsa2.2
    have hbit1 : s'.built.plan.flags.val.testBit 1 = true := by
      unfold Segment.isSyn at hsyn_t
      rwa [hsyn] at hsyn_t
    have hbit4 : s'.built.plan.flags.val.testBit 4 = true := by rw [← hack_bit]; exact hack_t
    have hor : s'.built.plan.flags = arrive.SYN ∨ s'.built.plan.flags = arrive.SYN ||| arrive.ACK := by
      rw [hff.syn_flags hbit1]
      cases row.incarnation.state <;> simp
    have hbits : s'.built.plan.flags.val.testBit 5 = false ∧
        s'.built.plan.flags.val.testBit 6 = false ∧ s'.built.plan.flags.val.testBit 7 = false := by
      rcases hor with e | e <;> rw [e]
      · unfold arrive.SYN; decide
      · rw [UScalar.val_or]; unfold arrive.SYN arrive.ACK; decide
    obtain ⟨_, hws, _⟩ := TcpLayerTopTimersRowEmitActive.write_wire_facts _ _ _ _ row s'.built
      hd.len out out' seg ready hspan hbits.1 hbits.2.1 hbits.2.2 hwr hencs
    rw [hws, hbit1, hbit4]
    change _ ↔ row.incarnation.agreed.scaling = conn.Scaling.Off
    cases row.incarnation.agreed.scaling <;> simp [TcpLayerTopTimersRowEmitActive.scalingIsOn]
  have hsss : Fld.holds (bufLaw laws) (runsLaw laws) (l ++ evs) nm row' inc2 .syn_sent_syns := by
    dsimp only [Fld.holds]
    intro hss'
    have hss0 : row.state = .SynSent := by
      have h : row'.incarnation.state = .SynSent := hss'
      rcases hcore.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
      · exact e.symm.trans h
      · rw [e] at h; cases h
      · rw [e] at h; cases h
      · rw [e] at h; cases h
    have hfl : s'.built.plan.flags = arrive.SYN := by
      rw [hff.syn_flags (hff.synSent_only hss0).2.2]
      have h0 : row.incarnation.state = .SynSent := hss0
      simp only [h0]
    have hb4 : s'.built.plan.flags.val.testBit 4 = false := by rw [hfl]; unfold arrive.SYN; decide
    have hb5 : s'.built.plan.flags.val.testBit 5 = false := by rw [hfl]; unfold arrive.SYN; decide
    have hb6 : s'.built.plan.flags.val.testBit 6 = false := by rw [hfl]; unfold arrive.SYN; decide
    have hb7 : s'.built.plan.flags.val.testBit 7 = false := by rw [hfl]; unfold arrive.SYN; decide
    have hoff : TcpLayerUser.connSynTimestampOffer row' = TcpLayerUser.connSynTimestampOffer row := by
      unfold TcpLayerUser.connSynTimestampOffer
      simp only [conn.Conn.send_cold, conn.Conn.offer_timestamps, hcore.send_cold_active_ts_offer_eq,
        hcore.settings_eq]
    have hempty : row.state = .SynSent → row.recv_buffer.len.val = 0 := fun hss => by
      rw [((hRows.pre_sync_clean at_ row hslot).2.2 hss).2.1]; rfl
    exact TcpLayerTopTimersRowEmitActive.syn_sent_syns_after_emit (tx := tx) (more := more)
      hrm0 hcore ready hspan hbuf hwf0.1 hempty hrm0.syn_sent_edge (fun hss => (hreads.syn_sent hss).stamps_off)
      (fun _ => hb4) hsyn hack_bit hb5 hb6 hb7 hwr hencs hoff hss'
  have hstk : Fld.holds (bufLaw laws) (runsLaw laws) (l ++ evs) nm row' inc2 .syn_ack_ts_stamps := by
    dsimp only [Fld.holds]
    intro _ s hfind
    have hproto2 : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
    rw [hproto2, TcpLayerTopTimersSendRfc.ourSyns_snoc_sent, List.find?_append] at hfind
    have hst_eq : row'.incarnation.agreed.stamps = row.incarnation.agreed.stamps := by
      rw [hcore.agreed_eq]
    have hss_iff : row'.incarnation.state = .SynSent ↔ row.incarnation.state = .SynSent := by
      rcases hcore.state_step with e | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e]
      all_goals (rw [e1, e2]; constructor <;> intro h <;> cases h)
    change row'.incarnation.state ≠ .SynSent ∧ _ = (match row'.incarnation.agreed.stamps with
      | .On => true | .Off => false)
    rw [hst_eq]
    cases hold : (ourSyns inc.proto).find? (·.isSynAck) with
    | some s0 =>
      rw [hold] at hfind
      simp only [Option.some_or, Option.some.injEq] at hfind
      subst hfind
      obtain ⟨h1, h2⟩ := hrm0.syn_ack_ts_stamps hft s0 hold
      exact ⟨fun h => h1 (hss_iff.mp h), h2⟩
    | none =>
      rw [hold] at hfind
      simp only [Option.none_or] at hfind
      have htxs : tx.seg = seg := rfl
      rw [htxs] at hfind
      by_cases hsy : seg.isSyn = true
      · simp only [hsy, ↓reduceIte, List.find?_cons, List.find?_nil] at hfind
        split at hfind
        · rename_i hsa
          have hs : seg = s := Option.some.inj hfind
          subst hs
          obtain ⟨h1, h2⟩ := syn_ack_ts_stamps_of_emit _ _ _ _ row s'.built hd.len out out' seg ready
            hspan hwr hencs hff hsyn hack_bit hsa
          exact ⟨fun h => h1 (hss_iff.mp h), h2⟩
        · cases hfind
      · have hsy' : seg.isSyn = false := by simpa using hsy
        simp [hsy'] at hfind
  have hfw2 : row.state = .FinWait2 →
      ∃ at' : U64, row.send.fin = .Sent at' ∧ at'.val < row.send.una.val := fun h =>
    (TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max hR hRows hslot hcs_nm hrm0 h).2.2
  have hka_urg : s'.built.plan.flags = arrive.ACK →
      s'.built.plan.seq.val < row.incarnation.send.una.val → seg.header.flags.urg = false := by
    intro hfl hlt
    have hb5 : s'.built.plan.flags.val.testBit 5 = false := by rw [hfl]; unfold arrive.ACK; decide
    have hb6 : s'.built.plan.flags.val.testBit 6 = false := by rw [hfl]; unfold arrive.ACK; decide
    have hb7 : s'.built.plan.flags.val.testBit 7 = false := by rw [hfl]; unfold arrive.ACK; decide
    obtain ⟨_, _, _, _, _, _, _, hurgw⟩ := TcpLayerTopTimersRowEmitActive.write_wire_facts _ _ _ _ row
      s'.built hd.len out out' seg ready hspan hb5 hb6 hb7 hwr hencs
    rw [hurgw]
    have hnot : ¬ row.incarnation.send.una.val ≤ s'.built.plan.seq.val := by omega
    simp [hnot]
  have hrm' : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ evs) nm row' inc2 :=
    rowMatchesInc_after_emit_of_minimal hRows hslot ready hfinOk hnow hsent hcore hcur hpost
      hff hrm0 rfl rfl hno_rst hseq hdlen hsyn hfin hack_iff hack (emit_win_le ready hspan hwr hencs hpost hrm0 hsyn)
      hseq_ge hend_span hsr_fin_buf hfin_resent_at (fun hrf => (hrm0.early_fin_below_edge hft hrf).imp id And.right)
      htr0 hht_le hvu' hsent_obl hsyn_ack_ts
      (TcpLayerTopTimersRowEmit.openedActively_of_initial_send hrm0 ready.live hrec
        (show (init ++ [inc])[init.length]? = some inc by simp) hvalid_sent)
      (write_syn_ack_ts_iff _ _ _ _ row s'.built hd.len out out' seg ready hspan hbuf hwr hencs hsyn
        hack_iff) hecn hsyn_sack hsyn_ws hsss hstk hspan htext_acked hfin_cur2 hfw2 hreads.recv_fin_state
      hplanF.2 (fun hss => (hreads.syn_sent hss).stamps_off) hka_urg hreads.iss_guard hreads.fin_past_iss hrecRow.fast_gate
      (fun hlt0 => hDue.unacked_retransmit_armed at_ row inc
        ⟨hslot, (fun hc => by rw [hc] at hft; exact hft), by rw [hcs_nm]; simp, hrm0⟩ hlt0)
      hmin.touched_res
      (emit_karn_sync hR hcs_nm hRows hslot ready hfinOk hspan hsent hcore hcur hff hrm0 rfl hno_rst
        hseq hdlen hsyn hfin hencs)
      (fun ho => by
        cases hi : row.incarnation.idle with
        | On => exact hi
        | Off =>
          have hno := ((hNB.idle_deadlines_exact at_ row hslot).2.2.1 hi).2.2
          rw [hno] at ho; cases ho)
  exact
    { no_rst_bit := hff.no_rst
      valid_sent := hvalid_sent
      sent_obl := hsent_obl
      syn_ack_ts := hsyn_ack_ts
      reopens_ok := hreopens
      touched_holds := fun f _ => TcpLayerTopFrame.rowMatchesInc_field hrm' f
      post_slot := fun hrm_in =>
        post_slot_after_emit hRows hNB hDue hslot hslot'' hclk
          (hclkInv.row_ecn_hold_clock at_ row hslot) ready hfinOk hspan hnow hsent
          hcore hcur hpost hff hcs_nm hrm0 hrm_in hno_rst hack_iff.mpr hack
          hceil hcnq (by
            intro _ idx rx q hlt hidx hneeds hra hno
            obtain ⟨n, h1, h2, h3⟩ := (hrm0.unacked_rx_le hft).2 idx rx q hlt hidx hneeds hra hno
            obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, recvLe, -⟩ :=
              hwf0.connected hft
            have h2' : n ≤ row.incarnation.recv.next.val := h2
            have h3' : row.incarnation.recv.edge.val < n + 2 ^ 31 := h3
            have hle : row.incarnation.recv.next.val ≤ row.incarnation.recv.edge.val := recvLe
            rw [h1]
            exact TcpLayerTopDataProcPos.le32_ofNat_true h2' (by omega)) }

/-- **Build `RowEmitStepResidual` from `RowEmitMinimalResidual`** for one prepared row emit
(producing `SentCursor` via `sent_cursor` and `SentPost` via `sent_post_spec`), given the row's
`RowReads` (from `RowsInvPlus`). -/
theorem rowEmitStep_of_minimal {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    (res : RowEmitMinimalResidual mem laws config key)
    {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {out out' : Slice U8} {seg : TcpProtoSpec.Segment}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s' cs l)
    (hNB : NotBeforeInv mem laws s' cs l)
    (hDue : DueInv mem laws s' cs l)
    (hslot : SlotSome mem s' at_ row)
    (hslot'' : SlotSome mem s'' at_ row')
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s''.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows)
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s''.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j)
    (hclk : s''.clock = s'.clock)
    (hro : s''.reports_owed = s'.reports_owed)
    (hao : s''.advice_owed = s'.advice_owed)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len)
    (hfinOk : TcpLayerSegmentFin.FinOk row s'.built.plan)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row s'.built.plan)
    (hnow : row.now = s'.clock)
    (hwr : output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built out = ok (true, out'))
    (hsent : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok row')
    (hcore : SentCorePreserved row row')
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hrm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hencs : TcpProtoSpec.Encodes (rowNet row.ends.network) seg (tcpOcts out'.val))
    (hseq : seg.header.seq = UInt32.ofNat s'.built.plan.seq.val)
    (hack : seg.header.flags.ack = true → seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val)
    (hdlen : seg.data.length = s'.built.plan.text.val)
    (hsyn : seg.header.flags.syn = s'.built.plan.flags.val.testBit 1)
    (hfin : seg.header.flags.fin = s'.built.plan.flags.val.testBit 0)
    (hrelE : ∃ h, TcpLayerTopInv.TcpTopRel mem laws config key s' l h)
    (hprep : ∃ (s0 : Tcp M Bf Rn Rw Ow) (now0 : U64),
      (tcpTakes mem).LayerInst.prepare s0 now0 = ok (some hd, s'))
    (hsel : s'.prepared = .Row at_)
    (hreads : RowReads row inc)
    (hrecRow : RowRecovery row inc)
    (hsackRow : RowSackCong (runsLaw laws) row inc)
    (htw_live : ∀ c, SlotSome mem s' at_ c → TcpLayerTopInv.DeferredTwLive s'.clock c) :
    RowEmitStepResidual mem laws config key s' s'' cs l at_ row row' init inc hd out' seg := by
  have hft : HasFourTuple row.state := ready.live
  have hwf0 := hRows.slot_wf at_ row hslot
  obtain ⟨w_rb, _, _, _, _, _, _, _, _, _, _, _, _, _, _, w_ft0⟩ := hwf0
  obtain ⟨_, _, _, _, _, _, _, _, _, f_rsh, _, _, f_nxt_ed, f_ed_1g, f_ed_sh, f_ed_lim,
    _, _, _, _, _, _, _, _, _, _, _, f_ed_rm, _, _, _, _, _⟩ := w_ft0 hft
  have hka_off : row.settings.keep_alive_ms = seq.FAR → row.incarnation.keep_alive_owed = conn.KeepAlive.No :=
    (hNB.idle_deadlines_exact at_ row hslot).2.1
  obtain ⟨end1, hcur, hpost⟩ := sent_post_spec (bufLaw laws) (runsLaw laws) row row' s'.built hd.len s'.clock
    ready (hRows.cold_mask_sound at_ row hslot) w_rb f_rsh f_ed_rm f_ed_1g f_ed_sh
    f_nxt_ed f_ed_lim hka_off hspan hsent
  have hmin := res.step hR hRows hNB hDue hslot hslot'' hcnt hother hclk hro hao
    ready hfinOk hspan hnow hwr hsent hcore hcur hpost hcs_nm hrm0 hencs hseq hack hdlen hsyn hfin hrelE hprep hsel
  exact rowEmitStepResidual_of_minimal hR hRows hNB hDue hslot hslot'' hclk ready hfinOk hspan
    hnow hwr hsent hcore hcur hpost hcs_nm hrm0 hencs hseq hack hdlen hsyn hfin hrelE hprep hsel hmin
    hreads hrecRow hsackRow htw_live

/-- **`RecordsInv` (`RowsInvPlus`) preservation across `Layer.emit`**, automatically discharging
`path_mss_eq`, `congestion.mss` preservation (`SentPost`), `RowPathCong`, `RowSackCong`, and
`ReopenKept` (`reopenKept_after_emit`). -/
theorem recordsInv_after_emit_of_sent {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s' s'' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l evs : List (CallsEv Msg)} {tq : Nat} {at_ : Usize}
    {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {b : output.Built} {now end1 : U64} {tx : Tx} {more : SendMore}
    (H : SlotStep mem laws s' s'' cs cs' l evs tq at_ row row' init inc
      (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hold : RecordsInv laws s' cs)
    (hcore : SentCorePreserved row row')
    (hpost : SentPost (bufLaw laws) row row' b now end1)
    (hmax : row.send.max.val ≤ row'.send.max.val)
    (hrec_new : RowRecovery row inc →
      RowRecovery row' (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hrd_new : RowReads row inc →
      RowReads row' (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hfirst : row'.resend = .First →
      row.resend = .First ∧ row'.send_cold.rxt = row.send_cold.rxt ∧
      row'.congestion.recovery = row.congestion.recovery ∧
      row'.congestion.mss = row.congestion.mss ∧
      row'.send.next = row.send.next ∧ row'.send.max = row.send.max ∧
      tx.seg.isSyn = false ∧ ∀ y, retransmits inc.agreed (proj (entries inc.log)) tx.seg y = false) :
    RecordsInv laws s'' cs' :=
  recordsInv_after_emit H hold hcore hmax hpost.path_mss_eq
    (congrArg congestion.Congestion.mss hpost.congestion_eq)
    hrec_new hrd_new
    (reopenKept_after_emit hcore hpost) hfirst

end ValidSentAndMinimalResidual

#print axioms rowEmitStepResidual_of_minimal

#print axioms rowEmitStep_of_minimal

#print axioms recordsInv_after_emit_of_sent

end TcpLayerTopTimersRowEmitResidual
