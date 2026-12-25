import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.Reads
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFirstHandoffNone
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynSpec
import TcpLayer.Lemmas.Handshake.EstRxTrace.AnyAbortCallEstBurst
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.ArmIdleResult
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.SynAckOfferedRowFacts
import TcpLayer.Lemmas.Handshake.SynSent.Est.Kept
import TcpLayer.Lemmas.Handshake.SynSent.Est.ProcRow.OfferWindowRoom
import TcpLayer.Lemmas.Handshake.SynSent.Est.Row.SynAckedKept
import TcpLayer.Lemmas.Handshake.SynSent.Est.Row.TakeGeneralSynSentSynAckBare
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.SynAckOfferedReady
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.TakeGeneralSynSentSynAckText
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Inv.TopInv.RowClauses.Frame
import TcpLayer.Inv.TopInv.RowDefs.FlightSlotWfUna
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrame
open TcpLayerTopDataGeneralProcRow
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc)
open TcpLayerTopHandshakeEstRxTrace (estBurst estTail)
open TcpLayerTopHandshakeSynSentEstKept (synAckInc)
open TcpLayerArrive (bind_ok_inv ok_inj)

set_option warningAsError false -- WIP
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstProcRow

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! ## The per-slot clauses of the new row -/

variable {M Bf Rn Rw Ow : Type}

/-- `ProcRowOk` of the ESTABLISHED row `after` that a bare `<SYN,ACK>` with
an acceptable ACK leaves on the SYN-SENT row `row` of slot `at_` (the run of
`arrive_syn_sent` on the row at the arrival's clock), for the record after it
read under `a'` and the call log with the arrival and its reactions. The
clauses come from the relation before the arrival at that slot, the native
steps (`synAck_after_facts`, `synAck_offered_rowFacts`,
`synAck_offered_facts`), the estimator after `begin_data` and the ACK's
sample (`hobs`, as `synAck_ten` takes it), the SYN-SENT row's SACK history
(`hsack`), the new log's endpoint trace (`htr`, as `synAck_procOut` takes it,
for `est_fin_none`), and the new row's match (`hmatch'`). -/
theorem synAck_procRowOk {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row after : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {clock : U64} {a' : Agreed} {x : Rx} {m : RecvMore} {rtt : Option Nat}
    {cg : CongestionVars} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {bytes : Slice U8}
    {shift : U8} {ack : U64} {rep : arrive.Reply} {dataRtt : fictionet_core.rtt.Tcp}
    -- the relation before the arrival, at the SYN-SENT row's slot
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row) (hcs : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hsack : TcpLayerTopRowSack.RowSackCong (runsLaw laws) row inc)
    (hst : row.state = .SynSent)
    (far : row.incarnation.recv_cold.early_fin = seq.FAR)
    (hhold : row.ecn.timer_hold = false)
    (hclock : row.now.val ≤ clock.val)
    -- the native run on the row at the arrival's clock
    (ackSet : ((seg.flags &&& arrive.ACK) != 0#u8) = true)
    (lifted : seq.lift_seq row.send.una seg.ack = ok ack)
    (good : ((ack <= row.send.iss) || (ack > row.send.max)) = false)
    (echoOk : TcpEffect.echoesUnsent { row with now := clock } seg.stamps = false)
    (accepts : ((row.send.una < ack) && (ack <= row.send.max)) = true)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : ∀ v, arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { { row with now := clock } with owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v → v ≠ 0#u64)
    (hshift : shift = row.agreed.receive_shift)
    (hlt : seg.text.val < 4294967296) (hfit : seg.at.val + seg.text.val ≤ bytes.length)
    (hrun : arrive.Conn.arrive_syn_sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock } mss ws sack seg bytes
      shift = ok (rep, after))
    (hbare : TcpLayerTopHandshakeSynSentEstText.Textual seg = false)
    -- the estimator: `begin_data` (RFC 6298 section 5.7), then the ACK's sample if any
    (hdata : fictionet_core.rtt.Tcp.begin_data row.incarnation.rtt = ok dataRtt)
    (hobs : (rtt = none ∧ after.rtt = dataRtt) ∨
      ∃ (r : Nat) (obs : RttSpec.Tcp.Sample)
        (valid : (RttProofs.config row.incarnation.rtt_config).Valid),
        rtt = some r ∧ obs.Eligible ∧ obs.acknowledgedAt - obs.sentAt = r ∧
        RttProofs.tcp after.rtt = RttSpec.FiniteTcp.observe
          ⟨RttProofs.config row.incarnation.rtt_config, valid⟩ (RttProofs.tcp dataRtt) obs)
    -- the log before and after the arrival
    (hnp : NoProc inc.proto)
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (htr : ∀ net, network inc.pair = some net →
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 tcpEndpointConfig a'
        (entries inc.log ++ estBurst Msg x m rtt cg none) inc.start.isReopened staleOffer handedOff cookie)
    (hmatch' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m ::
        (estTail Msg x.t rtt cg none).map
          (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ row)))
      (slotRecordId at_ row) after (synAckInc inc a' x m rtt cg none)) :
    ProcRowOk mem laws config key cookieKey deviceMtu s'
      (l ++ TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m ::
        (estTail Msg x.t rtt cg none).map
          (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ row)))
      at_ after (synAckInc inc a' x m rtt cg none) := by
  ------------------------------------------------------------------
  -- The SYN-SENT row before the arrival.
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hact : ActiveRowInc deviceMtu mem laws s cs l at_ row inc :=
    ⟨hslot, (by rw [hst]; intro h; cases h), (by rw [hcs]; simp), hm⟩
  have o_rwf := (hRows.slot_wf at_ row hslot).recv_ring
  have o_swf := (hRows.slot_wf at_ row hslot).send_ring
  have o_rcap := (hRows.slot_wf at_ row hslot).recv_storage
  have o_scap := (hRows.slot_wf at_ row hslot).send_storage
  have o_ecap := (hRows.slot_wf at_ row hslot).early_rows
  have o_kcap := (hRows.slot_wf at_ row hslot).sacked_rows
  have o_sack := (hRows.slot_wf at_ row hslot).sack_board
  have o_ad := (hRows.slot_wf at_ row hslot).ack_delay_le
  have o_ch := (hRows.slot_wf at_ row hslot).challenge_le
  have o_kam := (hRows.slot_wf at_ row hslot).keep_alive_ms_ok
  have o_utm := (hRows.slot_wf at_ row hslot).user_timeout_ms_ok
  have o_iff := (hRows.slot_wf at_ row hslot).idle_off_iff
  have o_four := (hRows.slot_wf at_ row hslot).connected
  obtain ⟨o_cyc, o_iu, o_un, o_nm, o_lim, o_span, -, -, -, o_rs14, -, -, -, -, -, -, o_valid, o_bnd,
    o_rlo, o_rhi, o_kaf, o_us, o_os, o_lh, o_tx, -, -, -, -, o_inc⟩ := o_four hft
  obtain ⟨-, -, -, o_gen⟩ := o_inc
  obtain ⟨o_rfin, o_rlen, o_max1, o_rsv, o_elen⟩ := (hRows.pre_sync_clean at_ row hslot).2.2 hst
  have hcfg := (hNB.rtt_min_floor at_ row hslot).2
  have shiftOk : shift.val ≤ 14 := by rw [hshift]; exact o_rs14
  -- RFC 9293 section 3.10.4: a CLOSE in SYN-SENT deletes the TCB, so the live
  -- SYN-SENT row has no FIN.
  have hfinR : row.send.fin = .None := by
    obtain ⟨net, hnet, -⟩ := (hR.1 (slotRecordId at_ row) hm.in_names).2.2.2.2.2.2.2.2 inc
      (by rw [hcs]; simp)
    have htr' := htr net hnet
    rw [TcpLayerTopHandshakeEstRxTrace.estBurst_eq_cons] at htr'
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, huser, -, -, -,
      -, -, -, -, -, -, -, -, -, -, -, hclose, -⟩ := htr'
    have hcc := closeCall_false_of_trace huser hclose hnp hm.not_ended
    by_contra hne
    have h1 := (hm.fin_called_iff hft).mp hne
    rw [hcc] at h1
    cases h1
  ------------------------------------------------------------------
  -- The native steps.
  obtain ⟨rfl, heardRow, agreedRow, masked, acked, offered, irs, nxt, hheard, hirsv, hnxtv, hagree,
    hmasked, hack1, hacked, hoffered, sound, -, lower, upper, stage, -⟩ :=
    TcpLayerTopHandshakeSynSentEstText.synAck_after_facts _ _ _ _ (bufLaw laws) (runsLaw laws)
      { row with now := clock } mss ws sack seg bytes shift ack ackSet lifted good echoOk accepts noRst
      synSet room shiftOk o_rfin o_elen far o_rwf hlt hfit hrun
  have hafter : after = offered := by
    unfold TcpLayerTopHandshakeSynSentEstText.SynAckTextStage at stage
    rw [hbare] at stage
    exact stage
  rw [← hafter] at hoffered sound lower upper
  obtain ⟨ours, smss, cgN, rttN, kact, hf, -⟩ :=
    TcpLayerTopHandshakeSynSentEstFacts.synAck_offered_rowFacts _ _ _ _ { row with now := clock }
      mss ws sack seg shift ack hst o_max1 good shiftOk o_valid o_bnd lifted hheard hagree hmasked
      hack1 rfl hacked hoffered
      (fun v hv => room v (by rw [TcpEffect.send_mss_for_eq] at hv ⊢; exact hv))
  obtain ⟨-, edge, -, -, o_recv, -, -, -, -, -, -, o_smss, o_ss, o_rsA, -, o_early, o_rbuf, -⟩ :=
    TcpLayerTopHandshakeSynSentEstRow.synAck_offered_facts _ _ _ _ { row with now := clock } mss ws
      sack seg shift ack shiftOk lifted hheard hagree hmasked hack1 rfl hacked hoffered
  -- SEG.ACK = ISS + 1 = SND.MAX: our SYN is the only octet sent and it is acknowledged.
  have hgood := good
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hgood
  have hack_gt : row.send.iss.val < ack.val := Nat.lt_of_not_le hgood.1
  have hack_le : ack.val ≤ row.send.max.val := Nat.le_of_not_lt hgood.2
  have hmaxv : row.send.max.val = ack.val := by omega
  -- The new row against the old one.
  have hA_st : after.state = .Established := hf.state
  have hA_una : after.send.una = ack := by
    show after.incarnation.send.una = ack; rw [hf.send]
  have hA_iss : after.send.iss = row.send.iss := by
    show after.incarnation.send.iss = _; rw [hf.send]
  have hA_max : after.send.max = row.send.max := by
    show after.incarnation.send.max = _; rw [hf.send]
  have hA_fin : after.send.fin = row.send.fin := by
    show after.incarnation.send.fin = _; rw [hf.send]
  have hA_win : after.send.window = core.convert.num.FromU64U16.from seg.window := by
    show after.incarnation.send.window = _; rw [hf.send]
  have hA_mwin : after.send.max_window = core.convert.num.FromU64U16.from seg.window := by
    show after.incarnation.send.max_window = _; rw [hf.send]
  have hA_next : after.send.next.val = ack.val := by
    show after.incarnation.send.next.val = _
    rw [hf.send]
    show (if row.incarnation.send.next < ack then ack else row.incarnation.send.next).val = ack.val
    split
    · rfl
    · rename_i h
      have h' : ¬ row.incarnation.send.next.val < ack.val := h
      have hn : row.incarnation.send.next.val ≤ row.incarnation.send.max.val := o_nm
      have hm' : row.incarnation.send.max.val = ack.val := hmaxv
      omega
  have hwinv : (core.convert.num.FromU64U16.from seg.window).val = seg.window.val := by
    have hb := seg.window.hBounds
    change (BitVec.setWidth 64 seg.window.bv).toNat = seg.window.bv.toNat
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by omega)
  have hwin16 : seg.window.val < 65536 := by have := seg.window.hBounds; simpa using this
  have hum : after.send.una.val = after.send.max.val := by rw [hA_una, hA_max]; omega
  have hune : after.send.una ≠ after.send.iss := by
    intro h
    have h1 := congrArg UScalar.val h
    rw [hA_una, hA_iss] at h1
    omega
  have hA_recv : after.recv = { row.recv with next := nxt, edge := edge, irs := irs, urgent := nxt } :=
    o_recv
  have hA_rnext : after.recv.next = nxt := by rw [hA_recv]
  have hA_irs : after.recv.irs = irs := by rw [hA_recv]
  have lower' : nxt.val ≤ after.recv.edge.val := lower
  have upper' : after.recv.edge.val ≤ nxt.val + 65535 * 2 ^ 14 := upper
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hseqb : seg.seq.val < 4294967296 := by have := seg.seq.hBounds; simpa using this
  have nxtBound : nxt.val < 2 ^ 34 := by omega
  have hA_rbuf : after.recv_buffer = row.recv_buffer := o_rbuf
  have hA_sbuf : after.send_buffer = row.send_buffer := hf.send_buffer
  have hA_early : after.early = row.early := o_early
  have hA_sacked : after.sacked = row.sacked := hf.sacked
  have hA_settings : after.settings = row.settings := hf.settings
  have hA_now : after.now = clock := hf.now
  have hA_idle : after.idle = row.idle := hf.idle
  have hA_kam : after.keep_alive_ms = row.keep_alive_ms := by
    show after.settings.keep_alive_ms = _; rw [hA_settings]
  have hA_utm : after.user_timeout_ms = row.user_timeout_ms := by
    show after.settings.user_timeout_ms = _; rw [hA_settings]
  have hA_gen : after.generation = row.generation := hf.generation
  have hA_cfg : after.rtt_config = row.rtt_config := hf.rtt_config
  have hA_owes : after.owes = true := hf.owes
  have hid : slotRecordId at_ after = slotRecordId at_ row := by
    unfold slotRecordId; rw [hA_gen]
  ------------------------------------------------------------------
  -- RCV.WND: offered from the empty receive ring (`offer_window`).
  have k0 := TcpLayerTopHandshakeSynSentEstRow.heard_kept _ _ _ _ _ _ _ hheard
  obtain ⟨a0, ha0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, a_recv, -, -, -, -, -, -, -, a_rs,
      -, -, -, -, -, a_rbuf, -⟩ :=
    TcpLayerTopHandshakeConnOps.agree_spec _ _ _ _ _ mss ws seg.stamps sack shift shiftOk
  rw [hagree] at ha0
  obtain rfl := ok_inj ha0
  obtain ⟨mask, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result _ _ _ _ _ _ hmasked
  have k3 := TcpLayerTopHandshakeSynSentEstRow.syn_acked_kept _ _ _ _ _ acked seg hacked
  have recvA := k3.recv.trans a_recv
  have hdE : acked.incarnation.recv.edge = nxt := by rw [recvA]
  have hdN : acked.incarnation.recv.next = nxt := by rw [recvA]
  have hdbuf : acked.recv_buffer = row.recv_buffer :=
    k3.recv_buffer.trans (a_rbuf.trans k0.recv_buffer)
  have rsA : acked.incarnation.agreed.receive_shift.val ≤ 14 := by
    rw [k3.agreed]
    show (TcpLayerTopHandshakeSynSentEstRow.synAckAgreed agreedRow.incarnation.agreed
      agreedRow.incarnation.ecn.enabled seg.flags).receive_shift.val ≤ 14
    rw [TcpLayerTopHandshakeSynSentEstRow.synAckAgreed_receive_shift]
    exact a_rs
  obtain ⟨-, e_room, e_win⟩ := offer_window_room _ _ _ _ (bufLaw laws)
    { acked with
        incarnation := { acked.incarnation with
          ack_owed := true, timers := TcpEffect.waitTimers acked },
        changed := true }
    after
    (by show acked.recv_buffer.len.val ≤ _; rw [hdbuf]; exact o_rwf.2.1)
    rsA
    (show acked.incarnation.recv.edge = acked.incarnation.recv.next by rw [hdE, hdN])
    hoffered
  ------------------------------------------------------------------
  -- The SACK scoreboard: empty before any processed segment.
  have hsackA : TcpLayerSackInv.SackBoardInv (runsLaw laws) after := by
    have hcov := hsack.sack_board hft
    unfold TcpLayerSackInv.SackBoardInv
    rw [hA_sacked]
    refine ⟨o_sack.len_le, o_sack.apart, fun y hy => ?_⟩
    exfalso
    have hpos := apart_pos _ o_sack.apart y hy
    obtain ⟨b, hb, -⟩ := hcov y hy y.1 (le_refl _) hpos
    rw [sackedBlocks_nil_of_noProc hnp] at hb
    cases hb
  -- The held runs: none.
  have hrunsA : TcpLayerSackInv.RunsInv (runsLaw laws) after.early after.recv.next.val
      (min after.recv.edge.val
        (after.recv.next.val +
          (((bufLaw laws).view after.recv_buffer.storage).length - after.recv_buffer.len.val))) := by
    have h0 : after.early.len = 0#usize := by rw [hA_early]; exact o_elen
    refine ⟨by rw [h0]; exact Nat.zero_le _, ?_, ?_⟩
    · rw [h0]; simp [TcpLayerSackInv.boardOf, TcpProtoSpec.SackRecovery.Apart]
    · intro y hy; rw [h0] at hy; simp [TcpLayerSackInv.boardOf] at hy
  ------------------------------------------------------------------
  -- The congestion state `opened` gives (RFC 5681 section 3.1).
  have hA_smss : after.incarnation.agreed.send_mss = smss := by
    rw [hf.agreed]
    unfold TcpLayerTopHandshakeSynSentEstRow.synAckAgreed
    exact (TcpLayerTopHandshakeSynSentEstRow.ite_ecn_fields _ _).1
  have hsmss : smss.val ≤ 65535 := by rw [← hA_smss]; omega
  obtain ⟨c0, hc0, hc0m, -, -, hc0r, -⟩ := TcpLayerTopHandshakeConnOps.congestion_opened_spec smss
    row.incarnation.send.iss (TcpLayerTopHandshakeSynSentEstFacts.repairOf sack) hsmss
  obtain rfl := ok_inj (hf.opened.symm.trans hc0)
  have hcg2 : after.congestion.mss = smss ∧ after.congestion.recover = row.send.iss := by
    show after.incarnation.congestion.mss = smss ∧
      after.incarnation.congestion.recover = row.incarnation.send.iss
    rw [hf.congestion]
    split <;> exact ⟨hc0m, hc0r⟩
  have hcwf : CongestionWf after.congestion after.cc.cubic := by
    unfold CongestionWf
    rw [hcg2.1, hcg2.2]
    exact ⟨hsmss, o_cyc, by omega⟩
  have htx : TxChecksumAndMtuOk after := by
    have e1 : after.ends = row.ends := hf.ends
    have e2 : after.tx_base_sum = row.tx_base_sum := hf.tx_base_sum
    have e3 : after.tx_max_len = row.tx_max_len := hf.tx_max_len
    unfold TxChecksumAndMtuOk
    rw [e1, e2, e3]
    exact o_tx
  ------------------------------------------------------------------
  -- The RTO after `begin_data` and the ACK's sample (RFC 6298 sections 2 and 5.7).
  have hrto : 1000 ≤ after.rtt.rto.val ∧ after.rtt.rto.val ≤ 60000 := by
    have o_rlo' : 1000 ≤ row.incarnation.rtt.rto.val := o_rlo
    have o_rhi' : row.incarnation.rtt.rto.val ≤ 60000 := o_rhi
    obtain ⟨t', ht', heq⟩ :=
      TcpLayerAcceptable.ok_of_spec (RttProofs.tcp_begin_data_spec row.incarnation.rtt)
    rw [hdata] at ht'
    obtain rfl := ok_inj ht'
    have hd : 1000 ≤ dataRtt.rto.val ∧ dataRtt.rto.val ≤ 60000 := by
      have hr := congrArg RttSpec.FiniteTcp.State.rto heq
      simp only [RttSpec.FiniteTcp.beginData, RttProofs.tcp] at hr
      cases hs : row.incarnation.rtt.short_syn_timeout <;> simp [hs] at hr <;> omega
    rcases hobs with ⟨-, he⟩ | ⟨r, obs, valid, -, -, -, hrun'⟩
    · rw [he]; exact hd
    · exact observed_rto_range dataRtt after.rtt row.incarnation.rtt_config valid obs hcfg hd.1
        hd.2 hrun'
  ------------------------------------------------------------------
  -- The idle timers (`heard`, `arm_idle`).
  obtain ⟨d_min, -, d_off, -⟩ := hNB.idle_deadlines_exact at_ row hslot
  have hidle : (after.keep_alive_from.val ≤ after.now.val ∧ after.last_heard.val ≤ after.now.val) ∧
      (after.user_timeout_at ≠ seq.FAR →
        after.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple after.state ∧
        (after.send.una.val < after.send.max.val ∨
          (after.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ after.probes_unanswered.val))) ∧
      (after.timers.idle ≠ seq.FAR →
        IdleEligibleOrUserTimeoutActive after ∧
        ∃ t_arm, t_arm ≤ after.now.val ∧ t_arm < after.timers.idle.val) ∧
      (after.timers.idle.val = min after.keep_alive_at.val after.user_timeout_at.val ∧
        (after.keep_alive_ms = seq.FAR → after.keep_alive_owed = conn.KeepAlive.No) ∧
        (after.idle = conn.Idle.Off →
          after.keep_alive_at = seq.FAR ∧ after.user_timeout_at = seq.FAR ∧
          after.keep_alive_owed = conn.KeepAlive.No) ∧
        (after.idle = conn.Idle.On →
          after.keep_alive_at.val = keepAliveDeadline after ∧
          after.user_timeout_at.val = userTimeoutDeadline after) ∧
        KaOwedDue after) := by
    cases hidr : row.idle with
    | Off =>
      obtain ⟨e_lh, -, e_kao, e_kaf, e_ka, e_ut, e_idle⟩ := hf.idle_off hidr
      obtain ⟨f_ka, f_ut, f_kao⟩ := d_off hidr
      have ka' : after.keep_alive_at = seq.FAR := e_ka.trans f_ka
      have ut' : after.user_timeout_at = seq.FAR := e_ut.trans f_ut
      have kao' : after.keep_alive_owed = conn.KeepAlive.No := e_kao.trans f_kao
      have idle' : after.timers.idle = seq.FAR := UScalar.eq_of_val_eq
        ((congrArg UScalar.val e_idle).trans (d_min.trans (by rw [f_ka, f_ut, Nat.min_self])))
      have kaf' : after.keep_alive_from = row.keep_alive_from := e_kaf
      have lh' : after.last_heard = row.last_heard := e_lh
      refine ⟨⟨by rw [kaf', hA_now]; omega, by rw [lh', hA_now]; omega⟩, fun h => absurd ut' h,
        fun h => absurd idle' h, ⟨by rw [idle', ka', ut', Nat.min_self], fun _ => kao',
          fun _ => ⟨ka', ut', kao'⟩, fun h => ?_, KaOwedDue.of_no kao'⟩⟩
      rw [hA_idle, hidr] at h
      cases h
    | On =>
      obtain ⟨e_lh, e_pr, e_kao, e_kaf, e_idle, e_ka, e_ut⟩ := hf.idle_on hidr
      have kaf' : after.keep_alive_from = clock := e_kaf
      have lh' : after.last_heard = clock := e_lh
      have kao' : after.keep_alive_owed = conn.KeepAlive.No := e_kao
      have pr' : after.probes_unanswered = 0#u8 := e_pr
      have prv : after.probes_unanswered.val = 0 := by rw [pr']; rfl
      have ut_exact : after.user_timeout_at.val = userTimeoutDeadline after :=
        e_ut (fun _ => by
          show after.send.iss.val ≤ after.send.una.val
          rw [hA_iss, hA_una]; omega)
      have hho_after : TcpEffect.halfOpenPassive after = false := by
        unfold TcpEffect.halfOpenPassive TcpEffect.inSynReceived
        have hst_e : after.incarnation.state = .Established := hA_st
        simp [hst_e]
      have hut_far : userTimeoutDeadline after = seq.FAR.val := by
        unfold userTimeoutDeadline
        dsimp only
        simp only [hho_after, Bool.false_eq_true, ↓reduceIte]
        split_ifs with h1 h2 h3 h4
        · rfl
        · rfl
        · exfalso; omega
        · exfalso; exact absurd h4.2 (by omega)
        · rfl
      have ut' : after.user_timeout_at = seq.FAR := UScalar.eq_of_val_eq (ut_exact.trans hut_far)
      have e_idle' : after.timers.idle.val = min after.keep_alive_at.val after.user_timeout_at.val :=
        e_idle
      have e_ka' : after.keep_alive_at.val = keepAliveDeadline after := e_ka
      refine ⟨⟨by rw [kaf', hA_now], by rw [lh', hA_now]⟩, fun h => absurd ut' h, fun hne => ?_,
        ⟨e_idle', fun _ => kao', fun h => ?_, fun _ => ⟨e_ka', ut_exact⟩, KaOwedDue.of_no kao'⟩⟩
      · have hi : after.timers.idle.val ≠ seq.FAR.val := fun h => hne (UScalar.eq_of_val_eq h)
        have hb1 := u64_le_far after.keep_alive_at
        have h1 : after.timers.idle.val = min after.keep_alive_at.val seq.FAR.val := by
          rw [e_idle', ut']
        have hka_ne : after.keep_alive_at.val < seq.FAR.val := by omega
        have hkam : after.keep_alive_ms ≠ seq.FAR := by
          intro hk
          have hkd : keepAliveDeadline after = seq.FAR.val := by
            unfold keepAliveDeadline
            dsimp only
            rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inl hk))]
          omega
        have hkd : min (after.keep_alive_from.val + after.keep_alive_ms.val) seq.FAR.val ≤
            keepAliveDeadline after := by
          unfold keepAliveDeadline
          dsimp only
          split_ifs with h1
          · exfalso
            rcases h1 with h | h | h | h
            · exact hkam h
            · simp [hA_st] at h
            · exact h (UScalar.eq_of_val_eq hum.symm)
            · simp [kao'] at h
          all_goals omega
        have hkam1 : 1 ≤ after.keep_alive_ms.val := by
          rcases o_kam with h | h
          · exact absurd (hA_kam.trans h) hkam
          · rw [hA_kam]; exact h.1
        have hkafv : after.keep_alive_from.val = after.now.val := by rw [kaf', hA_now]
        refine ⟨⟨hA_idle.trans hidr, Or.inl ⟨fun h => by rw [h] at hka_ne; omega, hkam, kao',
          Or.inl hA_st, UScalar.eq_of_val_eq hum.symm⟩⟩, after.now.val, le_refl _, ?_⟩
        omega
      · rw [hA_idle, hidr] at h
        cases h
  ------------------------------------------------------------------
  -- The match of the new row and the empty send flight.
  have hftA : HasFourTuple after.state := by rw [hA_st]; trivial
  have hmatchA : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m ::
        (estTail Msg x.t rtt cg none).map
          (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ row)))
      (slotRecordId at_ after) after (synAckInc inc a' x m rtt cg none) := by
    rw [hid]; exact hmatch'
  have hA_retrans : after.retrans.una_since = clock ∧
      after.retrans.probe_since = seq.FAR ∧ after.retrans.r2_syn_ms = row.retrans.r2_syn_ms := by
    show after.incarnation.retrans.una_since = _ ∧ after.incarnation.retrans.probe_since = _ ∧
      after.incarnation.retrans.r2_syn_ms = _
    rw [hf.retrans]
    exact ⟨rfl, rfl, rfl⟩
  have hA_os : after.outstanding_since = row.outstanding_since := hf.outstanding_since
  ------------------------------------------------------------------
  exact {
    toRowClauses := (hRows.rows at_ row hslot).frame [.coldMask, .coldTx, .coldRx, .state, .reset,
        .closeReport, .sendFin, .sendUna, .sendIss, .sendMax, .sendLen, .recvFin, .recvNext,
        .recvEdge, .recvLen, .ends, .tsOffset, .receiveShift, .scaling, .earlyLen,
        .offerTimestamps, .activeTsOffer, .stamps]
      (by row_same <;> first | (rw [hA_rbuf]) | (exact hA_retrans.2.2) | (exact hf.next_rtt_config))
      (by
        row_rest
        case coldMaskSound =>
          exact sound
        case liveNoReset =>
          exact fun _ => (show after.reset = row.reset from hf.reset).trans
            (hRows.live_no_reset at_ row hslot (by rw [hst]; intro h; cases h))
        case liveNoCloseReport =>
          exact fun _ => by
            rw [show after.reports = row.reports from hf.reports]
            exact hRows.live_no_close_report at_ row hslot (by rw [hst]; intro h; cases h)
        case estFinNone =>
          exact fun _ => by rw [hA_fin]; exact hfinR
        case closedFinNone =>
          exact fun h => by rw [hA_st] at h; cases h
        case issLt =>
          rw [hA_iss]; exact hRows.iss_lt at_ row hslot
        case estRecvFin =>
          exact fun _ => by rw [hA_recv]; exact o_rfin
        case synUnaIssSync =>
          exact fun _ => ⟨fun h => (by
            rw [hA_st] at h
            rcases h with h | h <;> cases h), fun h => absurd h hune⟩
        case tsOffsetSync =>
          exact (hRows.ts_offset_sync at_ row hslot).frame (fun _ => hft)
            (fun hmay => Or.inr ⟨hst, hf.connSyn_of_stamps
              (hmay.stamps (by rw [hA_st]; nofun))⟩)
            hf.ends (congrArg conn.SendCold.ts_offset hf.send_cold)
        case receiveShiftSync =>
          exact fun _ => by
            have hrsA : after.agreed.receive_shift = (TcpLayerTopHandshakeSynSentEstFacts.agreeWs ws
                shift).2.1 := by
              show after.incarnation.agreed.receive_shift = _
              rw [hf.agreed, TcpLayerTopHandshakeSynSentEstRow.synAckAgreed_receive_shift]
            have hscA : after.agreed.scaling = (TcpLayerTopHandshakeSynSentEstFacts.agreeWs ws
                shift).2.2 := by
              show after.incarnation.agreed.scaling = _
              rw [hf.agreed]
              unfold TcpLayerTopHandshakeSynSentEstRow.synAckAgreed
              exact ite_ecn_scaling _ _
            rw [hA_st, hscA, hrsA]
            cases ws with
            | none => rfl
            | some w =>
              show shift.val = tcpShiftFor config.receive_bytes.val
              rw [hshift]; exact o_rsv
        case preSyncClean =>
          rw [hA_st]
          exact ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
        case sendMaxLeBuf =>
          exact fun _ => by
            have ht : textStart after = max ack.val (row.send.iss.val + 1) := by
              unfold textStart; rw [hA_una, hA_iss]
            rw [ht, hA_fin, hfinR, hA_max]
            simp only
            omega)
    slot_wf := by
      refine ⟨by rw [hA_rbuf]; exact o_rwf, by rw [hA_sbuf]; exact o_swf,
        by rw [hA_rbuf]; exact o_rcap, by rw [hA_sbuf]; exact o_scap,
        by rw [hA_early]; exact o_ecap, by rw [hA_sacked]; exact o_kcap, hsackA, hrunsA,
        by show after.settings.ack_delay_ms.val ≤ 200; rw [hA_settings]; exact o_ad,
        by
          rw [show after.challenge = row.challenge from hf.challenge, hA_settings]
          exact o_ch,
        by rw [hA_kam]; exact o_kam, by rw [hA_utm]; exact o_utm,
        by rw [hA_settings]; exact (hRows.slot_wf at_ row hslot).keep_alive_intvl_ms_ok,
        by rw [hA_settings]; exact (hRows.slot_wf at_ row hslot).keep_alive_probes_ok,
        by rw [hA_idle, hA_kam, hA_utm]; exact o_iff,
        fun h => (by rw [hA_st] at h; cases h), fun h => (by rw [hA_st] at h; cases h),
        fun _ => ?_, by
          rw [show after.flight = row.flight from hf.flight, hA_iss, hA_max, hA_sbuf]
          exact (hRows.slot_wf at_ row hslot).flight.una_grows (by rw [hA_una]; omega)
            (Nat.le_refl _),
        (hRows.slot_wf at_ row hslot).initial_none.of_frame hA_iss (congrArg (·.iw_sent) hf.send_cold) (by rw [hA_max]),
        fun h => by rw [hA_st] at h; cases h,
        (hRows.slot_wf at_ row hslot).deferred_first.of_frame
          (fun put => by rw [show after.retrans = _ from hf.retrans] at put; exact put)
          (by rw [hA_una]; omega) hA_max (by rw [hA_una, hA_max]; omega)⟩
      have hv_iss : after.send.iss.val = row.send.iss.val := by rw [hA_iss]
      have hv_una : after.send.una.val = ack.val := by rw [hA_una]
      have hv_max : after.send.max.val = row.send.max.val := by rw [hA_max]
      have hv_win : after.send.window.val = seg.window.val := by rw [hA_win, hwinv]
      have hv_mwin : after.send.max_window.val = seg.window.val := by rw [hA_mwin, hwinv]
      have hv_irs : after.recv.irs.val = irs.val := by rw [hA_irs]
      have hv_rnext : after.recv.next.val = nxt.val := by rw [hA_rnext]
      have hv_us : after.retrans.una_since.val = clock.val := by
        rw [hA_retrans.1]
      have hv_os : after.outstanding_since.val = row.outstanding_since.val := by rw [hA_os]
      have hv_now : after.now.val = clock.val := by rw [hA_now]
      exact ⟨by rw [hv_iss]; exact o_cyc, by omega, by omega, by omega, by omega,
        ⟨by rw [hA_fin, hfinR]; simp only [finRoom]; omega, by
          -- Our SYN acknowledged: SND.UNA = ISS + 1, where the queue already started.
          have hse := o_span.2
          have hI : isnRoom after = isnRoom row := by
            unfold isnRoom; rw [show after.incarnation.isn = row.incarnation.isn from hf.isn]
          rw [hI]
          unfold sendEnd textStart at hse ⊢
          rw [hA_una, hA_iss, hA_sbuf, hA_fin, hfinR]
          rw [hfinR] at hse
          dsimp only at hse ⊢
          omega⟩,
        by omega, by omega, o_ss, o_rsA, by omega, by omega, by omega, by omega, e_win,
        by omega, by rw [hA_cfg]; exact o_valid, hf.rtt_bounded, hrto.1, hrto.2, hidle.1.1,
        by omega, by omega, hidle.1.2, htx, hcwf,
        fun at' h => (by rw [hA_fin, hfinR] at h; cases h), e_room,
        Or.inl hA_retrans.2.1, hmatchA, by rw [hA_gen]; exact o_gen⟩
    rto_floor := fun hne => absurd (show after.timers.retransmit = seq.FAR from hf.retransmit) hne
    persist_floor := hf.persist.floor (Nat.le_of_eq (congrArg UScalar.val hf.now.symm)) (by omega) fun armed => by
      obtain ⟨t, h1, h2⟩ := hNB.persist_floor at_ row inc hact armed
      exact ⟨t, (by show t ≤ clock.val; omega), h2⟩
    persist_at_una := fun _ => Or.inl (UScalar.eq_of_val_eq (by rw [hA_next, hA_una]))
    time_wait_exact := fun h => by rw [hA_st] at h; cases h
    time_wait_only := fun _ => by
      obtain ⟨t1, t2⟩ := hNB.time_wait_only at_ row hslot (by simp [ClosingTimerInactive, hst])
      exact ⟨(show after.timers.time_wait = row.timers.time_wait from hf.time_wait).trans t1,
        (show after.tw_at_far = row.tw_at_far from hf.tw_at_far).trans t2⟩
    user_timeout_valid := hidle.2.1
    idle_positive_and_eligible := hidle.2.2.1
    idle_deadlines_exact := hidle.2.2.2
    rtt_min_floor := by rw [hA_cfg]; exact hNB.rtt_min_floor at_ row hslot
    timers_wake_eq := by
      have hw : after.timers.wake.val = min seq.FAR.val (min after.timers.persist.val
          (min after.timers.time_wait.val (min after.timers.ack.val after.timers.idle.val))) :=
        hf.wake
      have hr : after.timers.retransmit = seq.FAR := hf.retransmit
      rw [hr]
      have b1 := u64_le_far after.timers.persist
      have b2 := u64_le_far after.timers.time_wait
      have b3 := u64_le_far after.timers.ack
      have b4 := u64_le_far after.timers.idle
      omega
    owed_conn_replies := fun _ => Or.inl (Or.inl hA_owes)
    active_open_syn_due := fun h => by rw [hA_st] at h; cases h
    ack_deadline_armed := fun _ _ _ _ _ =>
      ⟨(by rw [hA_st]; intro h; cases h), (by rw [hA_st]; intro h; cases h),
        (by rw [hA_st]; intro h; cases h),
        Or.inl ⟨show after.ack_owed = true from hf.ack_owed, hA_owes⟩⟩
    unacked_rto_armed := fun t0 ht0 => by
      exfalso
      have hlt' : after.send.iss.val < after.send.max.val := by
        rw [hA_iss, hA_max]; omega
      obtain ⟨-, n_una, n_nxt, -⟩ := hmatchA.snd_sync hftA hlt'
      have heo : TcpProtoSpec.earliestOutstanding (synAckInc inc a' x m rtt cg none).agreed
          (synAckInc inc a' x m rtt cg none).proto = none := by
        show (if (sndState (synAckInc inc a' x m rtt cg none).agreed
              (synAckInc inc a' x m rtt cg none).proto).iss.isSome &&
            (sndState (synAckInc inc a' x m rtt cg none).agreed
              (synAckInc inc a' x m rtt cg none).proto).una !=
            (sndState (synAckInc inc a' x m rtt cg none).agreed
              (synAckInc inc a' x m rtt cg none).proto).nxt
          then some (sndState (synAckInc inc a' x m rtt cg none).agreed
            (synAckInc inc a' x m rtt cg none).proto).una else none) = none
        rw [n_una, n_nxt, hum]
        simp
      rw [heo] at ht0
      cases ht0
    unacked_retransmit_armed := fun hlt => absurd hlt (by omega)
    zwp_armed := fun _ _ _ => ⟨fun _ => Or.inl (Or.inl hA_owes), fun _ => Or.inl (Or.inl hA_owes)⟩
    window_waits := sorry
    fin_queued_progress := fun _ => Or.inl (Or.inl hA_owes)
    fin_queued_ready := fun _ _ _ _ => .inl (Or.inl hA_owes)
    text_kept := .of_ready (Or.inl hA_owes)
    resend_owed := .of_ready (Or.inl hA_owes)
    unsent_progress := fun _ _ _ _ => Or.inl (Or.inl hA_owes)
    pending_reset_tracked := fun _ => hA_owes
    pending_report_pullable := fun h => absurd hmatchA.no_pending_obl h
    from_tw_clear := by
      rw [show after.reopen = row.reopen from hf.reopen]
      cases h : row.reopen.from_tw
      · rfl
      · exfalso
        have h1 := (hRows.reopen_saved_sync at_ row inc hact h).1
        rw [hst] at h1
        cases h1
    ecn_hold_clock := fun _ _ h => by
      have h' : after.incarnation.ecn.timer_hold = true := h
      rw [hf.ecn] at h'
      rw [hhold] at h'
      cases h'
    fresh_isn := FreshIsnClock.of_state_eq hA_st ⟨nofun, nofun⟩ }

#print axioms synAck_procRowOk

end TcpLayerTopHandshakeSynSentEstProcRow
