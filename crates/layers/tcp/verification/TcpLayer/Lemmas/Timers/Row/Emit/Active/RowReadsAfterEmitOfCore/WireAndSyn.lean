import Endpoints
import TcpProtoSpec.Replies
import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Segment.Out.BeginEstablishedSpec
import TcpLayer.Lemmas.Segment.Out.BeginEstablishedTotal
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.Timers.Burst.Host.BuildHeaderLen
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Row.Emit.Active.OurSynsWsAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Active.SentBeforeSnocSentIff
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowMatchesIncAfterEmit
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Output.BeginSyn
import TcpLayer.Effect.Output.NeedsFullHeader
import TcpLayer.Effect.Output.Options
import TcpLayer.Effect.Output.Outgoing
import TcpLayer.Effect.Output.Write
import TcpLayer.Effect.Arrive.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame
open TcpLayerTopTimersRowEmit
open TcpLayerTopTimersRowEmitInputs
open TcpLayerTopTimersEmitRow
open TcpLayerTopTimersEmitSent
open TcpLayerTopTimersBurstSent
open TcpLayerTopRowReads
open TcpLayerTopRowsInvPlus
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitActive

/-! # Active-Emit Discharges for `Layer.emit` on `Prepared.Row`

Standalone discharges on the current candidate for the active `RowMatchesInc` fields,
`ValidTraceUntimed` side conditions, wire-level SYN / ECN / option rules (`SendRules`),
and `RowReads` preservation across a prepared-row `Layer.emit` step:

1. **Section 1 (`ValidTraceUntimed` & Reopen):**
   - `isnKeyedOk_tcp`: unconditional `TcpProtoSpec.IsnKeyedOk (tcpLocalConfigOf rb)`
     via concrete SipHash-2-4 witnesses on distinct keys and distinct 4-tuples;
   - `not_timeWait_expired_after_emit`: unconditional `s'.clock.val < twAnchor + 2 * mslMs`
     from `NotBeforeInv.time_wait_exact` whenever TIME-WAIT has not expired;
   - `reopenIsnOk_of_reopen_seat`: `TcpProtoSpec.ReopenIsnOk` directly from the seated
     TIME-WAIT reopen ISS (`seat_syn_iss_spec` / `plan_row_reopen_isn_rfc`);
   - `tsClockOk_of_ts_sync`: `TcpProtoSpec.TsClockOk` from `RowMatchesInc.ts_sync`;
   - `agreedOk_after_emit_nonSyn`, `agreedOk_after_emit_synSent`,
     `agreedOk_after_emit_synAck_nonCrossing`: `TcpProtoSpec.AgreedOk` across `.sent tx`.

2. **Section 2 (Core Active `RowMatchesInc` Fields):**
   - `activeClose_snoc_sent`, `ourFinAcked_snoc_sent`, `state_sync_after_emit`:
     `RowMatchesInc.state_sync` (including `SynReceived → FinWait1`,
     `Established → FinWait1`, and `CloseWait → LastAck`);
   - `phase_eq_after_emit`: `RowMatchesInc.phase_eq`;
   - `snd_sync_after_emit`: `RowMatchesInc.snd_sync` for both established/subsequent
     sends (`iss < max`) and first SYN / SYN-ACK (`max = iss`, `max_window = 0`);
   - `crossing_offers_after_emit`: unconditional `RowMatchesInc.crossing_offers`;
   - `ack_allowance_sync_after_emit`: unconditional `RowMatchesInc.ack_allowance_sync`.

3. **Section 3 (Wire-Level Options & SYN Active Fields):**
   - `options_wire_facts`, `outgoing_wire_facts`, `write_wire_facts`: complete
     wire-level option & ECN/URG flag extraction from `output.Conn.write`;
   - `syn_sent_syns_after_emit`: unconditional `RowMatchesInc.syn_sent_syns`
     (all 5 clauses including `window` via `emit_syn_window`);
   - `our_syns_ws_after_emit`: `RowMatchesInc.our_syns_ws` across non-crossing sends.

4. **Section 4 (Sequence, Byte-Stream, & Timestamp Active Fields):**
   - `sentBefore_snoc_sent_iff`, `sent_before_after_emit`: `RowMatchesInc.sent_before`;
   - `newOctets_of_sentBefore`, `written_eq_after_emit`: `RowMatchesInc.written_eq`;
   - `ts_sync_after_emit`, `tsClockOk_after_emit`: `RowMatchesInc.ts_sync` and
     `TsClockOk` across both zero-text and positive-text sends.

5. **Section 5 (Keep-Alive, ZWP, Karn, Retransmission, & ECN Active Fields):**
   - `alive_sync_after_emit`: `RowMatchesInc.alive_sync`;
   - `stalledSince_snoc_sent`, `probeTransmissions_snoc_sent`, `retrans_sync_after_emit`,
     `retrans_timer_ge_lastSend_after_emit`;
   - `tx_tos_ect_iff`, `ecn_sync_after_emit` (`RowMatchesInc.ecn_sync`).

6. **Section 6 (`owed_sync`, `cong_sync`, `SendRules` Wire Core, and `RowReads`):**
   - `owed_sync_after_emit` derives queue order and covered ACKs from a valid send;
   - `cong_sync_preserved_after_emit`: all preserved `RowMatchesInc.cong_sync` clauses
     (including `rowPreviousLoss`, `rowAvoidanceHistory`, `rowRepairHistory`, and
     `RoundSync` outside active episode data sends);
   - `sendRules_ecn_after_emit`, `sendRules_flags_and_options_after_emit`;
   - `rowReads_after_emit_of_core`: `RowReads` helper wiring landed
     `synSentFresh_after_sent`, `synRecvMaxLe_after_sent`, and `FinAckOwed`.
-/

/-- Boolean indicator for `conn.Ecn = .On`. -/
abbrev ecnIsOn : conn.Ecn → Bool | .On => true | .Off => false
/-- Boolean indicator for `conn.Stamps = .On`. -/
abbrev stampsIsOn : conn.Stamps → Bool | .On => true | .Off => false

section WireAndSynActiveFields

/-! ## Section 3: Wire-Level Options, Flags, & SYN Active Fields -/

theorem testBit_and_mask_ne_zero (f mask : U8) (k : Nat)
    (hm : mask.val = 2 ^ k) :
    ((f &&& mask) != 0#u8) = f.val.testBit k := by
  have hval : (f &&& mask).val = if f.val.testBit k then 2 ^ k else 0 := by
    rw [UScalar.val_and, hm, Nat.and_two_pow]
    cases f.val.testBit k <;> simp
  cases hb : f.val.testBit k with
  | true =>
    rw [hb] at hval
    simp only [↓reduceIte] at hval
    apply bne_iff_ne.mpr
    intro heq
    have hv := congrArg UScalar.val heq
    rw [hval] at hv
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    change 2 ^ k = 0 at hv
    omega
  | false =>
    rw [hb] at hval
    simp only [Bool.false_eq_true, ↓reduceIte] at hval
    apply bne_eq_false_iff_eq.mpr
    exact UScalar.eq_of_val_eq hval

theorem testBit_and_mask_eq_zero (f mask : U8) (k : Nat)
    (hm : mask.val = 2 ^ k) :
    decide ((f &&& mask) = 0#u8) = !(f.val.testBit k) := by
  have h := testBit_and_mask_ne_zero f mask k hm
  cases hb : f.val.testBit k with
  | true =>
    rw [hb] at h
    have hne : f &&& mask ≠ 0#u8 := bne_iff_ne.mp h
    simp [hne]
  | false =>
    rw [hb] at h
    have heq : f &&& mask = 0#u8 := bne_eq_false_iff_eq.mp h
    simp [heq]

/-- Exact option-summary specification for `output.Conn.options`. -/
theorem options_wire_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (flags : U8) (has_text : Bool)
    (s : fictionet_proto_tcp.segment.Summary)
    (h : output.Conn.options iR iM eR eM c flags has_text = ok s) :
    s.mss = (if flags.val.testBit 1 then some (UScalar.cast .U16 c.incarnation.agreed.receive_mss) else none) ∧
    s.window_scale = (if flags.val.testBit 1 && (!flags.val.testBit 4 || scalingIsOn c.incarnation.agreed.scaling)
      then some c.incarnation.agreed.receive_shift else none) ∧
    s.sack_permitted = (if flags.val.testBit 1 && (!flags.val.testBit 4 || sackIsOn c.incarnation.agreed.sack)
      then fictionet_proto_tcp.segment.Permitted.Yes else fictionet_proto_tcp.segment.Permitted.No) ∧
    s.timestamps.isSome = (stampsIsOn c.incarnation.agreed.stamps ||
      (flags.val.testBit 1 && !flags.val.testBit 4 && TcpLayerUser.connSynTimestampOffer c)) ∧
    ∀ ts, s.timestamps = some ts →
      conn.Conn.tx_tsval iR iM eR eM c = ok ts.value ∧
      ts.echo = (if flags.val.testBit 1 && !flags.val.testBit 4 then 0#u32 else c.incarnation.ts_recent) := by
  have hsyn_ne : ((flags &&& arrive.SYN) != 0#u8) = flags.val.testBit 1 :=
    testBit_and_mask_ne_zero flags arrive.SYN 1 (by simp [arrive.SYN_eq])
  have hack_eq0 : decide ((flags &&& arrive.ACK) = 0#u8) = !flags.val.testBit 4 :=
    testBit_and_mask_eq_zero flags arrive.ACK 4 (by simp [arrive.ACK_eq])
  have hstamps_eq : TcpEffect.optionsStampsOn c = stampsIsOn c.incarnation.agreed.stamps := by
    unfold TcpEffect.optionsStampsOn
    cases c.incarnation.agreed.stamps <;> rfl
  have hscaling_eq : TcpEffect.optionsScalingOn c = scalingIsOn c.incarnation.agreed.scaling := by
    unfold TcpEffect.optionsScalingOn
    cases c.incarnation.agreed.scaling <;> rfl
  have hsack_eq : TcpEffect.optionsSackOn c = sackIsOn c.incarnation.agreed.sack := by
    unfold TcpEffect.optionsSackOn
    cases c.incarnation.agreed.sack <;> rfl
  have hsyn_only : TcpEffect.optionsSynOnly flags = (flags.val.testBit 1 && !flags.val.testBit 4) := by
    unfold TcpEffect.optionsSynOnly
    rw [hsyn_ne, hack_eq0]
  have hbase_facts : ∀ {base}, TcpEffect.OptionsBase iR iM eR eM c flags base →
      base.mss = none ∧ base.window_scale = none ∧ base.sack_permitted = .No ∧
      base.timestamps.isSome = (stampsIsOn c.incarnation.agreed.stamps ||
        (flags.val.testBit 1 && !flags.val.testBit 4 && TcpLayerUser.connSynTimestampOffer c)) ∧
      ∀ ts, base.timestamps = some ts →
        conn.Conn.tx_tsval iR iM eR eM c = ok ts.value ∧
        ts.echo = (if flags.val.testBit 1 && !flags.val.testBit 4 then 0#u32 else c.incarnation.ts_recent) := by
    intro base hbase
    cases hbase with
    | no_timestamps ho hno =>
      rw [TcpLayerUser.syn_timestamp_offer_readback] at ho
      obtain rfl := ok_inj ho
      rw [hstamps_eq, hsyn_only] at hno
      refine ⟨rfl, rfl, rfl, hno.symm, fun ts hts => by cases hts⟩
    | with_timestamps ho hhas htv =>
      rw [TcpLayerUser.syn_timestamp_offer_readback] at ho
      obtain rfl := ok_inj ho
      rw [hstamps_eq, hsyn_only] at hhas
      refine ⟨rfl, rfl, rfl, hhas.symm, fun ts hts => ?_⟩
      obtain rfl := Option.some.inj hts
      refine ⟨htv, ?_⟩
      unfold TcpEffect.optionsTsEcho
      rw [hsyn_only]
  match (TcpEffect.options_effect iR iM eR eM c flags has_text s).mp h with
  | .syn hsyn_true hbase =>
    have hsyn : flags.val.testBit 1 = true := by rw [← hsyn_ne, hsyn_true]
    obtain ⟨-, -, -, hts_some, hts_val⟩ := hbase_facts hbase
    have hws_eq : TcpEffect.optionsSynWindowScale c flags =
        if flags.val.testBit 1 && (!flags.val.testBit 4 || scalingIsOn c.incarnation.agreed.scaling)
        then some c.incarnation.agreed.receive_shift else none := by
      unfold TcpEffect.optionsSynWindowScale
      rw [hsyn_only, hscaling_eq, hsyn]
      cases flags.val.testBit 4 <;> cases scalingIsOn c.incarnation.agreed.scaling <;> rfl
    have hsp_eq : TcpEffect.optionsSynSackPermitted c flags =
        if flags.val.testBit 1 && (!flags.val.testBit 4 || sackIsOn c.incarnation.agreed.sack)
        then fictionet_proto_tcp.segment.Permitted.Yes else fictionet_proto_tcp.segment.Permitted.No := by
      unfold TcpEffect.optionsSynSackPermitted
      rw [hsyn_only, hsack_eq, hsyn]
      cases flags.val.testBit 4 <;> cases sackIsOn c.incarnation.agreed.sack <;> rfl
    refine ⟨by simp [hsyn], hws_eq, hsp_eq, hts_some, hts_val⟩
  | .no_sack hsyn_false hbase _
  | .sack_zero_cap hsyn_false hbase _ _ _ =>
    have hsyn : flags.val.testBit 1 = false := by rw [← hsyn_ne, hsyn_false]
    obtain ⟨hmss, hws, hsp, hts_some, hts_val⟩ := hbase_facts hbase
    refine ⟨by simpa [hsyn] using hmss, by simpa [hsyn] using hws,
      by simpa [hsyn] using hsp, hts_some, hts_val⟩
  | .sack_filled (base := base) (cap := cap) hsyn_false hbase _ _ _ hfill =>
    have hsyn : flags.val.testBit 1 = false := by rw [← hsyn_ne, hsyn_false]
    obtain ⟨hmss, hws, hsp, hts_some, hts_val⟩ := hbase_facts hbase
    have hs_pres := fill_sack_preserves_header_opts iR iM eR eM c base s cap hfill
    rw [hs_pres.1, hs_pres.2.1, hs_pres.2.2.1, hs_pres.2.2.2]
    refine ⟨by simpa [hsyn] using hmss, by simpa [hsyn] using hws,
      by simpa [hsyn] using hsp, hts_some, hts_val⟩

/-- Exact wire-flag and option-summary specification for `output.Conn.outgoing`
(for planned segments whose base flags carry none of URG/ECE/CWR). -/
theorem outgoing_wire_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan) (win : U16)
    (o : fictionet_proto_tcp.segment.Outgoing)
    (hno_urg : pl.flags.val.testBit 5 = false)
    (hno_ece : pl.flags.val.testBit 6 = false)
    (hno_cwr : pl.flags.val.testBit 7 = false)
    (h : output.Conn.outgoing iR iM eR eM c pl win = ok o) :
    let syn := pl.flags.val.testBit 1
    let ack := pl.flags.val.testBit 4
    let ecnOn := ecnIsOn c.incarnation.agreed.ecn
    let ecnEn := ecnIsOn c.incarnation.ecn.enabled
    let eceBit :=
      if syn then
        if !ack && ecnEn then true else (ack && ecnOn)
      else ecnOn && c.incarnation.ecn.ece_owed && ack
    let cwrBit :=
      if syn then !ack && ecnEn
      else ecnOn && c.incarnation.ecn.cwr_owed && decide (0 < pl.text.val) &&
        decide (c.incarnation.send.max.val < min (pl.seq.val + pl.text.val) seq.FAR.val) &&
        decide (0 < c.incarnation.send.window.val)
    let urgBit :=
      c.incarnation.send_cold.urgent_active && !syn &&
        decide (c.incarnation.send.una.val ≤ pl.seq.val) &&
        decide (pl.seq.val < c.incarnation.send_cold.urgent.val)
    o.flags.val.testBit 6 = eceBit ∧
    o.flags.val.testBit 7 = cwrBit ∧
    o.flags.val.testBit 5 = urgBit ∧
    o.options.mss = (if syn then some (UScalar.cast .U16 c.incarnation.agreed.receive_mss) else none) ∧
    o.options.window_scale = (if syn && (!ack || scalingIsOn c.incarnation.agreed.scaling)
      then some c.incarnation.agreed.receive_shift else none) ∧
    o.options.sack_permitted = (if syn && (!ack || sackIsOn c.incarnation.agreed.sack)
      then fictionet_proto_tcp.segment.Permitted.Yes else fictionet_proto_tcp.segment.Permitted.No) ∧
    o.options.timestamps.isSome = (stampsIsOn c.incarnation.agreed.stamps ||
      (syn && !ack && TcpLayerUser.connSynTimestampOffer c)) ∧
    (∀ ts, o.options.timestamps = some ts →
      conn.Conn.tx_tsval iR iM eR eM c = ok ts.value ∧
      ts.echo = (if syn && !ack then 0#u32 else c.incarnation.ts_recent)) := by
  have hsyn_ne : ((pl.flags &&& arrive.SYN) != 0#u8) = pl.flags.val.testBit 1 :=
    testBit_and_mask_ne_zero pl.flags arrive.SYN 1 (by simp [arrive.SYN_eq])
  have hack_ne : ((pl.flags &&& arrive.ACK) != 0#u8) = pl.flags.val.testBit 4 :=
    testBit_and_mask_ne_zero pl.flags arrive.ACK 4 (by simp [arrive.ACK_eq])
  have hack_eq0 : decide ((pl.flags &&& arrive.ACK) = 0#u8) = !pl.flags.val.testBit 4 :=
    testBit_and_mask_eq_zero pl.flags arrive.ACK 4 (by simp [arrive.ACK_eq])
  have hece5 : arrive.ECE.val.testBit 5 = false := by rewrite [arrive.ECE_eq]; decide
  have hece6 : arrive.ECE.val.testBit 6 = true := by rewrite [arrive.ECE_eq]; decide
  have hece7 : arrive.ECE.val.testBit 7 = false := by rewrite [arrive.ECE_eq]; decide
  have hcwr5 : arrive.CWR.val.testBit 5 = false := by rewrite [arrive.CWR_eq]; decide
  have hcwr6 : arrive.CWR.val.testBit 6 = false := by rewrite [arrive.CWR_eq]; decide
  have hcwr7 : arrive.CWR.val.testBit 7 = true := by rewrite [arrive.CWR_eq]; decide
  have hurg5 : arrive.URG.val.testBit 5 = true := by rewrite [arrive.URG_eq]; decide
  have hurg6 : arrive.URG.val.testBit 6 = false := by rewrite [arrive.URG_eq]; decide
  have hurg7 : arrive.URG.val.testBit 7 = false := by rewrite [arrive.URG_eq]; decide
  have hsat : (core.num.U64.saturating_add pl.seq pl.text).val =
      min (pl.seq.val + pl.text.val) seq.FAR.val :=
    TcpLayerTopTimersTickRow.u64_sat_add_val pl.seq pl.text
  have hecn_on : TcpEffect.outgoingEcnOn c = ecnIsOn c.incarnation.agreed.ecn := by
    unfold TcpEffect.outgoingEcnOn
    cases c.incarnation.agreed.ecn <;> rfl
  have hecn_en : TcpEffect.outgoingEcnEnabled c = ecnIsOn c.incarnation.ecn.enabled := by
    unfold TcpEffect.outgoingEcnEnabled
    cases c.incarnation.ecn.enabled <;> rfl
  have hfl0_facts :
      (TcpEffect.outgoingBaseFlags c pl).val.testBit 5 = false ∧
      (TcpEffect.outgoingBaseFlags c pl).val.testBit 6 = (if pl.flags.val.testBit 1 then
          if !pl.flags.val.testBit 4 && ecnIsOn c.incarnation.ecn.enabled then true
          else (pl.flags.val.testBit 4 && ecnIsOn c.incarnation.agreed.ecn)
        else ecnIsOn c.incarnation.agreed.ecn && c.incarnation.ecn.ece_owed && pl.flags.val.testBit 4) ∧
      (TcpEffect.outgoingBaseFlags c pl).val.testBit 7 = (if pl.flags.val.testBit 1 then
          !pl.flags.val.testBit 4 && ecnIsOn c.incarnation.ecn.enabled
        else ecnIsOn c.incarnation.agreed.ecn && c.incarnation.ecn.cwr_owed &&
          decide (0 < pl.text.val) &&
          decide (c.incarnation.send.max.val < min (pl.seq.val + pl.text.val) seq.FAR.val) &&
          decide (0 < c.incarnation.send.window.val)) := by
    unfold TcpEffect.outgoingBaseFlags
    rw [hsyn_ne, hack_ne, hack_eq0, hecn_on, hecn_en]
    cases hsyn : pl.flags.val.testBit 1 with
    | true =>
      simp only [hsyn, ↓reduceIte]
      cases h1 : (!pl.flags.val.testBit 4 && ecnIsOn c.incarnation.ecn.enabled) with
      | true =>
        simp only [h1, ↓reduceIte]
        refine ⟨?_, ?_, ?_⟩ <;>
          simp [UScalar.val_or, Nat.testBit_or, hno_urg, hno_ece, hno_cwr, hece5, hece6, hece7,
            hcwr5, hcwr6, hcwr7]
      | false =>
        simp only [h1, Bool.false_eq_true, ↓reduceIte]
        cases h2 : (pl.flags.val.testBit 4 && ecnIsOn c.incarnation.agreed.ecn) with
        | true =>
          simp only [h2, ↓reduceIte]
          refine ⟨?_, ?_, ?_⟩ <;>
            simp [UScalar.val_or, Nat.testBit_or, hno_urg, hno_ece, hno_cwr, hece5, hece6, hece7]
        | false =>
          simp only [h2, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hno_urg, hno_ece, hno_cwr⟩
    | false =>
      simp only [hsyn, Bool.false_eq_true, ↓reduceIte]
      cases hon : ecnIsOn c.incarnation.agreed.ecn with
      | false =>
        simp only [hon, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        exact ⟨hno_urg, hno_ece, hno_cwr⟩
      | true =>
        simp only [hon, ↓reduceIte, Bool.true_and]
        have hcwr_eq :
            (((c.incarnation.ecn.cwr_owed && decide (pl.text > 0#u64)) &&
              decide (core.num.U64.saturating_add pl.seq pl.text > c.incarnation.send.max)) &&
              decide (c.incarnation.send.window > 0#u64)) =
            (c.incarnation.ecn.cwr_owed && decide (0 < pl.text.val) &&
              decide (c.incarnation.send.max.val < min (pl.seq.val + pl.text.val) seq.FAR.val) &&
              decide (0 < c.incarnation.send.window.val)) := by
          have h0 : (0#u64 : U64).val = 0 := rfl
          simp only [TcpLayerTopTimersTickRow.uscalar_gt_iff, hsat, h0]
        rw [hcwr_eq]
        cases hece_c : (c.incarnation.ecn.ece_owed && pl.flags.val.testBit 4) <;>
          cases hcwr_c : (c.incarnation.ecn.cwr_owed && decide (0 < pl.text.val) &&
            decide (c.incarnation.send.max.val < min (pl.seq.val + pl.text.val) seq.FAR.val) &&
            decide (0 < c.incarnation.send.window.val)) <;>
          simp [hece_c, hcwr_c, UScalar.val_or, Nat.testBit_or, hno_urg, hno_ece, hno_cwr,
            hece5, hece6, hece7, hcwr5, hcwr6, hcwr7]
  obtain ⟨hfl0_5, hfl0_6, hfl0_7⟩ := hfl0_facts
  have hurg_cond :
      TcpEffect.outgoingUrgentCond c pl =
      (c.incarnation.send_cold.urgent_active && !pl.flags.val.testBit 1 &&
        decide (c.incarnation.send.una.val ≤ pl.seq.val) &&
        decide (pl.seq.val < c.incarnation.send_cold.urgent.val)) := by
    unfold TcpEffect.outgoingUrgentCond
    rw [hsyn_ne]
    simp only [Bool.not_eq_true, decide_eq_decide, TcpLayerTopTimersTickRow.uscalar_ge_iff,
      TcpLayerTopTimersTickRow.uscalar_gt_iff]
    cases pl.flags.val.testBit 1 <;> simp
  cases (TcpEffect.outgoing_effect iR iM eR eM c pl win o).mp h with
  | @mk _ _ outFlags _ _ _ hurg_run _ hopts =>
    have hfl1_b : outFlags.val.testBit 5 =
          (c.incarnation.send_cold.urgent_active && !pl.flags.val.testBit 1 &&
            decide (c.incarnation.send.una.val ≤ pl.seq.val) &&
            decide (pl.seq.val < c.incarnation.send_cold.urgent.val)) ∧
        outFlags.val.testBit 6 = (TcpEffect.outgoingBaseFlags c pl).val.testBit 6 ∧
        outFlags.val.testBit 7 = (TcpEffect.outgoingBaseFlags c pl).val.testBit 7 := by
      cases hurg_run with
      | off hcf =>
        rw [hurg_cond] at hcf
        exact ⟨hfl0_5.trans hcf.symm, rfl, rfl⟩
      | on hct _ _ =>
        rw [hurg_cond] at hct
        refine ⟨?_, ?_, ?_⟩ <;>
          simp [hct, UScalar.val_or, Nat.testBit_or, hfl0_5, hurg5, hurg6, hurg7]
    obtain ⟨hmss, hws, hsp, hts_some, hts_val⟩ := options_wire_facts iR iM eR eM c pl.flags _ _ hopts
    exact ⟨hfl1_b.2.1.trans hfl0_6, hfl1_b.2.2.trans hfl0_7, hfl1_b.1,
      hmss, hws, hsp, hts_some, hts_val⟩

theorem seg_mssValues_of_opts (seg : Segment) (s : fictionet_proto_tcp.segment.Summary)
    (h : seg.options = TcpSegmentRfc.optsOf s) :
    seg.mssValues = match s.mss with | some m => [m.val] | none => [] := by
  unfold Segment.mssValues; rw [h]; unfold TcpSegmentRfc.optsOf
  cases s.mss <;> cases s.window_scale <;> cases s.timestamps <;> cases s.sack_permitted <;>
    (by_cases hlen : 0 < s.sack_len.val <;> simp [hlen, TcpSegmentRfc.u16_toNat])

theorem seg_wsValues_of_opts (seg : Segment) (s : fictionet_proto_tcp.segment.Summary)
    (h : seg.options = TcpSegmentRfc.optsOf s) :
    seg.wsValues = match s.window_scale with | some c => [c.val] | none => [] := by
  unfold Segment.wsValues; rw [h]; unfold TcpSegmentRfc.optsOf
  cases s.mss <;> cases s.window_scale <;> cases s.timestamps <;> cases s.sack_permitted <;>
    (by_cases hlen : 0 < s.sack_len.val <;> simp [hlen, TcpSegmentRfc.toNat_ofNat_u8])

theorem seg_tsValues_of_opts (seg : Segment) (s : fictionet_proto_tcp.segment.Summary)
    (h : seg.options = TcpSegmentRfc.optsOf s) :
    seg.tsValues = match s.timestamps with
      | some t => [(UInt32.ofNat t.value.val, UInt32.ofNat t.echo.val)]
      | none => [] := by
  unfold Segment.tsValues; rw [h]; unfold TcpSegmentRfc.optsOf
  cases s.mss <;> cases s.window_scale <;> cases s.timestamps <;> cases s.sack_permitted <;>
    (by_cases hlen : 0 < s.sack_len.val <;> simp [hlen])

theorem seg_hasSackPermitted_of_opts (seg : Segment) (s : fictionet_proto_tcp.segment.Summary)
    (h : seg.options = TcpSegmentRfc.optsOf s) :
    seg.hasSackPermitted = match s.sack_permitted with | .Yes => true | .No => false := by
  unfold Segment.hasSackPermitted; rw [h]; unfold TcpSegmentRfc.optsOf
  cases s.mss <;> cases s.window_scale <;> cases s.timestamps <;> cases s.sack_permitted <;>
    (by_cases hlen : 0 < s.sack_len.val <;> simp [hlen])

theorem finish_write_segOf_eq {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (b : output.Built) (o : fictionet_proto_tcp.segment.Outgoing)
    (out out' s1 s2 : Slice U8) (back : Slice U8 → Slice U8) (text : Usize)
    (sum : fictionet_codec.checksum.Internet)
    (hol : out.length = b.header.val + text.val)
    (htv : text.val = b.plan.text.val % 2 ^ System.Platform.numBits)
    (hsz : b.plan.text.val % 2 ^ System.Platform.numBits + 8 ≤ Usize.max)
    (hs1l : s1.length = b.header.val)
    (hback : ∀ s', (back s').val = out.val.setSlice! 0 s'.val)
    (hhl : TcpSegmentRfc.HlOut c.ends.network o 0 text.val (some (Slice.len s1)))
    (hs2v : s2.val = TcpSegmentRfc.hdrR o [] s1.length)
    (hsum : CodecMeaning.Holds sum
      (TcpSegmentRfc.pseudoBytes c.ends.network (s1.length + text.val) ++ s2.val))
    (h : (do
      let (out1, sum1) ←
        if text > 0#usize then do
          let i5 ← seq.sub0 b.plan.seq c.incarnation.send.una
          let (s4, index_mut_back1) ←
            core.slice.index.Slice.index_mut
              (core.slice.index.SliceIndexRangeFromUsizeSlice U8) (back s2)
              { start := b.header }
          let (s5, s6) ← output.Conn.copy_text iR iM eR eM c sum (UScalar.cast .Usize i5) s4
          ok (index_mut_back1 s6, s5)
        else ok (back s2, sum)
      let (s4, index_mut_back1) ←
        core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeToUsizeSlice U8) out1
          { «end» := b.header }
      let s5 ← fictionet_proto_tcp.segment.seal s4 sum1
      ok (true, index_mut_back1 s5)) = ok (true, out')) :
    ∃ (pay : List U8),
      Encodes (rowNet c.ends.network)
        (WireRoundTrip.sent (rowNet c.ends.network) (TcpSegmentRfc.segOf o [] pay))
        (tcpOcts out'.val) := by
  have hs2l : s2.val.length = b.header.val := by
    rw [hs2v, TcpLayerSegmentOut.hdrR_length _ _ _ (by
      simp only [TcpSegmentRfc.HlOut, Slice.len_val] at hhl
      simp only [List.length_nil]; omega)]
    exact hs1l
  have hout1_base : (back s2).val = s2.val ++ out.val.drop b.header.val := by
    rw [hback]; unfold List.setSlice!
    simp only [List.take_zero, List.nil_append, Nat.zero_add]
    rw [show min s2.val.length (out.val.length - 0) = b.header.val by
      simp only [Slice.length] at hol; omega, List.take_of_length_le (by omega)]
  obtain ⟨⟨out1, sum1⟩, hmid, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have hmid_facts : ∃ (s4 : Slice U8),
      out1.val = s2.val ++ s4.val ∧ s4.val.length = text.val ∧
      sum1 = s4.val.foldl CodecMeaning.ibyte sum := by
    split at hmid
    · obtain ⟨i2, hi2, hmid⟩ := bind_ok_inv hmid
      obtain ⟨⟨s3, back1⟩, hs3, hmid⟩ := bind_ok_inv hmid
      obtain ⟨⟨s3', back1'⟩, hs3', hs3v, _, hback1⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := b.header }
          (back s2) (by show b.header.val ≤ (back s2).val.length; rw [hout1_base]; simp; omega))
      rw [Slice.index_mut_SliceIndexRangeFromUsizeSliceInst, hs3'] at hs3
      obtain ⟨e3, e4⟩ := Prod.mk.inj (ok_inj hs3); subst e3 e4
      obtain ⟨⟨sum1', s4⟩, hct, hmid⟩ := bind_ok_inv hmid
      obtain ⟨e5, e6⟩ := Prod.mk.inj (ok_inj hmid); subst e5 e6
      have hs3val : s3'.val = out.val.drop b.header.val := by
        have : s3'.val = (back s2).val.drop b.header.val := hs3v
        rw [this, hout1_base, List.drop_left' hs2l]
      have hs3len : s3'.length = text.val := by
        show s3'.val.length = _; rw [hs3val, List.length_drop]; simp only [Slice.length] at hol; omega
      obtain ⟨_, _, _, hs4l, hsum1⟩ :=
        TcpLayerSegmentOut.copy_text_facts iR iM eR eM _ _ _ _ _ _
          (by rw [hs3len, htv]; exact hsz) hct
      have hs4len : s4.val.length = text.val := by rw [hs4l, hs3len]
      have hback1' : ∀ s', (back1' s').val = (back s2).val.setSlice! b.header.val s'.val := hback1
      have hout2 : (back1' s4).val = s2.val ++ s4.val := by
        rw [hback1', hout1_base,
          CodecMeaning.setSlice_eq _ _ _ (by simp; simp only [Slice.length] at hol; omega),
          List.take_left' hs2l,
          List.drop_eq_nil_of_le (by simp; simp only [Slice.length] at hol; omega),
          List.append_nil]
      exact ⟨s4, hout2, hs4len, hsum1⟩
    · rename_i hle0
      have ht0 : text.val = 0 := by
        have := mt (TcpLayerArrive.uscalar_lt_iff 0#usize text).mpr hle0
        change ¬ 0 < text.val at this; omega
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hmid); subst e1 e2
      have hdrop0 : out.val.drop b.header.val = [] :=
        List.drop_eq_nil_of_le (by simp only [Slice.length] at hol; omega)
      refine ⟨(Std.Array.empty U8).to_slice, ?_, ?_, ?_⟩
      · rw [hout1_base, hdrop0]; simp [Std.Array.empty]
      · simp [Std.Array.empty, ht0]
      · simp [Std.Array.empty]
  obtain ⟨s4, hout2, hs4len, hsum1⟩ := hmid_facts
  obtain ⟨⟨s5, back2⟩, hs5, h⟩ := bind_ok_inv h
  obtain ⟨⟨s5', back2'⟩, hs5', hs5v, _, hback2⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header }
      out1 (by show b.header.val ≤ out1.val.length; rw [hout2]; simp; omega))
  rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs5'] at hs5
  obtain ⟨e5, e6⟩ := Prod.mk.inj (ok_inj hs5); subst e5 e6
  have hs52 : s5' = s2 := by
    apply Slice.ext
    have : s5'.val = out1.val.slice 0 b.header.val := hs5v
    rw [this, hout2, List.slice]; simp only [List.drop_zero, Nat.sub_zero]
    rw [List.take_left' hs2l]
  obtain ⟨s6, hs6, h⟩ := bind_ok_inv h
  rw [hs52] at hs6
  have hs6l : s6.val.length = b.header.val := by
    have := TcpLayerSegmentOut.seal_length _ _ _ (by
      show 18 ≤ s2.val.length; rw [hs2l]
      simp only [TcpSegmentRfc.HlOut, Slice.len_val] at hhl; omega) hs6
    exact this.trans hs2l
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
  have hback2' : ∀ s', (back2' s').val = out1.val.setSlice! 0 s'.val := hback2
  have hout3 : (back2' s6).val = s6.val ++ s4.val := by
    rw [hback2', hout2]; unfold List.setSlice!
    simp only [List.take_zero, List.nil_append, Nat.zero_add, List.length_append]
    rw [show min s6.val.length (s2.val.length + s4.val.length - 0) = b.header.val by omega,
      List.take_of_length_le (by omega), List.drop_left' hs2l]
  have hh3 := CodecMeaning.holds_foldl s4.val _ _ hsum
  rw [← hsum1] at hh3
  obtain ⟨csum, hcsum_ok, hcsum_val⟩ := ok_of_spec (CodecMeaning.value_holds _ _ hh3)
  have h16 : (16#usize : Usize).val = 16 := rfl
  have hbh20 : 20 ≤ b.header.val := by
    have hlen := hhl.2.2.1
    rw [Slice.len_val] at hlen
    have hs1v : s1.val.length = b.header.val := hs1l
    omega
  obtain ⟨sealed, hseal_ok, hseal_val⟩ := ok_of_spec
    (TcpSegmentRfc.put16_spec s2 16#usize csum (by
      show (16#usize : Usize).val + 2 ≤ s2.val.length
      rw [h16, hs2l]; omega))
  have hseal_eq : fictionet_proto_tcp.segment.seal s2 sum1 = ok sealed := by
    unfold fictionet_proto_tcp.segment.seal; rw [hcsum_ok, bind_ok]; exact hseal_ok
  rw [hs6] at hseal_eq; obtain rfl := ok_inj hseal_eq
  have hhl' := hhl
  simp only [TcpSegmentRfc.HlOut, Slice.len_val] at hhl'
  obtain ⟨hs_sack, hL_opt, hlen_opt, hmax_opt⟩ := hhl'
  have hnet_eq : TcpSegmentRfc.netOf c.ends.network = rowNet c.ends.network := by
    cases c.ends.network <;> rfl
  have henc : tcpOcts (s6.val ++ s4.val) =
      WireRoundTrip.encode (rowNet c.ends.network) (TcpSegmentRfc.segOf o [] s4.val) := by
    have hx0 : TcpSegmentRfc.tb ([] : List U8) = WireRoundTrip.optionBytes [] := rfl
    change TcpSegmentRfc.tb (s6.val ++ s4.val) = _
    rw [← hnet_eq, hseal_val, hcsum_val, hs2v, h16, ← hs4len]
    unfold TcpSegmentRfc.hdrR
    exact TcpSegmentRfc.encode_eq c.ends.network o [] [] s4.val hx0 hs_sack (by simpa using hL_opt)
      s1.length (by simpa using hlen_opt)
  refine ⟨s4.val, ?_⟩
  rw [hout3, henc]
  have hal := TcpSegmentRfc.area_length o [] [] rfl hs_sack
  simp only [List.append_nil, List.length_nil] at hal
  apply WireRoundTrip.encode_encodes
  · refine ⟨?_, ?_⟩
    · intro x hxm
      simp only [TcpSegmentRfc.segOf, List.append_nil] at hxm
      exact TcpSegmentRfc.optsOf_encodable _ hs_sack x hxm
    · simp only [TcpSegmentRfc.segOf, List.append_nil]; rw [hal]; omega
  · simp only [TcpSegmentRfc.segOf, List.append_nil, TcpSegmentRfc.tb_length, fixedHeaderLen]
    rw [hal, hs4len, ← hnet_eq]
    exact Nat.le_trans (by omega) hmax_opt

/-- **Complete wire-level option & flag readback** from `output.Conn.write` + `Encodes`
(covering BOTH the full-header path and the fast established path via `ColdMaskSound`). -/
theorem write_wire_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (b : output.Built) (len : Usize) (out out' : Slice U8)
    (seg : Segment)
    (ready : PreparedRowReady iR iM eR eM c b len)
    (hspan : TcpLayerSegmentFin.PlanTextSpan c b.plan)
    (hno_urg : b.plan.flags.val.testBit 5 = false)
    (hno_ece : b.plan.flags.val.testBit 6 = false)
    (hno_cwr : b.plan.flags.val.testBit 7 = false)
    (hwr : output.Conn.write iR iM eR eM c b out = ok (true, out'))
    (hencs : Encodes (rowNet c.ends.network) seg (tcpOcts out'.val)) :
    let syn := b.plan.flags.val.testBit 1
    let ack := b.plan.flags.val.testBit 4
    let ecnOn := ecnIsOn c.incarnation.agreed.ecn
    let ecnEn := ecnIsOn c.incarnation.ecn.enabled
    seg.mssValues = (if syn then [(UScalar.cast .U16 c.incarnation.agreed.receive_mss).val] else []) ∧
    seg.wsValues = (if syn && (!ack || scalingIsOn c.incarnation.agreed.scaling)
      then [c.incarnation.agreed.receive_shift.val] else []) ∧
    seg.hasSackPermitted = (syn && (!ack || sackIsOn c.incarnation.agreed.sack)) ∧
    (!seg.tsValues.isEmpty) = (stampsIsOn c.incarnation.agreed.stamps ||
      (syn && !ack && TcpLayerUser.connSynTimestampOffer c)) ∧
    (∀ q ∈ seg.tsValues,
      (∃ tv, conn.Conn.tx_tsval iR iM eR eM c = ok tv ∧ q.1 = UInt32.ofNat tv.val) ∧
      q.2 = (if syn && !ack then 0 else UInt32.ofNat c.incarnation.ts_recent.val)) ∧
    seg.header.flags.ece = (if syn then
        if !ack && ecnEn then true else (ack && ecnOn)
      else ecnOn && c.incarnation.ecn.ece_owed && ack) ∧
    seg.header.flags.cwr = (if syn then !ack && ecnEn
      else ecnOn && c.incarnation.ecn.cwr_owed && decide (0 < b.plan.text.val) &&
        decide (c.incarnation.send.max.val < min (b.plan.seq.val + b.plan.text.val) seq.FAR.val) &&
        decide (0 < c.incarnation.send.window.val)) ∧
    seg.header.flags.urg = (c.incarnation.send_cold.urgent_active && !syn &&
      decide (c.incarnation.send.una.val ≤ b.plan.seq.val) &&
      decide (b.plan.seq.val < c.incarnation.send_cold.urgent.val)) := by
  have htxt_le : b.plan.text.val ≤ 65535 := by
    obtain ⟨_, htot_le, _, _, _⟩ :=
      TcpLayerTopTimersBurstHost.build_header_and_len iR iM eR eM c b.plan b
        ready.cold_tx_sound ready.tx_ok ready.built_ok
    by_cases h0 : b.plan.text.val = 0
    · omega
    · have hp := Nat.pos_of_ne_zero h0
      have htv : (UScalar.cast .Usize b.plan.text).val = b.plan.text.val := by
        rw [UScalar.cast_val_eq]
        have h1 := (hspan hp).1; have h2 := (hspan hp).2.1
        have h3 : c.send_buffer.len.val < 2 ^ UScalarTy.Usize.numBits := c.send_buffer.len.hBounds
        exact Nat.mod_eq_of_lt (by omega)
      rw [htv] at htot_le; omega
  have hpow : 4294967296 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> norm_num
  have hmax_u : 4294967295 ≤ Usize.max := by
    rw [Usize.max_def]; rcases System.Platform.numBits_eq with e | e <;> simp [Usize.numBits, e]
  have hsz : b.plan.text.val % 2 ^ System.Platform.numBits + 8 ≤ Usize.max := by
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  let text := TcpEffect.writeText b
  have htv : text.val = b.plan.text.val % 2 ^ System.Platform.numBits := by
    rw [UScalar.cast_val_eq]; rfl
  match (TcpEffect.output_write_effect iR iM eR eM c b out (true, out')).mp hwr with
  | .written (totalLen := i1) (sum0 := sum) (out1 := outMid)
      (len_ok := hi1) (len_eq := hlen) (header_run := hhdr) (tail_run := htail) =>
    have hi1v := add_ok _ _ _ hi1
    have hlen' : out.val.length = i1.val := by
      have hv := congrArg UScalar.val hlen
      rw [Slice.len_val] at hv
      exact hv
    have hol : out.length = b.header.val + text.val := by
      show out.val.length = _
      rw [hlen', hi1v]
    have htail_eq : ∀ (s2' : Slice U8) (back' : Slice U8 → Slice U8)
        (hmid : outMid = back' s2'),
        (do
          let (out1, sum1) ←
            if text > 0#usize then do
              let i5 ← seq.sub0 b.plan.seq c.incarnation.send.una
              let (s4, index_mut_back1) ←
                core.slice.index.Slice.index_mut
                  (core.slice.index.SliceIndexRangeFromUsizeSlice U8) (back' s2')
                  { start := b.header }
              let (s5, s6) ← output.Conn.copy_text iR iM eR eM c sum (UScalar.cast .Usize i5) s4
              ok (index_mut_back1 s6, s5)
            else ok (back' s2', sum)
          let (s4, index_mut_back1) ←
            core.slice.index.Slice.index_mut
              (core.slice.index.SliceIndexRangeToUsizeSlice U8) out1
              { «end» := b.header }
          let s5 ← fictionet_proto_tcp.segment.seal s4 sum1
          ok (true, index_mut_back1 s5)) = ok (true, out') := by
      intro s2' back' hmid
      rw [← hmid]
      cases htail with
      | with_text hpos hsub hslBody hcopy hslSeal hseal =>
        simp only [text]
        rw [ite_eq_left hpos, hsub, bind_ok, hslBody, bind_ok]
        simp only [uncurry_apply_pair]
        rw [hcopy, bind_ok]
        simp only [uncurry_apply_pair, bind_ok]
        rw [hslSeal, bind_ok]
        simp only [uncurry_apply_pair]
        rw [hseal, bind_ok]
      | empty_text hzero hslSeal hseal =>
        have hno : ¬ (text > 0#usize) := by
          simp only [text]
          rw [hzero]
          exact Nat.lt_irrefl _
        rw [ite_eq_right hno, bind_ok]
        simp only [uncurry_apply_pair]
        rw [hslSeal, bind_ok]
        simp only [uncurry_apply_pair]
        rw [hseal, bind_ok]
    match hhdr with
    | .full (hdr := s1) (hdr1 := s2) (back := back) _ hs1 hbeg =>
      obtain ⟨⟨s1', back'⟩, hs1', _, hs1l, hback⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header } out
          (by show b.header.val ≤ out.length; omega))
      rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1'] at hs1
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hs1); subst e1 e2
      match (TcpEffect.begin_syn_effect iR iM eR eM c b s1' (TcpEffect.writeText b) _).mp hbeg with
      | .mk (outgoing := o) ho hbeg' =>
        have hemp : ((Std.Array.empty U8).to_slice).val = [] := by simp [Std.Array.empty]
        obtain ⟨r0, hr0, hp0⟩ := ok_of_spec (TcpSegmentRfc.begin_spec c.ends.network o
          (Std.Array.empty U8).to_slice s1' text)
        rw [hbeg'] at hr0; obtain rfl := ok_inj hr0
        simp only [hemp] at hp0; obtain ⟨hhl, hs2v, hhs⟩ := hp0
        obtain ⟨pay, hencs_s⟩ := finish_write_segOf_eq iR iM eR eM c b o out out' s1' s2 back' text sum
          hol htv hsz hs1l hback hhl hs2v hhs (htail_eq s2 back' rfl)
        have hseg_eq : seg = WireRoundTrip.sent (rowNet c.ends.network) (TcpSegmentRfc.segOf o [] pay) :=
          Except.ok.inj (hencs.1.symm.trans hencs_s.1)
        subst hseg_eq
        obtain ⟨hece, hcwr, hurg, hmss, hws, hsp, hts_some, hts_val⟩ :=
          outgoing_wire_facts iR iM eR eM c b.plan b.window o hno_urg hno_ece hno_cwr ho
        have hopt_eq : (WireRoundTrip.sent (rowNet c.ends.network) (TcpSegmentRfc.segOf o [] pay)).options =
            TcpSegmentRfc.optsOf o.options := by
          simp [WireRoundTrip.sent, TcpSegmentRfc.segOf]
        have hfl_eq : (WireRoundTrip.sent (rowNet c.ends.network) (TcpSegmentRfc.segOf o [] pay)).header.flags =
            Flags.ofNat o.flags.val := rfl
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [seg_mssValues_of_opts _ _ hopt_eq, hmss]
          cases b.plan.flags.val.testBit 1 <;> rfl
        · rw [seg_wsValues_of_opts _ _ hopt_eq, hws]
          cases (b.plan.flags.val.testBit 1 && (!b.plan.flags.val.testBit 4 || scalingIsOn c.incarnation.agreed.scaling)) <;> rfl
        · rw [seg_hasSackPermitted_of_opts _ _ hopt_eq, hsp]
          cases (b.plan.flags.val.testBit 1 && (!b.plan.flags.val.testBit 4 || sackIsOn c.incarnation.agreed.sack)) <;> rfl
        · rw [seg_tsValues_of_opts _ _ hopt_eq]
          cases ht : o.options.timestamps <;> rw [ht] at hts_some <;> simp [← hts_some]
        · intro q hq
          rw [seg_tsValues_of_opts _ _ hopt_eq] at hq
          cases ht : o.options.timestamps with
          | none => rw [ht] at hq; cases hq
          | some ts =>
            rw [ht] at hq; simp only [List.mem_singleton] at hq; subst hq
            obtain ⟨htv_ok, hec_eq⟩ := hts_val ts ht
            refine ⟨⟨ts.value, htv_ok, rfl⟩, ?_⟩
            rw [hec_eq]; cases (b.plan.flags.val.testBit 1 && !b.plan.flags.val.testBit 4) <;> rfl
        · rw [hfl_eq]; exact hece
        · rw [hfl_eq]; exact hcwr
        · rw [hfl_eq]; exact hurg
    | .established (ack := ack) (seqWire := sq) (timestamps := timestamps)
        (hdr := s1) (hdr1 := s2) (back := back) hnf _ hts_run _ hs1 hbeg =>
      rw [TcpEffect.needs_full_header_val] at hnf
      have hor_f : ((b.plan.flags &&& arrive.SYN != 0#u8) || (c.incarnation.cold_mask &&& conn.COLD_TX != 0#u8)) = false :=
        ok_inj hnf
      have hsyn_f : b.plan.flags.val.testBit 1 = false := by
        have h1 := (Bool.or_eq_false_iff.mp hor_f).1
        rwa [testBit_and_mask_ne_zero b.plan.flags arrive.SYN 1 (by simp [arrive.SYN_eq])] at h1
      have hcm0 : (c.cold_mask.val &&& conn.COLD_TX.val) = 0 := by
        have h2 := (Bool.or_eq_false_iff.mp hor_f).2
        have heq := bne_eq_false_iff_eq.mp h2
        have hv := congrArg UScalar.val heq
        rwa [UScalar.val_and] at hv
      have hcold_f : coldTx c = false := by
        by_contra hne_c
        exact ready.cold_tx_sound (Bool.eq_true_of_not_eq_false hne_c) hcm0
      have hece_f : c.incarnation.ecn.ece_owed = false := by
        unfold coldTx at hcold_f; simp only [Bool.or_eq_false_iff] at hcold_f; exact hcold_f.1.1.1.1.1.1.1.2
      have hcwr_f : c.incarnation.ecn.cwr_owed = false := by
        unfold coldTx at hcold_f; simp only [Bool.or_eq_false_iff] at hcold_f; exact hcold_f.1.1.1.1.1.1.2
      have hurg_f : c.incarnation.send_cold.urgent_active = false := by
        unfold coldTx at hcold_f; simp only [Bool.or_eq_false_iff] at hcold_f; exact hcold_f.1.1.1.1.1.2
      have hts_facts : timestamps.isSome = stampsIsOn c.incarnation.agreed.stamps ∧
          ∀ tv te, timestamps = some (tv, te) → conn.Conn.tx_tsval iR iM eR eM c = ok tv ∧ te = c.incarnation.ts_recent := by
        cases hts_run with
        | off hst =>
          rw [hst]
          exact ⟨rfl, fun _ _ hp => by cases hp⟩
        | on hst htv_ok =>
          rw [hst]
          refine ⟨rfl, fun _ _ hp => ?_⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp)
          exact ⟨htv_ok, rfl⟩
      obtain ⟨⟨s1', back'⟩, hs1', _, hs1l, hback⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header } out
          (by show b.header.val ≤ out.length; omega))
      rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1'] at hs1
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hs1); subst e1 e2
      obtain ⟨pc, hpc, hbs⟩ := ready.tx_ok.1
      obtain ⟨hhl, hs2v, hhs⟩ := TcpLayerSegmentOut.begin_established_spec
        c.ends.network c.tx_base_sum pc c.tx_max_len
        c.ends.local_port c.ends.remote_port sq ack b.plan.flags b.window timestamps s1' text sum s2
        hpc hbs ready.tx_ok.2 hbeg
      obtain ⟨pay, hencs_s⟩ := finish_write_segOf_eq iR iM eR eM c b _ out out' s1' s2 back' text sum
        hol htv hsz hs1l hback hhl hs2v hhs (htail_eq s2 back' rfl)
      have hseg_eq : seg = WireRoundTrip.sent (rowNet c.ends.network) (TcpSegmentRfc.segOf _ [] pay) :=
        Except.ok.inj (hencs.1.symm.trans hencs_s.1)
      subst hseg_eq
      have hopt_eq : (WireRoundTrip.sent (rowNet c.ends.network)
          (TcpSegmentRfc.segOf
            { source_port := c.ends.local_port, destination_port := c.ends.remote_port,
              sequence := sq, acknowledgment := ack, flags := b.plan.flags,
              window := b.window, urgent := 0#u16, options := TcpLayerSegmentOut.estSummary timestamps }
            [] pay)).options = TcpSegmentRfc.optsOf (TcpLayerSegmentOut.estSummary timestamps) := by
        simp [WireRoundTrip.sent, TcpSegmentRfc.segOf]
      have hfl_eq : (WireRoundTrip.sent (rowNet c.ends.network)
          (TcpSegmentRfc.segOf
            { source_port := c.ends.local_port, destination_port := c.ends.remote_port,
              sequence := sq, acknowledgment := ack, flags := b.plan.flags,
              window := b.window, urgent := 0#u16, options := TcpLayerSegmentOut.estSummary timestamps }
            [] pay)).header.flags = Flags.ofNat b.plan.flags.val := rfl
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [seg_mssValues_of_opts _ _ hopt_eq, hsyn_f]
        cases timestamps <;> rfl
      · rw [seg_wsValues_of_opts _ _ hopt_eq, hsyn_f]
        cases timestamps <;> rfl
      · rw [seg_hasSackPermitted_of_opts _ _ hopt_eq, hsyn_f]
        cases timestamps <;> rfl
      · rw [seg_tsValues_of_opts _ _ hopt_eq, hsyn_f]
        cases ht : timestamps with
        | none => rw [ht] at hts_facts; simp [← hts_facts.1, TcpLayerSegmentOut.estSummary]
        | some p => rw [ht] at hts_facts; simp [← hts_facts.1, TcpLayerSegmentOut.estSummary]
      · intro q hq
        rw [seg_tsValues_of_opts _ _ hopt_eq] at hq
        cases ht : timestamps with
        | none => rw [ht] at hq; simp [TcpLayerSegmentOut.estSummary] at hq
        | some p =>
          let (tv, te) := p
          rw [ht] at hq; simp [TcpLayerSegmentOut.estSummary] at hq
          rw [hq]
          obtain ⟨htv_ok, hec_eq⟩ := hts_facts.2 tv te ht
          rw [hsyn_f, hec_eq]
          exact ⟨⟨tv, htv_ok, rfl⟩, rfl⟩
      · rw [hfl_eq, hsyn_f, hece_f]; simp [Flags.ofNat, hno_ece]
      · rw [hfl_eq, hsyn_f, hcwr_f]; simp [Flags.ofNat, hno_cwr]
      · rw [hfl_eq, hsyn_f, hurg_f]; simp [Flags.ofNat, hno_urg]

/-- **100% unconditional `RowMatchesInc.syn_sent_syns` discharge** across `Layer.emit`
(all 5 clauses: `wsValues`, `tsValues`, `isEcnSetup`, `isNonEcnSetup`, and `window` via
`emit_syn_window`). -/
theorem syn_sent_syns_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {b : output.Built} {len : Usize} {out out' : Slice U8}
    {tx : Tx} {more : SendMore}
    (hrm0 : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hcore : SentCorePreserved row row')
    (ready : PreparedRowReady bR bM eR eM row b len)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row b.plan)
    (hbuf : ∃ st, bR.as_ref row.send_buffer.storage = ok st)
    (hring : RingWf lwB row.recv_buffer)
    (hempty : row.state = .SynSent → row.recv_buffer.len.val = 0)
    (hedge0 : row.state = .SynSent → row.recv.next = seq.CYCLE ∧ row.recv.edge = row.recv.next)
    (hstamps_off : row.state = .SynSent → row.agreed.stamps = .Off)
    (hno_ack_synSent : row.state = .SynSent → b.plan.flags.val.testBit 4 = false)
    (hsyn_bit : tx.seg.header.flags.syn = b.plan.flags.val.testBit 1)
    (hack_bit : tx.seg.header.flags.ack = b.plan.flags.val.testBit 4)
    (hno_urg : b.plan.flags.val.testBit 5 = false)
    (hno_ece : b.plan.flags.val.testBit 6 = false)
    (hno_cwr : b.plan.flags.val.testBit 7 = false)
    (hwr : output.Conn.write bR bM eR eM row b out = ok (true, out'))
    (hencs : Encodes (rowNet row.ends.network) tx.seg (tcpOcts out'.val))
    (hoffer_eq : TcpLayerUser.connSynTimestampOffer row' = TcpLayerUser.connSynTimestampOffer row) :
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    row'.state = .SynSent →
      ∀ s ∈ ourSyns inc2.proto,
        s.wsValues = [row'.agreed.receive_shift.val] ∧
        (!s.tsValues.isEmpty) = TcpLayerUser.connSynTimestampOffer row' ∧
        s.isEcnSetup = (match row'.ecn.enabled with | .On => true | .Off => false) ∧
        s.isNonEcnSetup = (match row'.ecn.enabled with | .Off => true | .On => false) ∧
        s.header.window.toNat = min (lwB.view row'.recv_buffer.storage).length 65535 ∧
        s.hasSackPermitted = true := by
  intro inc2 hss'
  have hss0 : row.state = .SynSent := by
    have h : row'.incarnation.state = .SynSent := hss'
    rcases hcore.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
    · exact e.symm.trans h
    · rw [e] at h; cases h
    · rw [e] at h; cases h
    · rw [e] at h; cases h
  have hproto2 : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
  rw [hproto2, TcpLayerTopTimersSendRfc.ourSyns_snoc_sent]
  have heq_shift : row'.agreed.receive_shift = row.agreed.receive_shift := by
    show row'.incarnation.agreed.receive_shift = row.incarnation.agreed.receive_shift
    rw [hcore.agreed_eq]
  have heq_en : row'.ecn.enabled = row.ecn.enabled := by
    show row'.incarnation.ecn.enabled = row.incarnation.ecn.enabled
    exact hcore.ecn_enabled_eq
  have heq_rb : row'.recv_buffer = row.recv_buffer := hcore.recv_buffer_eq
  intro s hs
  rw [List.mem_append] at hs
  rcases hs with hold | hnew
  · rw [heq_shift, hoffer_eq, heq_en, heq_rb]
    exact hrm0.syn_sent_syns hss0 s hold
  · cases hisSyn : tx.seg.isSyn with
    | false => rw [hisSyn] at hnew; simp at hnew
    | true =>
      rw [hisSyn] at hnew; simp only [↓reduceIte, List.mem_singleton] at hnew; subst hnew
      have hsyn_t : b.plan.flags.val.testBit 1 = true := by
        unfold Segment.isSyn at hisSyn
        rwa [hsyn_bit] at hisSyn
      have hack_f : b.plan.flags.val.testBit 4 = false := hno_ack_synSent hss0
      have hwf := write_wire_facts bR bM eR eM row b len out out' tx.seg ready hspan
        hno_urg hno_ece hno_cwr hwr hencs
      obtain ⟨_, hws, hsp, hts, _, hece, hcwr, _⟩ := hwf
      have hwin := TcpLayerTopTimersRowEmitInputs.emit_syn_window bR bM eR eM lwB row b len out out'
        tx.seg ready hspan hbuf hwr hencs hsyn_t hring (hempty hss0) (hedge0 hss0).1 (hedge0 hss0).2
      have hst_off : row.incarnation.agreed.stamps = .Off := hstamps_off hss0
      have htx_ack_f : tx.seg.header.flags.ack = false := hack_bit.trans hack_f
      have hinit : tx.seg.isInitialSyn = true := by
        unfold Segment.isInitialSyn; unfold Segment.isSyn at hisSyn; simp [hisSyn, htx_ack_f]
      have hnsa : tx.seg.isSynAck = false := by
        unfold Segment.isSynAck; simp [htx_ack_f]
      rw [heq_shift, hoffer_eq, heq_en, heq_rb]
      refine ⟨?_, ?_, ?_, ?_, hwin, ?_⟩
      · simpa [hsyn_t, hack_f] using hws
      · simpa [hsyn_t, hack_f, hst_off] using hts
      · unfold Segment.isEcnSetup Segment.isEcnSetupSyn Segment.isEcnSetupSynAck
        rw [hinit, hnsa, hece, hcwr, hsyn_t, hack_f]
        cases hen : row.incarnation.ecn.enabled <;> simp [hen]
      · unfold Segment.isNonEcnSetup Segment.isEcnSetup Segment.isEcnSetupSyn Segment.isEcnSetupSynAck
        rw [hisSyn, hinit, hnsa, hece, hcwr, hsyn_t, hack_f]
        cases hen : row.incarnation.ecn.enabled <;> simp [hen]
      · simpa [hsyn_t, hack_f] using hsp

end WireAndSynActiveFields

end TcpLayerTopTimersRowEmitActive
