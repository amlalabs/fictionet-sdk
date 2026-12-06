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
import TcpLayer.Lemmas.Timers.Burst.Host.PrepareRowPayloadBound
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Row.Emit.Active.OurSynsWsAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Active.SentBeforeSnocSentIff
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowMatchesIncAfterEmit
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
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

private theorem testBit_and_mask_ne_zero (f mask : U8) (k : Nat)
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

private theorem testBit_and_mask_eq_zero (f mask : U8) (k : Nat)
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
  unfold output.Conn.options at h
  obtain ⟨opts0, hopts0, h⟩ := bind_ok_inv h
  have hopt0_f : opts0.mss = none ∧ opts0.window_scale = none ∧ opts0.timestamps = none ∧
      opts0.sack_permitted = .No := by
    unfold fictionet_proto_tcp.segment.Summary.absent at hopts0
    obtain rfl := ok_inj hopts0; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨⟨st0, stamps_on⟩, hst0, h⟩ := bind_ok_inv h
  have hst_eq : st0 = c.incarnation.agreed.stamps ∧ stamps_on = stampsIsOn c.incarnation.agreed.stamps := by
    cases hs : c.incarnation.agreed.stamps <;> rw [hs] at hst0 <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hst0) <;> exact ⟨rfl, rfl⟩
  obtain ⟨hst0_eq, hst_on⟩ := hst_eq
  have hc_st : { c with incarnation := { c.incarnation with agreed := { c.incarnation.agreed with stamps := st0 } } } = c := by
    rw [hst0_eq]
  simp only [uncurry_apply_pair, lift, bind_ok, hc_st] at h
  obtain ⟨b_offer, hb_offer, h⟩ := bind_ok_inv h
  have hb_eq : b_offer = TcpLayerUser.connSynTimestampOffer c := by
    rw [TcpLayerUser.syn_timestamp_offer_readback] at hb_offer
    exact (ok_inj hb_offer).symm
  subst hb_eq
  obtain ⟨opts1, hopts1, h⟩ := bind_ok_inv h
  have hopts1_f : opts1.mss = none ∧ opts1.window_scale = none ∧ opts1.sack_permitted = .No ∧
      opts1.timestamps.isSome = (stampsIsOn c.incarnation.agreed.stamps ||
        (flags.val.testBit 1 && !flags.val.testBit 4 && TcpLayerUser.connSynTimestampOffer c)) ∧
      ∀ ts, opts1.timestamps = some ts →
        conn.Conn.tx_tsval iR iM eR eM c = ok ts.value ∧
        ts.echo = (if flags.val.testBit 1 && !flags.val.testBit 4 then 0#u32 else c.incarnation.ts_recent) := by
    rw [hst_on, hsyn_ne, hack_eq0] at hopts1
    split at hopts1
    · rename_i hts_on
      obtain ⟨tv, htv, hopts1⟩ := bind_ok_inv hopts1
      obtain ⟨ec, hec, hopts1⟩ := bind_ok_inv hopts1
      obtain rfl := ok_inj hopts1
      have hec_eq : ec = if flags.val.testBit 1 && !flags.val.testBit 4 then 0#u32 else c.incarnation.ts_recent := by
        split at hec
        · rename_i h1; rw [h1]; exact (ok_inj hec).symm
        · rename_i h1; rw [ite_eq_right h1]; exact (ok_inj hec).symm
      refine ⟨hopt0_f.1, hopt0_f.2.1, hopt0_f.2.2.2, by simp [hts_on], fun ts hts => ?_⟩
      obtain rfl := Option.some.inj hts
      exact ⟨htv, hec_eq⟩
    · rename_i hts_off
      obtain rfl := ok_inj hopts1
      have hts_f : (stampsIsOn c.incarnation.agreed.stamps ||
          (flags.val.testBit 1 && !flags.val.testBit 4 && TcpLayerUser.connSynTimestampOffer c)) = false :=
        Bool.eq_false_iff.mpr hts_off
      refine ⟨hopt0_f.1, hopt0_f.2.1, hopt0_f.2.2.2, by rw [hopt0_f.2.2.1, hts_f]; rfl,
        fun ts hts => by rw [hopt0_f.2.2.1] at hts; cases hts⟩
  rw [hsyn_ne] at h
  cases hsyn : flags.val.testBit 1 with
  | true =>
    simp only [hsyn, ↓reduceIte, lift, bind_ok] at h
    obtain ⟨scaled, hsc, h⟩ := bind_ok_inv h
    have hsc_eq : scaled = scalingIsOn c.incarnation.agreed.scaling := by
      cases hs : c.incarnation.agreed.scaling <;> rw [hs] at hsc <;> exact (ok_inj hsc).symm
    obtain ⟨o_ws, ho_ws, h⟩ := bind_ok_inv h
    have hows_eq : o_ws = if !flags.val.testBit 4 || scalingIsOn c.incarnation.agreed.scaling
        then some c.incarnation.agreed.receive_shift else none := by
      rw [Bool.true_and, hack_eq0, hsc_eq] at ho_ws
      split at ho_ws
      · rename_i hc; rw [hc]; exact (ok_inj ho_ws).symm
      · rename_i hc; rw [ite_eq_right hc]; exact (ok_inj ho_ws).symm.trans hopts1_f.2.1
    obtain ⟨sack_on, hsack, h⟩ := bind_ok_inv h
    have hsack_eq : sack_on = sackIsOn c.incarnation.agreed.sack := by
      cases hs : c.incarnation.agreed.sack <;> rw [hs] at hsack <;> exact (ok_inj hsack).symm
    rw [Bool.true_and, hack_eq0, hsack_eq] at h
    split at h
    · rename_i hsp; obtain rfl := ok_inj h
      refine ⟨rfl, by rw [hows_eq]; simp, by rw [hsp]; simp, ?_, ?_⟩
      · simpa [hsyn] using hopts1_f.2.2.2.1
      · simpa [hsyn] using hopts1_f.2.2.2.2
    · rename_i hsp; obtain rfl := ok_inj h
      refine ⟨rfl, by rw [hows_eq]; simp, by simp only [Bool.true_and]; rw [ite_eq_right hsp], ?_, ?_⟩
      · simpa [hsyn] using hopts1_f.2.2.2.1
      · simpa [hsyn] using hopts1_f.2.2.2.2
  | false =>
    simp only [hsyn, Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at h
    have hs_pres : s.mss = opts1.mss ∧ s.window_scale = opts1.window_scale ∧
        s.timestamps = opts1.timestamps ∧ s.sack_permitted = opts1.sack_permitted := by
      split at h
      · obtain ⟨cap, _, h⟩ := bind_ok_inv h
        split at h
        · exact fill_sack_preserves_header_opts iR iM eR eM c opts1 s cap h
        · obtain rfl := ok_inj h; exact ⟨rfl, rfl, rfl, rfl⟩
      · obtain rfl := ok_inj h; exact ⟨rfl, rfl, rfl, rfl⟩
    rw [hs_pres.1, hs_pres.2.1, hs_pres.2.2.1, hs_pres.2.2.2]
    exact ⟨hopts1_f.1, hopts1_f.2.1, hopts1_f.2.2.1,
      by simpa [hsyn] using hopts1_f.2.2.2.1, by simpa [hsyn] using hopts1_f.2.2.2.2⟩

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
  unfold output.Conn.outgoing at h
  simp only [lift, bind_ok] at h
  obtain ⟨⟨c1, ack⟩, hc1, h⟩ := bind_ok_inv h
  have hc1_eq : c1 = c := by
    split at hc1
    · obtain ⟨_, _, hc1⟩ := bind_ok_inv hc1; exact (Prod.mk.inj (ok_inj hc1)).1.symm
    · exact (Prod.mk.inj (ok_inj hc1)).1.symm
  rw [hc1_eq] at h
  simp only [uncurry_apply_pair, lift, bind_ok] at h
  obtain ⟨⟨e0, ecn_on⟩, he0, h⟩ := bind_ok_inv h
  have he0_eq : e0 = c.incarnation.agreed.ecn ∧ ecn_on = ecnIsOn c.incarnation.agreed.ecn := by
    cases he : c.incarnation.agreed.ecn <;> rw [he] at he0 <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj he0) <;> exact ⟨rfl, rfl⟩
  obtain ⟨he0_eq, hecn_on⟩ := he0_eq
  obtain ⟨⟨e1, ecn_en⟩, he1, h⟩ := bind_ok_inv h
  have he1_eq : e1 = c.incarnation.ecn.enabled ∧ ecn_en = ecnIsOn c.incarnation.ecn.enabled := by
    cases he : c.incarnation.ecn.enabled <;> rw [he] at he1 <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj he1) <;> exact ⟨rfl, rfl⟩
  obtain ⟨he1_eq, hecn_en⟩ := he1_eq
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨s0, fl0⟩, hfl0, h⟩ := bind_ok_inv h
  have hfl0_facts : s0 = c.incarnation.send ∧
      fl0.val.testBit 5 = false ∧
      fl0.val.testBit 6 = (if pl.flags.val.testBit 1 then
          if !pl.flags.val.testBit 4 && ecnIsOn c.incarnation.ecn.enabled then true
          else (pl.flags.val.testBit 4 && ecnIsOn c.incarnation.agreed.ecn)
        else ecnIsOn c.incarnation.agreed.ecn && c.incarnation.ecn.ece_owed && pl.flags.val.testBit 4) ∧
      fl0.val.testBit 7 = (if pl.flags.val.testBit 1 then
          !pl.flags.val.testBit 4 && ecnIsOn c.incarnation.ecn.enabled
        else ecnIsOn c.incarnation.agreed.ecn && c.incarnation.ecn.cwr_owed &&
          decide (0 < pl.text.val) &&
          decide (c.incarnation.send.max.val < min (pl.seq.val + pl.text.val) seq.FAR.val) &&
          decide (0 < c.incarnation.send.window.val)) := by
    rw [hsyn_ne, hecn_on, hecn_en] at hfl0
    cases hsyn : pl.flags.val.testBit 1 with
    | true =>
      simp only [hsyn, ↓reduceIte, lift, bind_ok] at hfl0
      obtain ⟨fl', hfl', hfl0⟩ := bind_ok_inv hfl0
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hfl0)
      rw [hack_eq0] at hfl'
      cases h1 : (!pl.flags.val.testBit 4 && ecnIsOn c.incarnation.ecn.enabled) with
      | true =>
        simp only [h1, ↓reduceIte, lift, bind_ok] at hfl'
        obtain rfl := ok_inj hfl'
        refine ⟨rfl, ?_, ?_, ?_⟩ <;>
          simp [UScalar.val_or, Nat.testBit_or, hno_urg, hno_ece, hno_cwr, hece5, hece6, hece7,
            hcwr5, hcwr6, hcwr7]
      | false =>
        simp only [h1, Bool.false_eq_true, ↓reduceIte, lift, bind_ok, hack_ne] at hfl'
        cases h2 : (pl.flags.val.testBit 4 && ecnIsOn c.incarnation.agreed.ecn) with
        | true =>
          simp only [h2, ↓reduceIte] at hfl'
          obtain rfl := ok_inj hfl'
          refine ⟨rfl, ?_, ?_, ?_⟩ <;>
            simp [UScalar.val_or, Nat.testBit_or, hno_urg, hno_ece, hno_cwr, hece5, hece6, hece7]
        | false =>
          simp only [h2, Bool.false_eq_true, ↓reduceIte] at hfl'
          obtain rfl := ok_inj hfl'
          exact ⟨rfl, hno_urg, hno_ece, hno_cwr⟩
    | false =>
      simp only [hsyn, Bool.false_eq_true, ↓reduceIte] at hfl0
      cases hon : ecnIsOn c.incarnation.agreed.ecn with
      | false =>
        simp only [hon, Bool.false_eq_true, ↓reduceIte, Bool.false_and] at hfl0 ⊢
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hfl0)
        exact ⟨rfl, hno_urg, hno_ece, hno_cwr⟩
      | true =>
        simp only [hon, ↓reduceIte, lift, bind_ok, Bool.true_and, hack_ne] at hfl0 ⊢
        obtain ⟨fl_a, hfla, hfl0⟩ := bind_ok_inv hfl0
        have hfla_b : fl_a.val.testBit 5 = false ∧
            fl_a.val.testBit 6 = (c.incarnation.ecn.ece_owed && pl.flags.val.testBit 4) ∧
            fl_a.val.testBit 7 = false := by
          cases hece_c : (c.incarnation.ecn.ece_owed && pl.flags.val.testBit 4) with
          | true =>
            simp only [hece_c, ↓reduceIte] at hfla; obtain rfl := ok_inj hfla
            refine ⟨?_, ?_, ?_⟩ <;>
              simp [UScalar.val_or, Nat.testBit_or, hno_urg, hno_ece, hno_cwr, hece5, hece6, hece7]
          | false =>
            simp only [hece_c, Bool.false_eq_true, ↓reduceIte] at hfla; obtain rfl := ok_inj hfla
            exact ⟨hno_urg, hno_ece, hno_cwr⟩
        obtain ⟨fl_b, hflb, hfl0⟩ := bind_ok_inv hfl0
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hfl0)
        have hcwr_eq :
            (((c.incarnation.ecn.cwr_owed && decide (pl.text > 0#u64)) &&
              decide (core.num.U64.saturating_add pl.seq pl.text > c.incarnation.send.max)) &&
              decide (c.incarnation.send.window > 0#u64)) =
            (c.incarnation.ecn.cwr_owed && decide (0 < pl.text.val) &&
              decide (c.incarnation.send.max.val < min (pl.seq.val + pl.text.val) seq.FAR.val) &&
              decide (0 < c.incarnation.send.window.val)) := by
          have h0 : (0#u64 : U64).val = 0 := rfl
          simp only [TcpLayerTopTimersTickRow.uscalar_gt_iff, hsat, h0]
        rw [hcwr_eq] at hflb
        cases hcwr_c : (c.incarnation.ecn.cwr_owed && decide (0 < pl.text.val) &&
            decide (c.incarnation.send.max.val < min (pl.seq.val + pl.text.val) seq.FAR.val) &&
            decide (0 < c.incarnation.send.window.val)) with
        | true =>
          simp only [hcwr_c, ↓reduceIte] at hflb; obtain rfl := ok_inj hflb
          refine ⟨rfl, ?_, ?_, ?_⟩ <;>
            simp [UScalar.val_or, Nat.testBit_or, hfla_b.1, hfla_b.2.1, hfla_b.2.2, hcwr5, hcwr6, hcwr7]
        | false =>
          simp only [hcwr_c, Bool.false_eq_true, ↓reduceIte] at hflb; obtain rfl := ok_inj hflb
          exact ⟨rfl, hfla_b.1, hfla_b.2.1, hfla_b.2.2⟩
  obtain ⟨hs0_eq, hfl0_5, hfl0_6, hfl0_7⟩ := hfl0_facts
  subst hs0_eq
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨fl1, urg⟩, hfl1, h⟩ := bind_ok_inv h
  have hurg_cond :
      (((c.incarnation.send_cold.urgent_active && decide (¬ ((pl.flags &&& arrive.SYN) != 0#u8) = true)) &&
        decide (pl.seq >= c.incarnation.send.una)) &&
        decide (c.incarnation.send_cold.urgent > pl.seq)) =
      (c.incarnation.send_cold.urgent_active && !pl.flags.val.testBit 1 &&
        decide (c.incarnation.send.una.val ≤ pl.seq.val) &&
        decide (pl.seq.val < c.incarnation.send_cold.urgent.val)) := by
    rw [hsyn_ne]
    simp only [Bool.not_eq_true, decide_eq_decide, TcpLayerTopTimersTickRow.uscalar_ge_iff,
      TcpLayerTopTimersTickRow.uscalar_gt_iff]
    cases pl.flags.val.testBit 1 <;> simp
  have hfl1_b : fl1.val.testBit 5 =
        (c.incarnation.send_cold.urgent_active && !pl.flags.val.testBit 1 &&
          decide (c.incarnation.send.una.val ≤ pl.seq.val) &&
          decide (pl.seq.val < c.incarnation.send_cold.urgent.val)) ∧
      fl1.val.testBit 6 = fl0.val.testBit 6 ∧
      fl1.val.testBit 7 = fl0.val.testBit 7 := by
    rw [hurg_cond] at hfl1
    cases hu : (c.incarnation.send_cold.urgent_active && !pl.flags.val.testBit 1 &&
        decide (c.incarnation.send.una.val ≤ pl.seq.val) &&
        decide (pl.seq.val < c.incarnation.send_cold.urgent.val)) with
    | true =>
      simp only [hu, ↓reduceIte, lift, bind_ok] at hfl1
      obtain ⟨_, _, hfl1⟩ := bind_ok_inv hfl1
      obtain ⟨_, _, hfl1⟩ := bind_ok_inv hfl1
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hfl1)
      refine ⟨?_, ?_, ?_⟩ <;>
        simp [UScalar.val_or, Nat.testBit_or, hfl0_5, hurg5, hurg6, hurg7]
    | false =>
      simp only [hu, Bool.false_eq_true, ↓reduceIte] at hfl1
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hfl1)
      exact ⟨hfl0_5, rfl, rfl⟩
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  have hc_rest : { c with incarnation := { c.incarnation with
      agreed := { c.incarnation.agreed with ecn := e0 },
      send := c.incarnation.send,
      ecn := { c.incarnation.ecn with enabled := e1 } } } = c := by
    rw [he0_eq, he1_eq]
  rw [hc_rest] at h
  obtain ⟨opts, hopts, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj h
  obtain ⟨hmss, hws, hsp, hts_some, hts_val⟩ := options_wire_facts iR iM eR eM c pl.flags _ opts hopts
  refine ⟨hfl1_b.2.1.trans hfl0_6, hfl1_b.2.2.trans hfl0_7, hfl1_b.1,
    hmss, hws, hsp, hts_some, hts_val⟩

private theorem seg_mssValues_of_opts (seg : Segment) (s : fictionet_proto_tcp.segment.Summary)
    (h : seg.options = TcpSegmentRfc.optsOf s) :
    seg.mssValues = match s.mss with | some m => [m.val] | none => [] := by
  unfold Segment.mssValues; rw [h]; unfold TcpSegmentRfc.optsOf
  cases s.mss <;> cases s.window_scale <;> cases s.timestamps <;> cases s.sack_permitted <;>
    (by_cases hlen : 0 < s.sack_len.val <;> simp [hlen, TcpSegmentRfc.u16_toNat])

private theorem seg_wsValues_of_opts (seg : Segment) (s : fictionet_proto_tcp.segment.Summary)
    (h : seg.options = TcpSegmentRfc.optsOf s) :
    seg.wsValues = match s.window_scale with | some c => [c.val] | none => [] := by
  unfold Segment.wsValues; rw [h]; unfold TcpSegmentRfc.optsOf
  cases s.mss <;> cases s.window_scale <;> cases s.timestamps <;> cases s.sack_permitted <;>
    (by_cases hlen : 0 < s.sack_len.val <;> simp [hlen, TcpSegmentRfc.toNat_ofNat_u8])

private theorem seg_tsValues_of_opts (seg : Segment) (s : fictionet_proto_tcp.segment.Summary)
    (h : seg.options = TcpSegmentRfc.optsOf s) :
    seg.tsValues = match s.timestamps with
      | some t => [(UInt32.ofNat t.value.val, UInt32.ofNat t.echo.val)]
      | none => [] := by
  unfold Segment.tsValues; rw [h]; unfold TcpSegmentRfc.optsOf
  cases s.mss <;> cases s.window_scale <;> cases s.timestamps <;> cases s.sack_permitted <;>
    (by_cases hlen : 0 < s.sack_len.val <;> simp [hlen])

private theorem seg_hasSackPermitted_of_opts (seg : Segment) (s : fictionet_proto_tcp.segment.Summary)
    (h : seg.options = TcpSegmentRfc.optsOf s) :
    seg.hasSackPermitted = match s.sack_permitted with | .Yes => true | .No => false := by
  unfold Segment.hasSackPermitted; rw [h]; unfold TcpSegmentRfc.optsOf
  cases s.mss <;> cases s.window_scale <;> cases s.timestamps <;> cases s.sack_permitted <;>
    (by_cases hlen : 0 < s.sack_len.val <;> simp [hlen])

private theorem finish_write_segOf_eq {B E : Type}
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
  have h := hwr
  unfold output.Conn.write at h
  simp only [lift, bind_ok] at h
  have htv : (UScalar.cast UScalarTy.Usize b.plan.text).val =
      b.plan.text.val % 2 ^ System.Platform.numBits := by rw [UScalar.cast_val_eq]; rfl
  generalize UScalar.cast UScalarTy.Usize b.plan.text = text at h htv
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  have hi1v := add_ok _ _ _ hi1
  split at h
  · simp at h
  rename_i hne
  have hol : out.length = b.header.val + text.val := by
    have : (↑out : List U8).length = i1.val := by simpa using hne
    show out.val.length = _; rw [this, hi1v]
  obtain ⟨nf, hnf, h⟩ := bind_ok_inv h
  split at h
  · -- Full-header path (`begin_syn` -> `outgoing` -> `segment.begin`).
    obtain ⟨⟨s1, back⟩, hs1, h⟩ := bind_ok_inv h
    obtain ⟨⟨s1', back'⟩, hs1', _, hs1l, hback⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header } out
        (by show b.header.val ≤ out.length; omega))
    rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1'] at hs1
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hs1); subst e1 e2
    obtain ⟨⟨osum, s2⟩, hbeg, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · simp at h
    rename_i sum
    unfold output.Conn.begin_syn at hbeg
    obtain ⟨o, ho, hbeg⟩ := bind_ok_inv hbeg
    simp only [lift, bind_ok] at hbeg
    have hemp : ((Std.Array.empty U8).to_slice).val = [] := by simp [Std.Array.empty]
    obtain ⟨r0, hr0, hp0⟩ := ok_of_spec (TcpSegmentRfc.begin_spec c.ends.network o
      (Std.Array.empty U8).to_slice s1' text)
    rw [hbeg] at hr0; obtain rfl := ok_inj hr0
    simp only [hemp] at hp0; obtain ⟨hhl, hs2v, hhs⟩ := hp0
    obtain ⟨pay, hencs_s⟩ := finish_write_segOf_eq iR iM eR eM c b o out out' s1' s2 back' text sum
      hol htv hsz hs1l hback hhl hs2v hhs h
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
  · -- Fast established path (`needs_full_header = false` → `SYN = 0` and `cold_mask &&& COLD_TX = 0`).
    rename_i hfast
    have hnf_f : nf = false := Bool.eq_false_iff.mpr hfast
    unfold output.Conn.needs_full_header at hnf
    simp only [lift, bind_ok] at hnf
    have hor_f : ((b.plan.flags &&& arrive.SYN != 0#u8) || (c.incarnation.cold_mask &&& conn.COLD_TX != 0#u8)) = false :=
      (ok_inj hnf).trans hnf_f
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
    obtain ⟨⟨c1, ack⟩, hack, h⟩ := bind_ok_inv h
    have hc1_eq : c1 = c := by
      split at hack
      · obtain ⟨_, _, hack⟩ := bind_ok_inv hack; exact (Prod.mk.inj (ok_inj hack)).1.symm
      · exact (Prod.mk.inj (ok_inj hack)).1.symm
    rw [hc1_eq] at h
    obtain ⟨⟨st0, b_st⟩, hstb, h⟩ := bind_ok_inv h
    have hst_eq : st0 = c.incarnation.agreed.stamps ∧ b_st = stampsIsOn c.incarnation.agreed.stamps := by
      cases hs : c.incarnation.agreed.stamps <;> rw [hs] at hstb <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hstb) <;> exact ⟨rfl, rfl⟩
    obtain ⟨hst0_eq, hbst_eq⟩ := hst_eq
    have hc_st : { c with incarnation := { c.incarnation with agreed := { c.incarnation.agreed with stamps := st0 } } } = c := by
      rw [hst0_eq]
    simp only [uncurry_apply_pair, hc_st] at h
    obtain ⟨timestamps, hts_step, h⟩ := bind_ok_inv h
    have hts_facts : timestamps.isSome = stampsIsOn c.incarnation.agreed.stamps ∧
        ∀ p, timestamps = some p → conn.Conn.tx_tsval iR iM eR eM c = ok p.1 ∧ p.2 = c.incarnation.ts_recent := by
      rw [hbst_eq] at hts_step
      cases hs : c.incarnation.agreed.stamps with
      | On =>
        simp only [hs, stampsIsOn, ↓reduceIte] at hts_step
        obtain ⟨tv, htv, hts_step⟩ := bind_ok_inv hts_step
        obtain rfl := ok_inj hts_step
        exact ⟨rfl, fun p hp => by obtain rfl := Option.some.inj hp; exact ⟨htv, rfl⟩⟩
      | Off =>
        simp only [hs, stampsIsOn, Bool.false_eq_true, ↓reduceIte] at hts_step
        obtain rfl := ok_inj hts_step
        exact ⟨rfl, fun _ hp => by cases hp⟩
    obtain ⟨sq, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨s1, back⟩, hs1, h⟩ := bind_ok_inv h
    obtain ⟨⟨s1', back'⟩, hs1', _, hs1l, hback⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header } out
        (by show b.header.val ≤ out.length; omega))
    rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1'] at hs1
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hs1); subst e1 e2
    obtain ⟨⟨osum, s2⟩, hbeg, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · simp at h
    rename_i sum
    obtain ⟨pc, hpc, hbs⟩ := ready.tx_ok.1
    obtain ⟨hhl, hs2v, hhs⟩ := TcpLayerSegmentOut.begin_established_spec
      c.ends.network c.tx_base_sum pc c.tx_max_len
      c.ends.local_port c.ends.remote_port sq ack b.plan.flags b.window timestamps s1' text sum s2
      hpc hbs ready.tx_ok.2 hbeg
    obtain ⟨pay, hencs_s⟩ := finish_write_segOf_eq iR iM eR eM c b _ out out' s1' s2 back' text sum
      hol htv hsz hs1l hback hhl hs2v hhs h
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
        rw [ht] at hq; simp [TcpLayerSegmentOut.estSummary] at hq
        rw [hq]
        obtain ⟨htv_ok, hec_eq⟩ := hts_facts.2 p ht
        rw [hsyn_f, hec_eq]
        exact ⟨⟨p.1, htv_ok, rfl⟩, rfl⟩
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
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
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

section OwedCongSendRulesAndRowReads

/-- **`RowMatchesInc.cong_sync` preservation** across `Layer.emit`
(covers all 11 conjuncts of `cong_sync`, including `congestionNow`, `mss` bounds, `dupAcks`,
`recovery`/`inRecovery`, `lossEpisode` + `RoundLast`/`RoundSync`, `rtoRecoveryPoint`,
`rx_ack_window`, `rowPreviousLoss`, `rowAvoidanceHistory`, and `rowRepairHistory`). -/
theorem cong_sync_preserved_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {pl : output.Plan} {tx : Tx} {more : SendMore} {end1 : U64}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row pl row' end1)
    (hcong_eq : row'.congestion = row.congestion)
    (hprev_loss_step : established inc.agreed inc.proto = true →
      rowPreviousLoss row' (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hprior_occ_lt_max : established inc.agreed inc.proto = true → ∀ i s n, i < (entries inc.log).length →
      (entries inc.log)[i]? = some (.sent s n) →
      streamSend inc.agreed (proj ((entries inc.log).take i)) s.seg = true →
      ∀ y, row.send.una.val ≤ y → y < row'.send.max.val →
        occupies s.seg (UInt32.ofNat y) = true →
        (∀ k, i < k → k ≤ (entries inc.log).length →
          outstanding (sndState inc.agreed (proj ((entries inc.log).take k))) (UInt32.ofNat y) = true) →
        y < row.send.max.val)
    (hround_step : established inc.agreed inc.proto = true →
      ∀ ep, (lossEpisode inc.agreed (entries inc.log)).1 = some ep →
        row'.send_cold.loss_flight = row.send_cold.loss_flight ∧
        row'.send_cold.ep_seg_budget = row.send_cold.ep_seg_budget ∧
        (row'.send_cold.ep_seg_sent.val > 0 →
          row'.send_cold.ep_last_seq.val < row'.send.max.val ∧
          RoundLast inc.agreed (entries inc.log ++ [.sent tx more])
            row'.send_cold.ep_last_seq.val) ∧
        RoundSync inc.agreed (entries inc.log ++ [.sent tx more]) ep
          row'.send.una.val row'.send.max.val
          row'.send_cold.ep_seg_sent.val row'.send_cold.ep_seg_budget.val) :
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    HasFourTuple row'.state → established inc2.agreed inc2.proto = true →
      (∃ c, congestionNow (entries inc2.log) = some c ∧
        c.cwnd = row'.congestion.cwnd.val ∧
        c.ssthresh = row'.congestion.ssthresh.val ∧
        c.smss = row'.congestion.mss.val) ∧
      row'.agreed.send_mss.val ≤ row'.congestion.mss.val ∧
      row'.congestion.mss.val ≤
        min inc2.agreed.sendMss (match row'.ends.network with | .V4 _ _ => 1460 | .V6 _ _ => 1220) -
          (match row'.agreed.stamps with | .On => 12 | .Off => 0) ∧
      (row'.congestion.duplicate_acks.val ≥ 3 ↔ dupAcks inc2.agreed (entries inc2.log) ≥ 3) ∧
      (row'.congestion.duplicate_acks.val < 3 →
        row'.congestion.duplicate_acks.val = dupAcks inc2.agreed (entries inc2.log)) ∧
      (row'.congestion.recovery = .Fast ↔
        (inRecovery inc2.agreed (entries inc2.log) = true ∨
         (lossEpisode inc2.agreed (entries inc2.log)).1.isSome = true)) ∧
      (inRecovery inc2.agreed (entries inc2.log) = true →
        (lossEpisode inc2.agreed (entries inc2.log)).1.isSome = true) ∧
      (∀ ep, (lossEpisode inc2.agreed (entries inc2.log)).1 = some ep →
        ep.recover = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
        ep.flight = row'.send_cold.loss_flight.val ∧
        row'.send.una.val ≤ row'.congestion.recover.val + 1 ∧
        row'.congestion.recover.val + 1 ≤ row'.send.max.val ∧
        row'.send_cold.ep_seg_budget.val ≤ max (ep.segments / 2) 1 ∧
        (row'.send_cold.ep_seg_sent.val > 0 → row'.send_cold.ep_last_seq.val < row'.send.max.val ∧
          RoundLast inc2.agreed (entries inc2.log) row'.send_cold.ep_last_seq.val) ∧
        RoundSync inc2.agreed (entries inc2.log) ep row'.send.una.val row'.send.max.val
          row'.send_cold.ep_seg_sent.val row'.send_cold.ep_seg_budget.val) ∧
      ((rtoRecoveryPoint inc2.agreed (entries inc2.log) ≠ none →
          row'.send.una.val ≤ row'.congestion.recover.val + 1) ∧
        (∀ rp, rtoRecoveryPoint inc2.agreed (entries inc2.log) = some rp →
          rp = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
          row'.congestion.recover.val + 1 ≤ row'.send.max.val)) ∧
      (row'.has_rx_ack_window = true ↔
        ((rxs inc2.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)).isEmpty = false) ∧
      (∀ r, ((rxs inc2.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)).getLast? = some r →
        row'.last_rx_ack_window.val = r.seg.header.window.toNat) ∧
      rowCongestionHistory row' inc2 := by
  intro inc2 _ hest'
  have hent2 : entries inc2.log = entries inc.log ++ [.sent tx more] := by
    rw [appendOwn_entries]; rfl
  have hproto2 : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
  have hag2 : inc2.agreed = inc.agreed := rfl
  have hest0 : established inc.agreed inc.proto = true := by
    rw [hproto2, hag2, TcpLayerTopTimersSendRfc.established_snoc_sent] at hest'; exact hest'
  obtain ⟨hc0, hm1, hm2, hd1, hd2, hrec1, hrec2, hep0, hrto0, hrx1, hrx2, hhist0⟩ :=
    hrm0.cong_sync hft hest0
  have hcn_eq : congestionNow (entries inc.log ++ [.sent tx more]) = congestionNow (entries inc.log) := by
    unfold congestionNow; simp [List.filterMap_append]
  have hdup_eq : dupAcks inc.agreed (entries inc.log ++ [.sent tx more]) = dupAcks inc.agreed (entries inc.log) := by
    unfold dupAcks
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hir_eq : inRecovery inc.agreed (entries inc.log ++ [.sent tx more]) = inRecovery inc.agreed (entries inc.log) := by
    unfold inRecovery
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hle1_eq : (lossEpisode inc.agreed (entries inc.log ++ [.sent tx more])).1 =
      (lossEpisode inc.agreed (entries inc.log)).1 := by
    unfold lossEpisode
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize List.foldl _ (none, none) (prefixes (entries inc.log)) = acc
    obtain ⟨a1, a2⟩ := acc
    cases a1 with
    | some ep => rfl
    | none =>
      cases a2 with
      | none => rfl
      | some w => dsimp only; split <;> [split <;> rfl; rfl]
  have hrto_eq : rtoRecoveryPoint inc.agreed (entries inc.log ++ [.sent tx more]) =
      rtoRecoveryPoint inc.agreed (entries inc.log) := by
    unfold rtoRecoveryPoint
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have huna' : row'.send.una = row.send.una := hcore.send_una_eq
  have hmax_mono : row.send.max.val ≤ row'.send.max.val := by
    show row.incarnation.send.max.val ≤ row'.incarnation.send.max.val; rw [hcur.max_val]; omega
  have hag_eq : row'.agreed = row.agreed := hcore.agreed_eq
  have hends_eq : row'.ends = row.ends := hcore.ends_eq
  have hhas_rx : row'.has_rx_ack_window = row.has_rx_ack_window := hcore.has_rx_ack_window_eq
  have hlast_rx : row'.last_rx_ack_window = row.last_rx_ack_window := hcore.last_rx_ack_window_eq
  -- `rowAvoidanceHistory` and `rowRepairHistory`: appending `.sent tx more` adds 0 to `caSum`/`gSum`!
  have havoid' : rowAvoidanceHistory row' inc2 := by
    unfold rowAvoidanceHistory
    rw [hent2, hag2, hcong_eq, huna']
    dsimp only
    intro i s n hi hget hss y hy1 hy2 hocc hstay
    have hlenA : (entries inc.log ++ [Entry.sent tx more]).length = (entries inc.log).length + 1 := by simp
    have hz : ∀ k, (entries inc.log).length ≤ k → k < (entries inc.log).length + 1 →
        (match (entries inc.log ++ [Entry.sent tx more])[k]?,
            congestionNow ((entries inc.log ++ [Entry.sent tx more]).take k) with
          | some (.congestion _ c), some pc =>
            if cubicOn ((entries inc.log ++ [Entry.sent tx more]).take k) = false ∧
                pc.ssthresh ≤ pc.cwnd ∧ caGrowth inc.agreed ((entries inc.log ++ [Entry.sent tx more]).take k) = true
            then c.cwnd - pc.cwnd else 0
          | _, _ => 0) = 0 := by
      intro k hk1 hk2
      have hk_eq : k = (entries inc.log).length := by omega
      subst hk_eq; simp
    by_cases hiL : i < (entries inc.log).length
    · rw [List.getElem?_append_left hiL] at hget
      rw [List.take_append_of_le_length (Nat.le_of_lt hiL)] at hss
      by_cases hy_old : y < row.send.max.val
      · obtain ⟨o1, o2⟩ := hhist0.2.1 i s n hiL hget hss y hy1 hy_old hocc (stay_of_prefix (by simp) hstay)
        let F : Nat → Nat := fun k =>
          match (entries inc.log ++ [Entry.sent tx more])[k]?,
              congestionNow ((entries inc.log ++ [Entry.sent tx more]).take k) with
          | some (Entry.congestion _ c), some pc =>
            if cubicOn ((entries inc.log ++ [Entry.sent tx more]).take k) = false ∧
                pc.ssthresh ≤ pc.cwnd ∧ caGrowth inc.agreed ((entries inc.log ++ [Entry.sent tx more]).take k) = true
            then c.cwnd - pc.cwnd else 0
          | _, _ => 0
        let G : Nat → Nat := fun k =>
          match (entries inc.log)[k]?, congestionNow ((entries inc.log).take k) with
          | some (Entry.congestion _ c), some pc =>
            if cubicOn ((entries inc.log).take k) = false ∧
                pc.ssthresh ≤ pc.cwnd ∧ caGrowth inc.agreed ((entries inc.log).take k) = true
            then c.cwnd - pc.cwnd else 0
          | _, _ => 0
        have heq := repairHist_sum_append (entries inc.log).length 1 i F G
          (fun k hk => by
            dsimp only [F, G]
            rw [List.getElem?_append_left hk, List.take_append_of_le_length (Nat.le_of_lt hk)]
            cases (entries inc.log)[k]? with
            | none => rfl
            | some e => cases e <;> cases congestionNow ((entries inc.log).take k) <;> rfl)
          hz
        have hM := repairHist_maxSmss_append (entries inc.log) [Entry.sent tx more] i
        rw [hlenA] at hM ⊢
        change (row.congestion.round_end.val ≤ y →
            (((List.range ((entries inc.log).length + 1)).filter (fun k => decide (i < k ∧ k ≤ (entries inc.log).length + 1 - 1))).map F).sum = 0) ∧
          (y < row.congestion.round_end.val →
            (((List.range ((entries inc.log).length + 1)).filter (fun k => decide (i < k ∧ k ≤ (entries inc.log).length + 1 - 1))).map F).sum ≤
              maxSmssInRange (entries inc.log ++ [Entry.sent tx more]) i ((entries inc.log).length + 1 - 1))
        rw [heq]
        exact ⟨o1, fun h => Nat.le_trans (o2 h) hM⟩
      · exact absurd (hprior_occ_lt_max hest0 i s n hiL hget hss y hy1 hy2 hocc (stay_of_prefix (by simp) hstay)) hy_old
    · have hi_eq : i = (entries inc.log).length := by simp at hi; omega
      subst hi_eq
      let F : Nat → Nat := fun k =>
        match (entries inc.log ++ [Entry.sent tx more])[k]?,
            congestionNow ((entries inc.log ++ [Entry.sent tx more]).take k) with
        | some (Entry.congestion _ c), some pc =>
          if cubicOn ((entries inc.log ++ [Entry.sent tx more]).take k) = false ∧
              pc.ssthresh ≤ pc.cwnd ∧ caGrowth inc.agreed ((entries inc.log ++ [Entry.sent tx more]).take k) = true
          then c.cwnd - pc.cwnd else 0
        | _, _ => 0
      rw [hlenA]
      change (row.congestion.round_end.val ≤ y →
          (((List.range ((entries inc.log).length + 1)).filter
            (fun k => decide ((entries inc.log).length < k ∧ k ≤ (entries inc.log).length + 1 - 1))).map F).sum = 0) ∧
        (y < row.congestion.round_end.val →
          (((List.range ((entries inc.log).length + 1)).filter
            (fun k => decide ((entries inc.log).length < k ∧ k ≤ (entries inc.log).length + 1 - 1))).map F).sum ≤
            maxSmssInRange (entries inc.log ++ [Entry.sent tx more]) (entries inc.log).length ((entries inc.log).length + 1 - 1))
      rw [repairHist_sum_append (entries inc.log).length 1 (entries inc.log).length F F (fun _ _ => rfl) hz]
      have hnil : (List.range (entries inc.log).length).filter
          (fun k => decide ((entries inc.log).length < k ∧ k ≤ (entries inc.log).length - 1)) = [] :=
        List.filter_eq_nil_iff.mpr (fun k hk => by rw [List.mem_range] at hk; simp; omega)
      rw [hnil]
      exact ⟨fun _ => rfl, fun _ => Nat.zero_le _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨hprev_loss_step hest0, havoid', ?_⟩⟩
  · rw [hent2, hcn_eq, hcong_eq]; exact hc0
  · rw [hag_eq, hcong_eq]; exact hm1
  · rw [hag_eq, hcong_eq, hends_eq, hag2]; exact hm2
  · rw [hent2, hag2, hdup_eq, hcong_eq]; exact hd1
  · rw [hent2, hag2, hdup_eq, hcong_eq]; exact hd2
  · rw [hent2, hag2, hir_eq, hle1_eq, hcong_eq]; exact hrec1
  · rw [hent2, hag2, hir_eq, hle1_eq]; exact hrec2
  · intro ep hep
    rw [hent2, hag2, hle1_eq] at hep
    obtain ⟨h1, h2, h3, h4, h5, _, _⟩ := hep0 ep hep
    obtain ⟨hlf, hbud, hrl, hrs⟩ := hround_step hest0 ep hep
    rw [huna', hbud] at hrs
    rw [hent2, hag2, hcong_eq, hlf, hbud, huna']
    exact ⟨h1, h2, h3, Nat.le_trans h4 hmax_mono, h5, hrl, hrs⟩
  · rw [hent2, hag2, hrto_eq, hcong_eq, huna']
    exact ⟨hrto0.1, fun rp hrp => ⟨(hrto0.2 rp hrp).1, Nat.le_trans (hrto0.2 rp hrp).2 hmax_mono⟩⟩
  · rw [hproto2, TcpLayerTopTimersSendRfc.rxs_snoc_sent, hhas_rx]; exact hrx1
  · rw [hproto2, TcpLayerTopTimersSendRfc.rxs_snoc_sent, hlast_rx]; exact hrx2
  · unfold rowRepairHistory
    rw [hent2, hag2, hcong_eq, huna']
    dsimp only
    intro i x0 m0 hi hget hrep hprem
    have hiL : i < (entries inc.log).length := by
      by_contra hge
      have hi_eq : i = (entries inc.log).length := by simp at hi; omega
      subst hi_eq
      simp at hget
    rw [List.getElem?_append_left hiL] at hget
    rw [List.take_append_of_le_length (Nat.le_of_lt hiL)] at hrep
    have hprem0 : ∀ k, i < k → k < (entries inc.log).length → ∀ e', (entries inc.log)[k]? = some e' →
        (match e' with
         | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
         | .congestion _ c' =>
             reactionEnd (entries inc.log) i ≤ k →
             ∀ pc', congestionNow ((entries inc.log).take k) = some pc' → pc'.cwnd ≤ c'.cwnd
         | _ => True) := by
      intro k hk1 hk2 e' hge
      have h := hprem k hk1 (by simp; omega) e' (by rw [List.getElem?_append_left hk2]; exact hge)
      cases e' <;> try exact h
      intro hre' pc' hpc'
      have hre_eq : reactionEnd (entries inc.log ++ [Entry.sent tx more]) i = reactionEnd (entries inc.log) i := by
        unfold reactionEnd; dsimp only
        have hlt_len : i + 1 ≤ (entries inc.log).length := by omega
        rw [List.drop_append_of_le_length hlt_len, List.takeWhile_append]
        split
        · rename_i htw_eq; simp [Entry.isReaction]; rw [List.length_drop] at htw_eq; exact htw_eq.symm
        · rfl
      exact h (by rw [hre_eq]; exact hre') pc'
        (by rw [List.take_append_of_le_length (Nat.le_of_lt hk2)]; exact hpc')
    obtain ⟨hss0, hsum0⟩ := hhist0.2.2 i x0 m0 hiL hget hrep hprem0
    have htw_iff : row'.state = .TimeWait ↔ row.state = .TimeWait := by
      constructor
      · intro h; rcases hcore.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
        · exact e.symm.trans h
        · change row'.incarnation.state = .TimeWait at h; rw [e] at h; cases h
        · change row'.incarnation.state = .TimeWait at h; rw [e] at h; cases h
        · change row'.incarnation.state = .TimeWait at h; rw [e] at h; cases h
      · intro h
        have h' : row.incarnation.state = .TimeWait := h
        rcases hcore.state_step with e | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
        · exact e.trans h'
        · rw [h'] at e; cases e
        · rw [h'] at e; cases e
        · rw [h'] at e; cases e
    refine ⟨fun hntw => hss0 (fun h => hntw (htw_iff.mpr h)), ?_⟩
    intro i' s n hii' hi' hget2 hss2 y hy1 hy2 hocc hstay
    have hlenA : (entries inc.log ++ [Entry.sent tx more]).length = (entries inc.log).length + 1 := by simp
    have hz : ∀ k, (entries inc.log).length ≤ k → k < (entries inc.log).length + 1 →
        (match (entries inc.log ++ [Entry.sent tx more])[k]?,
            congestionNow ((entries inc.log ++ [Entry.sent tx more]).take k) with
          | some (.congestion _ c), some pc =>
            if cubicOn ((entries inc.log ++ [Entry.sent tx more]).take k) = false then c.cwnd - pc.cwnd else 0
          | _, _ => 0) = 0 := by
      intro k hk1 hk2
      have hk_eq : k = (entries inc.log).length := by omega
      subst hk_eq; simp
    by_cases hi'L : i' < (entries inc.log).length
    · rw [List.getElem?_append_left hi'L] at hget2
      rw [List.take_append_of_le_length (Nat.le_of_lt hi'L)] at hss2
      have hy_old := hprior_occ_lt_max hest0 i' s n hi'L hget2 hss2 y hy1 hy2 hocc (stay_of_prefix (by simp) hstay)
      obtain ⟨o1, o2⟩ := hsum0 i' s n hii' hi'L hget2 hss2 y hy1 hy_old hocc (stay_of_prefix (by simp) hstay)
      let F : Nat → Nat := fun k =>
        match (entries inc.log ++ [Entry.sent tx more])[k]?,
            congestionNow ((entries inc.log ++ [Entry.sent tx more]).take k) with
        | some (Entry.congestion _ c), some pc =>
          if cubicOn ((entries inc.log ++ [Entry.sent tx more]).take k) = false then c.cwnd - pc.cwnd else 0
        | _, _ => 0
      let G : Nat → Nat := fun k =>
        match (entries inc.log)[k]?, congestionNow ((entries inc.log).take k) with
        | some (Entry.congestion _ c), some pc =>
          if cubicOn ((entries inc.log).take k) = false then c.cwnd - pc.cwnd else 0
        | _, _ => 0
      have heq := repairHist_sum_append (entries inc.log).length 1 i' F G
        (fun k hk => by
          dsimp only [F, G]
          rw [List.getElem?_append_left hk, List.take_append_of_le_length (Nat.le_of_lt hk)]
          cases (entries inc.log)[k]? with
          | none => rfl
          | some e => cases e <;> cases congestionNow ((entries inc.log).take k) <;> rfl)
        hz
      have hM := repairHist_maxSmss_append (entries inc.log) [Entry.sent tx more] i'
      rw [hlenA] at hM ⊢
      change (row.congestion.round_end.val ≤ y →
          (((List.range ((entries inc.log).length + 1)).filter (fun k => decide (i' < k ∧ k ≤ (entries inc.log).length + 1 - 1))).map F).sum = 0) ∧
        (y < row.congestion.round_end.val →
          (((List.range ((entries inc.log).length + 1)).filter (fun k => decide (i' < k ∧ k ≤ (entries inc.log).length + 1 - 1))).map F).sum ≤
            maxSmssInRange (entries inc.log ++ [Entry.sent tx more]) i' ((entries inc.log).length + 1 - 1))
      rw [heq]
      exact ⟨o1, fun h => Nat.le_trans (o2 h) hM⟩
    · have hi'_eq : i' = (entries inc.log).length := by simp at hi'; omega
      subst hi'_eq
      let F : Nat → Nat := fun k =>
        match (entries inc.log ++ [Entry.sent tx more])[k]?,
            congestionNow ((entries inc.log ++ [Entry.sent tx more]).take k) with
        | some (Entry.congestion _ c), some pc =>
          if cubicOn ((entries inc.log ++ [Entry.sent tx more]).take k) = false then c.cwnd - pc.cwnd else 0
        | _, _ => 0
      rw [hlenA]
      change (row.congestion.round_end.val ≤ y →
          (((List.range ((entries inc.log).length + 1)).filter
            (fun k => decide ((entries inc.log).length < k ∧ k ≤ (entries inc.log).length + 1 - 1))).map F).sum = 0) ∧
        (y < row.congestion.round_end.val →
          (((List.range ((entries inc.log).length + 1)).filter
            (fun k => decide ((entries inc.log).length < k ∧ k ≤ (entries inc.log).length + 1 - 1))).map F).sum ≤
            maxSmssInRange (entries inc.log ++ [Entry.sent tx more]) (entries inc.log).length ((entries inc.log).length + 1 - 1))
      rw [repairHist_sum_append (entries inc.log).length 1 (entries inc.log).length F F (fun _ _ => rfl) hz]
      have hnil : (List.range (entries inc.log).length).filter
          (fun k => decide ((entries inc.log).length < k ∧ k ≤ (entries inc.log).length - 1)) = [] :=
        List.filter_eq_nil_iff.mpr (fun k hk => by rw [List.mem_range] at hk; simp; omega)
      rw [hnil]
      exact ⟨fun _ => rfl, fun _ => Nat.zero_le _⟩

/-- **Drop-in `RowReads` producer** across `Layer.emit` (`Inc.appendOwn inc [.entry (.sent tx more)]`),
wiring landed `TcpLayerTopRowsInvPlusSynEmit.synSentFresh_after_sent` and
`TcpLayerTopRowReadsSynRecvMax.synRecvMaxLe_after_sent`. -/
theorem rowReads_after_emit_of_core {Bf Rn : Type}
    {row row' : conn.Conn Bf Rn} {inc : Inc Msg} {pl : output.Plan} {tx : Tx}
    {more : SendMore} {end1 : U64}
    (hrr0 : RowReads row inc)
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row pl row' end1)
    (hiss_le_max : row.send.iss.val ≤ row.send.max.val)
    (hno_init_syn_in_synRecv : row.state = .SynReceived → tx.seg.isInitialSyn = false)
    (htx_no_ect_synRecv : row.state = .SynReceived → tx.ect = false)
    (hka_off : HasFourTuple row'.state → row'.keep_alive_ms = seq.FAR → row'.probes_unanswered = 0#u8)
    (htw_pr : row'.state = .TimeWait → row'.probes_unanswered = 0#u8)
    (hece_eq : row'.ecn.ece_owed = row.ecn.ece_owed)
    (hecn_mark : HasFourTuple row'.state → row'.state ≠ .SynSent → EcnMayMarkReady row' →
      row'.agreed.ecn = .On → ecnMayMark (inc.proto ++ [.sent tx]) = true)
    (htw_ho : row'.state = .TimeWait → row'.retrans.first_handoff = conn.FirstHandoff.None)
    (hchal : HasFourTuple row'.state → row'.challenge.window_ms.val ≤ row'.now.val ∧
      ∀ (rb : Usize) (key : Std.Array U8 32#usize), row'.challenge.count.val ≤
        TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb key) inc.agreed
          (entries inc.log ++ [.sent tx more]) row'.challenge.window_ms.val)
    (hsyn_sent : row'.state = .SynSent →
      TcpLayerTopRowReads.SynSentFresh row' (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hprobe_sync : HasFourTuple row'.state →
      (row'.retrans.probe_seen = true ↔
        ((withPrefix (inc.proto ++ [.sent tx])).any fun pe => match pe.2 with
          | .sent x => isEffProbe inc.agreed pe.1 x.seg | _ => false) = true) ∧
      (row'.probe_answered = conn.Answered.Yes → row'.retrans.probe_seen = true))
    (hcrossing_eq : row'.incarnation.send_cold.crossing = row.incarnation.send_cold.crossing)
    (hunsent_wnd : row'.state = .SynReceived → row'.send.max = row'.send.iss →
      row'.recv.edge.val - row'.recv.next.val ≤ 65535)
    (hawaited_our : row'.state = .SynReceived → passiveOpen (inc.proto ++ [.sent tx]) = false →
      row'.incarnation.send_cold.crossing = .Awaited →
      TcpLayerTopRowReads.OurSynIss row inc.proto →
      TcpLayerTopRowReads.OurSynIss row' (inc.proto ++ [.sent tx]))
    (hreopen_from_tw_sr : row'.state = .SynReceived → row'.reopen.from_tw = row.reopen.from_tw)
    (hfin_ack : TcpLayerTopRowReads.FinAckOwed row')
    (hawaited_fresh : TcpLayerTopRowReads.AwaitedFresh row' (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hsynrecv_max : TcpLayerTopRowReads.SynRecvMaxLe row')
    (hsyn_unseen : row'.state ≠ .TimeWait → TcpLayerTopRowSynUnacked.SynUnackedUnseen row')
    (hfour_back : HasFourTuple row'.state → HasFourTuple row.state)
    (htw_back : row'.state ≠ .TimeWait → row.state ≠ .TimeWait)
    (hshift_off : TcpLayerTopRowReads.ShiftOff row')
    (hclosing_no_text : TcpLayerTopRowReads.ClosingNoText row')
    (hrecv_fin_state : TcpLayerTopRowReads.RecvFinState row')
    (hfin_past_iss : TcpLayerTopRowReads.FinPastIss row')
    (hfast_una_le : TcpLayerTopRowReads.FastUnaLe row')
    (hcwnd_le : TcpLayerTopRowReads.CwndLeLargest row')
    (hcwnd_floor : TcpLayerTopRowReads.CwndFloor row')
    (hfast_recover_lt_ru : TcpLayerTopRowReads.FastRecoverLtRu row')
    (hiss_guard : TcpLayerTopRowReads.IssGuard row')
    (hsst : TcpLayerTopRowReads.SynSentTimeoutCwnd row')
    (hmss_pos : TcpLayerTopRowReads.MssPos row')
    (hrst : tx.seg.header.flags.rst = false)
    (hseat : TcpLayerTopRowReads.SeatReads row' (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hcong_keep : row'.state = .SynReceived →
      row'.congestion.mss = row.congestion.mss ∧
        row'.send_cold.prev_loss_end = row.send_cold.prev_loss_end ∧
        row'.congestion.cwnd = row.congestion.cwnd ∧
        row'.congestion.recover = row.congestion.recover)
    -- a FIN-WAIT-1 or CLOSING row whose SYN is unacknowledged was FIN-WAIT-1, CLOSING or
    -- SYN-RECEIVED (CLOSE after the SYN,ACK: the FIN goes at SND.UNA = ISS), sends with its
    -- congestion state kept, a SYN,ACK only at SND.NXT = ISS, and leaves SND.NXT at ISS only by
    -- sending no SYN
    (hfw1_keep : (row'.state = .FinWait1 ∨ row'.state = .Closing) → row'.send.una = row'.send.iss →
      (row.state = .FinWait1 ∨ row.state = .Closing ∨ row.state = .SynReceived) ∧
        row.send.una = row.send.iss ∧
        row'.congestion = row.congestion ∧
        row'.send_cold.prev_loss_end = row.send_cold.prev_loss_end ∧
        tx.seg.isInitialSyn = false ∧
        (tx.seg.isSyn = true → row.send.next = row.send.iss) ∧
        (row'.send.next = row'.send.iss → row.send.next = row.send.iss ∧ tx.seg.isSyn = false))
    (hrto : TcpLayerTopRowReads.RtoArmed row')
    (htimer_cursor : TcpLayerTopRowReads.TimeoutResendCursor row')
    -- the segment's SYN bit is the plan's (`outgoing_wire_facts`)
    (hsyn_bit : tx.seg.header.flags.syn = pl.flags.val.testBit 1)
    -- `plan_syn_received` (`TcpLayerTopRowReadsSynRecvMax.plan_synRecv_shape`): no text, and
    -- the SYN,ACK goes at ISS, only at SND.NXT = ISS, without FIN
    (hplan_sr : row.state = .SynReceived → pl.text = 0#u64 ∧
      ((((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true →
        pl.seq = row.incarnation.send.iss ∧ row.incarnation.send.next = row.incarnation.send.iss ∧
        (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false))
    -- SEG.SEQ <= SND.MAX (`PlanFacts.seq_le_max`)
    (hseq_le : pl.seq.val ≤ row.incarnation.send.max.val)
    -- a FIN sent from SYN-RECEIVED moves the row to FIN-WAIT-1
    -- (`TcpLayerTopTimersBurstSent.sent_fin_leaves_synReceived`)
    (hleaves : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
      row'.state ≠ .SynReceived)
    (hsyn_timers : TcpLayerTopRowReads.SynTimersQuiet row')
    -- a SYN,ACK sent clears the owed first SYN,ACK (`SentPost.first_syn_ack_eq`); the segment's
    -- ACK bit is the plan's (`outgoing_wire_facts`)
    (hfsa : row'.send_cold.first_syn_ack =
      if (pl.flags &&& arrive.ACK) ≠ 0#u8 ∧
          ((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) ≠ 0#u8 then
        conn.FirstSynAck.Gone
      else row.send_cold.first_syn_ack)
    (hack_bit : tx.seg.header.flags.ack = pl.flags.val.testBit 4) :
    RowReads row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  have hproto2 : (Inc.appendOwn inc [.entry (.sent tx more)]).proto = inc.proto ++ [.sent tx] := by
    rw [appendOwn_proto]; rfl
  have hent2 : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log = entries inc.log ++ [.sent tx more] := by
    rw [appendOwn_entries]; rfl
  have hag2 : (Inc.appendOwn inc [.entry (.sent tx more)]).agreed = inc.agreed := rfl
  have hst_synRecv : row'.state = .SynReceived → row.state = .SynReceived := by
    intro h; change row'.incarnation.state = .SynReceived at h
    rcases hcore.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
    · exact e.symm.trans h
    · rw [e] at h; cases h
    · rw [e] at h; cases h
    · rw [e] at h; cases h
  -- `plan_syn_received` on the cursor: a SYN,ACK goes only at SND.NXT = ISS and moves
  -- SND.NXT and SND.MAX past the ISS; any other segment of a SYN-RECEIVED row keeps both
  have hsynm : tx.seg.isSyn =
      (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) :=
    hsyn_bit.trans (synMask_testBit pl.flags).symm
  have hz : (0#u64 : U64).val = 0 := rfl
  have hsyn_next : row.state = .SynReceived → tx.seg.isSyn = true →
      row.send.next = row.send.iss := fun hsr hs =>
    ((hplan_sr hsr).2 (hsynm.symm.trans hs)).2.1
  have hsyn_after : row'.state = .SynReceived → tx.seg.isSyn = true →
      row'.send.iss.val < row'.send.max.val ∧ row'.send.next ≠ row'.send.iss := by
    intro hsr' hs
    have hm := hsynm.symm.trans hs
    obtain ⟨htext, hshape⟩ := hplan_sr (hst_synRecv hsr')
    obtain ⟨hseq, -, hfin0⟩ := hshape hm
    have hend := hcur.end_val
    simp only [hfin0, Bool.false_eq_true, ↓reduceIte, htext] at hend
    rw [ite_eq_left hm] at hend
    have hseqv := congrArg UScalar.val hseq
    have hne : end1 ≠ pl.seq := by
      intro e
      have := congrArg UScalar.val e
      omega
    constructor
    · show row'.incarnation.send.iss.val < row'.incarnation.send.max.val
      rw [hcur.max_val, hcore.send_iss_eq]
      omega
    · intro heq
      have hv : row'.incarnation.send.next.val = row'.incarnation.send.iss.val :=
        congrArg UScalar.val heq
      have hn := hcur.next_val
      simp only [hne, ↓reduceIte] at hn
      rw [hcore.send_iss_eq] at hv
      omega
  have hnosyn_keep : row'.state = .SynReceived → tx.seg.isSyn = false →
      row'.send.next = row.send.next ∧ row'.send.max = row.send.max := by
    intro hsr' hs
    have hm := hsynm.symm.trans hs
    have htext := (hplan_sr (hst_synRecv hsr')).1
    have hfin0 : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false := by
      cases hf : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8)
      · rfl
      · exact absurd hsr' (hleaves hf)
    have hend := hcur.end_val
    simp only [hfin0, hm, Bool.false_eq_true, ↓reduceIte, htext] at hend
    have heq : end1 = pl.seq := UScalar.eq_of_val_eq (by omega)
    constructor
    · apply UScalar.eq_of_val_eq
      show row'.incarnation.send.next.val = row.incarnation.send.next.val
      rw [hcur.next_val]
      simp only [heq, ↓reduceIte]
    · apply UScalar.eq_of_val_eq
      show row'.incarnation.send.max.val = row.incarnation.send.max.val
      rw [hcur.max_val]
      omega
  have hpo_eq_sr : passiveOpen (inc.proto ++ [.sent tx]) = passiveOpen inc.proto := by
    unfold passiveOpen
    rw [TcpLayerTopTimersSendRfc.peerSyn_snoc_sent]
  have initial_eq_sr : row.state = .SynReceived →
      (ourSyns (inc.proto ++ [.sent tx])).any (·.isInitialSyn) =
        (ourSyns inc.proto).any (·.isInitialSyn) := by
    intro hsr
    have hnis := hno_init_syn_in_synRecv hsr
    rw [TcpLayerTopTimersSendRfc.ourSyns_snoc_sent, List.any_append]
    cases hsyn : tx.seg.isSyn <;> simp [hsyn, hnis]
  have hca_eq_sr : row.state = .SynReceived →
      crossingAckSeen (inc.proto ++ [.sent tx]) = crossingAckSeen inc.proto := fun hsr =>
    TcpProtoSpec.Progress.crossingAckSeen_snoc_sent _ tx (hno_init_syn_in_synRecv hsr)
  refine TcpLayerTopRowReads.RowReads.of_states TcpLayerTopRowReads.allStates
    (TcpLayerTopRowReads.mem_allStates _) ?_
  states_rest
  case ka_off_probes => exact hka_off
  case tw_probes_zero => exact htw_pr
  case ecn_off_quiet =>
    intro hft' hoff'
    have hft0 : HasFourTuple row.state := by
      change HasFourTuple row'.incarnation.state at hft'
      change HasFourTuple row.incarnation.state
      rcases hcore.state_step with e | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
      · rw [← e]; exact hft'
      · rw [e]; trivial
      · rw [e]; trivial
      · rw [e]; trivial
    have hoff0 : row.agreed.ecn = .Off := by
      change row'.incarnation.agreed.ecn = .Off at hoff'; rw [hcore.agreed_eq] at hoff'; exact hoff'
    rw [hece_eq]; exact hrr0.ecn_off_quiet hft0 hoff0
  case ecn_may_mark =>
    intro hft' hnss' ready hon'
    rw [hproto2]
    exact hecn_mark hft' hnss' ready hon'
  case tw_no_handoff => exact htw_ho
  case challenge_sync => exact fun hft' => by rw [hent2, hag2]; exact hchal hft'
  case syn_sent => exact hsyn_sent
  case probe_sync => exact fun hft' => by rw [hproto2, hag2]; exact hprobe_sync hft'
  case crossing_taken =>
    intro hsr' hpo' hne'
    have hsr0 := hst_synRecv hsr'
    rw [hproto2, TcpLayerTopTimersSendRfc.peerSyns_snoc_sent]
    rw [hproto2, initial_eq_sr hsr0] at hpo'
    exact hrr0.crossing_taken hsr0 hpo' (by rw [← hcrossing_eq]; exact hne')
  case crossing_awaited =>
    intro hsr' hpo' haw'
    have hsr0 := hst_synRecv hsr'
    rw [hproto2, TcpLayerTopTimersSendRfc.peerSyns_snoc_sent, hca_eq_sr hsr0]
    rw [hproto2, hpo_eq_sr] at hpo'
    exact hrr0.crossing_awaited hsr0 hpo' (by rw [← hcrossing_eq]; exact haw')
  case unsent_wnd => exact hunsent_wnd
  case unsent_crossing =>
    intro hsr' hmi'
    have hmi0 : row.send.max = row.send.iss := by
      apply UScalar.eq_of_val_eq
      have h1 : row'.send.max.val = row'.send.iss.val := congrArg UScalar.val hmi'
      have h2 : row.send.max.val ≤ row'.send.max.val := by
        show row.incarnation.send.max.val ≤ row'.incarnation.send.max.val; rw [hcur.max_val]; omega
      have h4 := congrArg UScalar.val hcore.send_iss_eq
      dsimp only [conn.Conn.send] at h1 h2 hiss_le_max ⊢
      omega
    rw [hcrossing_eq]; exact hrr0.unsent_crossing (hst_synRecv hsr') hmi0
  case awaited_syns =>
    intro hsr' hpo' haw'
    have hsr0 := hst_synRecv hsr'
    rw [hproto2] at hpo' ⊢
    have hpo0 : passiveOpen inc.proto = false := hpo_eq_sr ▸ hpo'
    obtain ⟨hpirs0, houri0⟩ := hrr0.awaited_syns hsr0 hpo0 (hcrossing_eq ▸ haw')
    refine ⟨fun theirs hth => ?_, hawaited_our hsr' hpo' haw' houri0⟩
    rw [TcpLayerTopTimersSendRfc.rxs_snoc_sent] at hth
    have h1 := hpirs0 theirs hth
    show theirs.seg.header.seq = UInt32.ofNat row'.incarnation.recv.irs.val
    rw [hcore.recv_irs_eq]; exact h1
  case reopened_settled =>
    intro hsr' hftw'
    rw [hcrossing_eq]
    have hftw0 : row.reopen.from_tw = true := (hreopen_from_tw_sr hsr').symm.trans hftw'
    exact hrr0.reopened_settled (hst_synRecv hsr') hftw0
  case fin_ack_owed => exact hfin_ack
  case awaited_fresh => exact hawaited_fresh
  case synrecv_max => exact hsynrecv_max
  case awaited_open =>
    intro hsr' haw'
    obtain ⟨hlog, hshift⟩ := hrr0.awaited_open (hst_synRecv hsr') (hcrossing_eq ▸ haw')
    refine ⟨?_, ?_⟩
    · rw [hproto2]
      exact TcpLayerTopRowReads.awaitedLogOk_append [.sent tx] (by simp [rxs, Event.rx?]) hlog
    · change row'.incarnation.agreed.scaling = .Off →
        row'.incarnation.agreed.send_shift.val = 0
      rw [hcore.agreed_eq]
      exact hshift
  case awaited_quiet =>
    intro hsr' hpo' haw'
    have hsr0 := hst_synRecv hsr'
    rw [hproto2, hpo_eq_sr] at hpo'
    obtain ⟨hece, hect⟩ := hrr0.awaited_quiet hsr0 hpo' (hcrossing_eq ▸ haw')
    refine ⟨hece_eq.trans hece, ?_⟩
    unfold ectEver
    rw [hproto2, TcpLayerTopTimersSendRfc.txs_snoc_sent, List.any_append]
    simp [htx_no_ect_synRecv hsr0, ectEver] at hect ⊢
    exact hect
  case syn_unseen => exact hsyn_unseen
  case synack_head =>
    intro four ntw
    unfold TcpLayerTopRowSynUnacked.SynAckOwedHead
    rw [hag2, hproto2]
    exact TcpLayerTopRowSynUnacked.head_snoc_sent
      (hrr0.synack_head (hfour_back four) (htw_back ntw))
  case shift_off => exact hshift_off
  case closing_no_text => exact hclosing_no_text
  case synack_ack =>
    intro st _ hm
    have four' : HasFourTuple row'.state := by rcases st with e | e | e <;> rw [e] <;> trivial
    have ntw' : row'.state ≠ .TimeWait := by
      rcases st with e | e | e <;> rw [e] <;> exact conn.State.noConfusion
    rw [hag2, hproto2] at hm
    exact absurd hm (TcpLayerTopRowSynUnacked.notMem_snoc_sent hrst
      (hrr0.synack_head (hfour_back four') (htw_back ntw')))
  case seat_reads => exact hseat
  case syn_recv_fresh =>
    intro hsr'
    have hsr0 := hst_synRecv hsr'
    obtain ⟨hmss, hprev, hcw, hrec⟩ := hcong_keep hsr'
    have h0 := hrr0.syn_recv_fresh hsr0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change row'.incarnation.congestion.mss = row'.incarnation.agreed.send_mss
      rw [hcore.agreed_eq]
      exact hmss.trans h0.mss_eq
    · change row'.incarnation.congestion.recovery ≠ .Fast
      rw [hcur.recovery]
      exact h0.not_fast
    · rw [hprev]; exact h0.prev_loss_zero
    · rw [hcw, hmss]; exact h0.iw_cap
    · rw [show row'.recv_cold = row.recv_cold from hcore.recv_cold_eq]; exact h0.early_far
    · intro hm hd
      have hmv := congrArg UScalar.val hm
      have hmx := hcur.max_val
      have hiv : row'.incarnation.send.iss.val = row.incarnation.send.iss.val :=
        congrArg UScalar.val hcore.send_iss_eq
      have hmax0 : row.send.max = row.send.iss := by
        apply UScalar.eq_of_val_eq
        change row.incarnation.send.max.val = row.incarnation.send.iss.val
        change row'.incarnation.send.max.val = row'.incarnation.send.iss.val at hmv
        have hil : row.incarnation.send.iss.val ≤ row.incarnation.send.max.val := hiss_le_max
        omega
      have hd0 : row.isn ≠ conn.Isn.Due := by
        intro e; apply hd; change row'.incarnation.isn = _; rw [hcore.isn_eq]; exact e
      change row'.incarnation.congestion.recover = row'.incarnation.send.iss
      rw [hrec, hcore.send_iss_eq]
      exact h0.recover_unsent hmax0 hd0
  case rto_armed => exact hrto
  case syn_recv_lost =>
    intro hsr'
    -- RFC 5681 section 3.1: a second SYN,ACK goes only after the RTO pulled SND.NXT
    -- back to ISS, which the old row's `syn_recv_lost` reads as one SMSS
    have hsr0 := hst_synRecv hsr'
    obtain ⟨hmss, -, hcw, -⟩ := hcong_keep hsr'
    have old := hrr0.syn_recv_lost hsr0
    have hnis := hno_init_syn_in_synRecv hsr0
    rw [hproto2]
    cases hs : tx.seg.isSyn with
    | true =>
      have hsa : tx.seg.isSynAck = true := by
        unfold Segment.isSyn at hs
        unfold Segment.isInitialSyn at hnis
        unfold Segment.isSynAck
        rw [hs] at hnis ⊢
        simpa using hnis
      obtain ⟨hmax', hnext'⟩ := hsyn_after hsr' hs
      refine ⟨fun _ => hmax', fun hl => ?_⟩
      rw [hcw, hmss]
      rcases hl with hl | ⟨hn, _⟩
      · rcases TcpLayerTopRowReads.synLost_snoc_sent_cases _ _ hnis hl with h | h
        · exact old.2 (Or.inl h)
        · exact old.2 (Or.inr ⟨hsyn_next hsr0 hs, h⟩)
      · exact absurd hn hnext'
    | false =>
      have hours : ourSyns (inc.proto ++ [.sent tx]) = ourSyns inc.proto := by
        rw [TcpLayerTopTimersSendRfc.ourSyns_snoc_sent]
        simp [hs]
      obtain ⟨hnext, hmax⟩ := hnosyn_keep hsr' hs
      have hiss : row'.send.iss = row.send.iss := hcore.send_iss_eq
      refine ⟨fun ha => ?_, fun hl => ?_⟩
      · rw [hours] at ha
        rw [hiss, hmax]
        exact old.1 ha
      · rw [hcw, hmss]
        rw [TcpLayerTopRowReads.synLost_snoc_sent _ _ hs, hours, hnext, hiss] at hl
        exact old.2 hl
  case fw1_syn_cong =>
    intro hfw hu
    -- RFC 5681 section 3.1: as `syn_recv_lost`, a second SYN,ACK goes only at SND.NXT = ISS
    obtain ⟨hfw0, hu0, hcg, hpl, hnis, hsyn, hnext⟩ := hfw1_keep hfw hu
    have hold : TcpLayerTopRowReads.SynUnackedCong row ∧
        ((synLost inc.proto = true ∨
          (row.send.next = row.send.iss ∧ (ourSyns inc.proto).any (·.isSynAck) = true)) →
          row.congestion.cwnd.val ≤ row.congestion.mss.val) := by
      rcases hfw0 with e | e | e
      · exact hrr0.fw1_syn_cong (Or.inl e) hu0
      · exact hrr0.fw1_syn_cong (Or.inr e) hu0
      · have f := hrr0.syn_recv_fresh e
        exact ⟨⟨f.mss_eq, f.not_fast, f.prev_loss_zero, f.iw_cap⟩, (hrr0.syn_recv_lost e).2⟩
    obtain ⟨h0, hl0⟩ := hold
    refine ⟨⟨?_, ?_, ?_, ?_⟩, fun hl => ?_⟩
    · rw [hcg]
      change row.incarnation.congestion.mss = row'.incarnation.agreed.send_mss
      rw [hcore.agreed_eq]
      exact h0.mss_eq
    · rw [hcg]; exact h0.not_fast
    · rw [hpl]; exact h0.prev_loss_zero
    · rw [hcg]; exact h0.iw_cap
    · rw [hcg]
      rw [hproto2] at hl
      rcases hl with hl | ⟨hn, hsa⟩
      · rcases TcpLayerTopRowReads.synLost_snoc_sent_cases _ _ hnis hl with h | h
        · exact hl0 (Or.inl h)
        · cases hs : tx.seg.isSyn with
          | true => exact hl0 (Or.inr ⟨hsyn hs, h⟩)
          | false =>
            rw [TcpLayerTopRowReads.synLost_snoc_sent _ _ hs] at hl
            exact hl0 (Or.inl hl)
      · obtain ⟨hn0, hs⟩ := hnext hn
        have hours : ourSyns (inc.proto ++ [.sent tx]) = ourSyns inc.proto := by
          rw [TcpLayerTopTimersSendRfc.ourSyns_snoc_sent]
          simp [hs]
        rw [hours] at hsa
        exact hl0 (Or.inr ⟨hn0, hsa⟩)
  case recv_fin_state => exact hrecv_fin_state
  case fin_past_iss => exact hfin_past_iss
  case fast_una_le => exact hfast_una_le
  case cwnd_le_largest => exact hcwnd_le
  case iss_guard => exact hiss_guard
  case isn_due_passive =>
    intro hsr' hmax' hdue'
    -- Sending keeps ISS, the ISS choice and how the row was opened; SND.MAX only grows,
    -- so a SYN-RECEIVED row at SND.MAX = ISS after the send was there before it.
    have hsr0 := hst_synRecv hsr'
    have hm' := hcur.max_val
    have hi' := congrArg UScalar.val hcore.send_iss_eq
    have h0 : row.incarnation.send.iss.val ≤ row.incarnation.send.max.val := hiss_le_max
    have h1 := congrArg UScalar.val hmax'
    change row'.incarnation.send.max.val = row'.incarnation.send.iss.val at h1
    have hmi : row.send.max = row.send.iss := by
      apply UScalar.eq_of_val_eq
      change row.incarnation.send.max.val = row.incarnation.send.iss.val
      omega
    have hdue0 : row.isn = .Due := by
      change row'.incarnation.isn = .Due at hdue'
      change row.incarnation.isn = .Due
      rw [← hcore.isn_eq]; exact hdue'
    have hop : row'.opened = row.opened := hcore.opened_eq
    rw [hop, hreopen_from_tw_sr hsr']
    exact hrr0.isn_due_passive hsr0 hmi hdue0
  case syn_sent_timeout => exact hsst
  case mss_pos => exact hmss_pos
  case fast_recover_lt_ru => exact hfast_recover_lt_ru
  case syn_recv_unheld =>
    intro hsr'
    -- Sending keeps the ECN hold.
    change row'.incarnation.ecn.timer_hold = false
    rw [hcore.ecn_hold_eq]
    exact hrr0.syn_recv_unheld (hst_synRecv hsr')
  case syn_timers_quiet => exact hsyn_timers
  case timer_resend_cursor => exact htimer_cursor
  case cwnd_floor => exact hcwnd_floor
  case first_syn_ack =>
    -- any segment sent answers the owed <SYN,ACK> (`owedStep`), and a <SYN,ACK> sent clears
    -- `first_syn_ack` (`Conn::sent`)
    intro four'
    refine ⟨fun st _ _ hm => ?_, fun ho => ?_⟩
    · have ntw' : row'.state ≠ .TimeWait := by
        rcases st with e | e | e <;> rw [e] <;> exact conn.State.noConfusion
      rw [hag2, hproto2] at hm
      exact absurd hm (TcpLayerTopRowSynUnacked.notMem_snoc_sent hrst
        (hrr0.synack_head (hfour_back four') (htw_back ntw')))
    · have hnot : ¬ ((pl.flags &&& arrive.ACK) ≠ 0#u8 ∧
          ((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) ≠ 0#u8) := by
        intro hc
        rw [ite_eq_left hc] at hfsa
        rw [hfsa] at ho
        cases ho
      rw [ite_eq_right hnot] at hfsa
      have hnsa : tx.seg.isSynAck = false := by
        cases h : tx.seg.isSynAck
        · rfl
        · exfalso
          apply hnot
          have hs : tx.seg.header.flags.syn = true ∧ tx.seg.header.flags.ack = true := by
            simpa [Segment.isSynAck] using h
          have hack_ne : ((pl.flags &&& arrive.ACK) != 0#u8) = pl.flags.val.testBit 4 :=
            testBit_and_mask_ne_zero pl.flags arrive.ACK 4 (by simp [arrive.ACK_eq])
          refine ⟨fun e => ?_, fun e => ?_⟩
          · have h1 : ((pl.flags &&& arrive.ACK) != 0#u8) = true := by
              rw [hack_ne, ← hack_bit]; exact hs.2
            rw [e] at h1; exact absurd h1 (by decide)
          · have h1 : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true := by
              rw [synMask_testBit, ← hsyn_bit]; exact hs.1
            rw [e] at h1; exact absurd h1 (by decide)
      obtain ⟨hns, hsyns⟩ := (hrr0.first_syn_ack (hfour_back four')).2 (hfsa.symm.trans ho)
      refine ⟨fun e => hns ?_, fun st hu => ?_⟩
      · -- sending moves the state only to FIN-WAIT-1 or LAST-ACK
        change row'.incarnation.state = .SynSent at e
        change row.incarnation.state = .SynSent
        rcases hcore.state_step with e1 | ⟨_, e1⟩ | ⟨_, e1⟩ | ⟨_, e1⟩
        · exact e1.symm.trans e
        all_goals (rw [e1] at e; cases e)
      · have hu0 : row.send.una = row.send.iss :=
          hcore.send_una_eq.symm.trans (hu.trans hcore.send_iss_eq)
        have st0 : SynUnackedState row.state := by
          rcases st with e | e | e
          · exact Or.inl (hst_synRecv e)
          · rcases (hfw1_keep (Or.inl e) hu).1 with h | h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
            · exact Or.inl h
          · rcases (hfw1_keep (Or.inr e) hu).1 with h | h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
            · exact Or.inl h
        rw [hproto2, TcpLayerTopTimersSendRfc.ourSyns_snoc_sent, List.any_append, hsyns st0 hu0]
        cases hs : tx.seg.isSyn <;> simp [hnsa]
  case closing_tw_early =>
    -- sending keeps the out-of-order runs, and enters neither CLOSING nor TIME-WAIT
    intro st'
    change row'.early.len = 0#usize
    rw [hcore.early_eq]
    refine hrr0.closing_tw_early ?_
    change row'.incarnation.state = .Closing ∨ row'.incarnation.state = .TimeWait at st'
    rcases hcore.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
    · rw [e] at st'; exact st'
    all_goals (rw [e] at st'; rcases st' with h | h <;> cases h)

end OwedCongSendRulesAndRowReads

#print axioms options_wire_facts
#print axioms outgoing_wire_facts
#print axioms write_wire_facts
#print axioms syn_sent_syns_after_emit
#print axioms cong_sync_preserved_after_emit
#print axioms rowReads_after_emit_of_core

end TcpLayerTopTimersRowEmitActive
