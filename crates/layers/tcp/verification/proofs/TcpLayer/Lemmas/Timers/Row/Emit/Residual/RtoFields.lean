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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs.End
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowSackCongAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Deadlines
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentAckStep
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentPostSpec
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Effect.Arrive.Constants

/-! # TcpLayerTopTimersRowEmitResidual: rtoAfter, lastSend, reopens, rto_sync and last_send_rto after the emit -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Part Fld Obs RowAgree Inc.appendOwn appendOwn_log appendOwn_entries
  appendOwn_proto NonOpenOf hostQuiet_kept)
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
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved emitChangedParts rowSendMore emitCallsEvs
  AuxTraceChainOk prepare_row_origin_spec emit_row_exec_spec emit_row_wire_spec)
open TcpLayerTopTimersRowEmitInputs (emit_open_local_addr emit_open_source_sel_of_no_wildcard
  emit_locAddr_of_consistent emit_isn_non_first_syn emit_isn_seated_at_clock
  reopenOkUntimed_snoc_sent_opened emitAuxNil emitBaseKeptObs sentCore_four_not_tw
  rowPathCong_after_emit rowSackCong_after_emit)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

section TouchedFields

/-- **100% unconditional `rtoAfter` preservation** across any `.sent` entry. -/
theorem rtoAfter_snoc_sent {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (x : Tx) (m : SendMore) :
    rtoAfter p a (tr ++ [.sent x m]) = rtoAfter p a tr := by
  unfold rtoAfter
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  unfold rtoStep
  dsimp only
  rw [TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent,
    TcpLayerTopTimersSendRfc.established_snoc_sent]
  cases established a (proj tr) <;> simp

/-- A silent active dial can emit only its head SYN. -/
theorem expiry_after_sent {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row next : conn.Conn B E} {inc : Inc Msg} {tx : Tx} {more : SendMore}
    {now : U64} {built : output.Built}
    (before : TcpLayerSynExpiry.Row row inc) (four : HasFourTuple row.state)
    (shape : ShapeOk (entries inc.log)) (phaseRead : phase inc.agreed inc.proto = rowPhase row)
    (unaIss : row.state = .SynSent → row.send.una = row.send.iss)
    (unheld : row.state = .SynSent → row.ecn.timer_hold = false)
    (flags : PlanFlagFacts row built.plan)
    (run : output.Conn.sent bR bM eR eM row built now = ok next)
    (floor : 1000 ≤ row.rtt.rto.val) (range : row.send.una.val ≤ row.send.max.val)
    (rto : (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto ≤ row.rtt.rto.val)
    (synBit : tx.seg.header.flags.syn = built.plan.flags.val.testBit 1)
    (clock : tx.t = now.val) :
    TcpLayerSynExpiry.Row next (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  have log : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log =
      entries inc.log ++ [.sent tx more] := appendOwn_entries _ _
  refine before.extend (fun closed => by simp [closed, HasFourTuple] at four)
    (fun listening => by simp [listening, HasFourTuple] at four)
    log rfl (TcpLayerSynExpiry.activeOpen_frame log rfl) fun silent past _ => ?_
  have state : row.incarnation.state = .SynSent :=
    TcpLayerTopRowsInvPlus.synSent_of_silent four shape phaseRead silent
  have bit := (flags.synSent_only state).2.2
  have head := (flags.syn_at_iss bit).1.trans (unaIss state).symm
  apply TcpLayerTopTimersBurstSent.sent_syn_deadline bR bM eR eM run floor head range (unheld state)
    (.inr (by rw [flags.syn_flags bit, state, arrive.SYN_eq, arrive.FIN_eq]; decide))
    (synBit.trans bit) clock (by rw [rtoAfter_snoc_sent]; exact rto) past

/-- Exact step equation for `lastSend` across appending `.sent x m`. -/
theorem lastSend_snoc_sent {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (x : Tx) (m : SendMore) (y : UInt32) :
    lastSend p a (tr ++ [.sent x m]) y =
      if streamSend a (proj tr) x.seg && occupies x.seg y then
        some (x.t, (rtoAfter p a tr).rto)
      else lastSend p a tr y := by
  unfold lastSend
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **100% unconditional `rto_sync` discharge** across `Layer.emit`. -/
theorem rto_sync_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {tx : Tx} {more : SendMore}
    (hrm0 : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hcore : SentCorePreserved row row') :
    Fld.holds deviceMtu lwB lwE l' nm row' (Inc.appendOwn inc [.entry (.sent tx more)]) .rto_sync := by
  dsimp only [Fld.holds, TcpLayerTopFrame.appendOwn_agreed]
  intro hft'
  have hft : HasFourTuple row.state := hcore.hasFourTuple_iff.mp hft'
  have hent : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log = entries inc.log ++ [.sent tx more] := by
    rw [appendOwn_entries]; rfl
  rw [hent]
  dsimp only [conn.Conn.rtt]
  rw [hcore.rtt_eq]
  exact TcpLayerRtoWhole.stored_kept (rtoAfter_snoc_sent _ _ _ _ _) (by simp [Entry.isRtt])
    (hrm0.rto_sync hft)

/-- **100% unconditional `ackedStreamOffset` preservation** across any `.sent` event. -/
theorem ackedStreamOffset_snoc_sent (a : Agreed) (p : List Event) (tx : Tx) :
    ackedStreamOffset a (p ++ [.sent tx]) = ackedStreamOffset a p := by
  unfold ackedStreamOffset
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  cases hi : (sndState a p).iss with
  | none => simp
  | some iss =>
    have huna : (sndStep a (sndState a p) (p, Event.sent tx)).una = (sndState a p).una := by
      unfold sndStep
      dsimp only
      split
      · rfl
      · rw [hi]
    rw [huna]
    have hlt_f : lt32 (sndState a p).una (sndState a p).una = false := by
      rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
      unfold Before.lt32
      simp
    simp [hlt_f]

/-- **100% unconditional `last_send_rto` discharge** across `Layer.emit`. -/
theorem last_send_rto_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {pl : output.Plan} {end1 : U64}
    {inc : Inc Msg} {tx : Tx} {more : SendMore}
    (hrm0 : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row pl row' end1)
    (hseq_le : pl.seq.val ≤ row.incarnation.send.max.val)
    (hseq_ge : row.incarnation.send.una.val ≤ pl.seq.val ∨ pl.seq.val + 1 = row.incarnation.send.una.val)
    (hiss_le_max : row.incarnation.send.iss.val ≤ row.incarnation.send.max.val)
    (huna_le_max : row.incarnation.send.una.val ≤ row.incarnation.send.max.val)
    (hmax_span : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826)
    (hend_span : end1.val - row.incarnation.send.una.val ≤ 1073741826)
    (hseq : tx.seg.header.seq = UInt32.ofNat pl.seq.val)
    (hdlen : tx.seg.data.length = pl.text.val)
    (hsyn_bit : tx.seg.header.flags.syn = pl.flags.val.testBit 1)
    (hfin_bit : tx.seg.header.flags.fin = pl.flags.val.testBit 0) :
    Fld.holds deviceMtu lwB lwE l' nm row' (Inc.appendOwn inc [.entry (.sent tx more)]) .last_send_rto := by
  dsimp only [Fld.holds, TcpLayerTopFrame.appendOwn_agreed]
  have hpr : (Inc.appendOwn inc [.entry (.sent tx more)]).proto = inc.proto ++ [.sent tx] := by
    rw [appendOwn_proto]; rfl
  have hent : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log = entries inc.log ++ [.sent tx more] := by
    rw [appendOwn_entries]; rfl
  rw [hpr, hent]
  intro hft' hest' y t0 r0 hout' hls'
  have hft : HasFourTuple row.state := hcore.hasFourTuple_iff.mp hft'
  rw [TcpLayerTopTimersSendRfc.established_snoc_sent] at hest'
  rw [lastSend_snoc_sent] at hls'
  rw [rtoAfter_snoc_sent]
  by_cases hso : (streamSend inc.agreed (proj (entries inc.log)) tx.seg && occupies tx.seg y) = true
  · rw [hso] at hls'
    simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hls'
    rw [← hls'.2]
  · have hsf : (streamSend inc.agreed (proj (entries inc.log)) tx.seg && occupies tx.seg y) = false :=
      Bool.eq_false_iff.mpr hso
    rw [hsf] at hls'
    simp only [Bool.false_eq_true, ↓reduceIte] at hls'
    have hout0 : outstanding (sndState inc.agreed inc.proto) y = true := by
      rw [TcpLayerTopTimersSendRfc.sndState_snoc_sent] at hout'
      unfold sndStep at hout'
      dsimp only at hout'
      split at hout'
      · exact hout'
      · rename_i hnrst
        have hnrst_f : tx.seg.header.flags.rst = false ∧ keepAliveForm (sndState inc.agreed inc.proto) tx.seg = false := by
          cases hr : tx.seg.header.flags.rst <;> cases hk : keepAliveForm (sndState inc.agreed inc.proto) tx.seg <;>
            simp [hr, hk] at hnrst ⊢
        have hsyn_lt : row.incarnation.send.iss.val < row.incarnation.send.max.val := by
          by_contra hge
          have heq : row.incarnation.send.max.val = row.incarnation.send.iss.val := by omega
          have hnil := (hrm0.unsent_syn_no_syns hft heq).1
          have hsf0 := (sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto hnil).2
          unfold established at hest'
          simp only [Bool.and_eq_true] at hest'
          rw [hsf0] at hest'; cases hest'.2
        have hsnd0 := hrm0.snd_sync hft hsyn_lt
        obtain ⟨hiss, huna0, hnxt0, _, _, _⟩ := hsnd0
        rw [hiss] at hout'
        dsimp only at hout'
        by_cases hlt_e : lt32 (sndState inc.agreed inc.proto).nxt
            (tx.seg.header.seq + UInt32.ofNat tx.seg.segLen) = true
        · rw [hlt_e] at hout'
          simp only [↓reduceIte] at hout'
          unfold outstanding at hout' ⊢
          rw [hiss]
          simp only [Option.isSome_some, Bool.true_and] at hout' ⊢
          by_cases hin0 : inRange32 (sndState inc.agreed inc.proto).una
              ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat y = true
          · exact hin0
          · exfalso
            have hseglen_eq : tx.seg.segLen = end1.val - pl.seq.val := by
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
            have hend_ge : pl.seq.val ≤ end1.val := by rw [hcur.end_val]; omega
            have hstream_t : streamSend inc.agreed inc.proto tx.seg = true := by
              unfold streamSend
              have hpos : 0 < tx.seg.segLen := by
                by_contra h0
                have hz : tx.seg.segLen = 0 := by omega
                rw [hz] at hlt_e
                have heq_e : tx.seg.header.seq + UInt32.ofNat 0 = UInt32.ofNat pl.seq.val := by
                  rw [hseq]; simp
                rw [heq_e, hnxt0, ← TcpProtoSpec.SerialEquivalence.lt32_eq] at hlt_e
                have hsub_ms : (UInt32.ofNat pl.seq.val - UInt32.ofNat row.incarnation.send.max.val).toNat =
                    if pl.seq.val = row.incarnation.send.max.val then 0
                    else 4294967296 - (row.incarnation.send.max.val - pl.seq.val) := by
                  rw [UInt32.toNat_sub]; simp only [UInt32.toNat_ofNat']
                  have hdiff_lt : row.incarnation.send.max.val - pl.seq.val ≤ 1073741827 := by omega
                  have hm_eq : row.incarnation.send.max.val % 4294967296 =
                      (pl.seq.val + (row.incarnation.send.max.val - pl.seq.val)) % 4294967296 := by
                    congr 1; omega
                  split <;> omega
                change decide (0 < (UInt32.ofNat pl.seq.val - UInt32.ofNat row.incarnation.send.max.val).toNat ∧
                  (UInt32.ofNat pl.seq.val - UInt32.ofNat row.incarnation.send.max.val).toNat < 2147483648) = true at hlt_e
                rw [hsub_ms] at hlt_e
                simp only [decide_eq_true_eq] at hlt_e
                split at hlt_e <;> omega
              simp [hnrst_f.1, hnrst_f.2, hpos]
            have hocc_t : occupies tx.seg y = true := by
              unfold occupies
              rw [← TcpProtoSpec.SerialEquivalence.inRange32_eq] at hout' hin0 ⊢
              unfold Before.inRange32 at hout' hin0 ⊢
              rw [huna0, hnxt0] at hin0
              rw [huna0] at hout'
              rw [hseq] at hout' ⊢
              have hdiff_m : (UInt32.ofNat row.incarnation.send.max.val - UInt32.ofNat row.incarnation.send.una.val).toNat =
                  row.incarnation.send.max.val - row.incarnation.send.una.val := by
                rw [UInt32.toNat_sub]; simp only [UInt32.toNat_ofNat']
                have : row.incarnation.send.max.val % 4294967296 =
                    (row.incarnation.send.una.val + (row.incarnation.send.max.val - row.incarnation.send.una.val)) % 4294967296 := by
                  congr 1; omega
                omega
              have he_eq : UInt32.ofNat pl.seq.val + UInt32.ofNat tx.seg.segLen = UInt32.ofNat end1.val := by
                rw [hseglen_eq, ← UInt32.ofNat_add]; congr 1; omega
              rw [he_eq] at hout'
              have hle_ue : row.incarnation.send.una.val ≤ end1.val := by
                by_contra hlt_eu
                have heq_e1 : end1.val = pl.seq.val := by omega
                have hlt_em : end1.val < row.incarnation.send.max.val := by omega
                rw [hseq, he_eq, hnxt0, ← TcpProtoSpec.SerialEquivalence.lt32_eq] at hlt_e
                have hsub_me : (UInt32.ofNat end1.val - UInt32.ofNat row.incarnation.send.max.val).toNat =
                    4294967296 - (row.incarnation.send.max.val - end1.val) := by
                  rw [UInt32.toNat_sub]; simp only [UInt32.toNat_ofNat']
                  have hm_eq : row.incarnation.send.max.val % 4294967296 =
                      (end1.val + (row.incarnation.send.max.val - end1.val)) % 4294967296 := by
                    congr 1; omega
                  omega
                change decide (0 < (UInt32.ofNat end1.val - UInt32.ofNat row.incarnation.send.max.val).toNat ∧
                  (UInt32.ofNat end1.val - UInt32.ofNat row.incarnation.send.max.val).toNat < 2147483648) = true at hlt_e
                rw [hsub_me] at hlt_e; simp only [decide_eq_true_eq] at hlt_e; omega
              have hdiff_e : (UInt32.ofNat end1.val - UInt32.ofNat row.incarnation.send.una.val).toNat =
                  end1.val - row.incarnation.send.una.val := by
                rw [UInt32.toNat_sub]; simp only [UInt32.toNat_ofNat']
                have : end1.val % 4294967296 =
                    (row.incarnation.send.una.val + (end1.val - row.incarnation.send.una.val)) % 4294967296 := by
                  congr 1; omega
                omega
              rw [hdiff_m] at hin0
              rw [hdiff_e] at hout'
              simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hout' hin0 ⊢
              dsimp only [conn.Conn.send] at hmax_span hend_span hseq_le hseq_ge hin0 hout' ⊢
              have hy_ge : row.incarnation.send.max.val - row.incarnation.send.una.val ≤
                  (y - UInt32.ofNat row.incarnation.send.una.val).toNat := by omega
              have hsub_y : (y - UInt32.ofNat pl.seq.val).toNat < end1.val - pl.seq.val := by
                have hpow32 : (2 ^ 32 : Nat) = 4294967296 := rfl
                have hy_lt : y.toNat < 4294967296 := y.toNat_lt
                have hu_lt : row.incarnation.send.una.val % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
                have hs_lt : pl.seq.val % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
                have hsub_u : (y - UInt32.ofNat row.incarnation.send.una.val).toNat =
                    if row.incarnation.send.una.val % 4294967296 ≤ y.toNat
                    then y.toNat - row.incarnation.send.una.val % 4294967296
                    else 4294967296 - row.incarnation.send.una.val % 4294967296 + y.toNat := by
                  rw [UInt32.toNat_sub]; simp only [UInt32.toNat_ofNat', hpow32]; split <;> omega
                have hsub_s : (y - UInt32.ofNat pl.seq.val).toNat =
                    if pl.seq.val % 4294967296 ≤ y.toNat
                    then y.toNat - pl.seq.val % 4294967296
                    else 4294967296 - pl.seq.val % 4294967296 + y.toNat := by
                  rw [UInt32.toNat_sub]; simp only [UInt32.toNat_ofNat', hpow32]; split <;> omega
                rw [hsub_s]; rw [hsub_u] at hy_ge hout'
                rcases hseq_ge with hge_s | hka_s
                · have hps_mod : pl.seq.val % 4294967296 =
                      if row.incarnation.send.una.val % 4294967296 + (pl.seq.val - row.incarnation.send.una.val) < 4294967296
                      then row.incarnation.send.una.val % 4294967296 + (pl.seq.val - row.incarnation.send.una.val)
                      else row.incarnation.send.una.val % 4294967296 + (pl.seq.val - row.incarnation.send.una.val) - 4294967296 := by
                    have h1 : pl.seq.val % 4294967296 =
                        (row.incarnation.send.una.val % 4294967296 + (pl.seq.val - row.incarnation.send.una.val)) % 4294967296 := by
                      rw [Nat.mod_add_mod]; congr 1; omega
                    rw [h1]; split <;> omega
                  rw [hps_mod]
                  split_ifs at hy_ge hout' ⊢ <;> omega
                · have hu_mod : row.incarnation.send.una.val % 4294967296 =
                      if pl.seq.val % 4294967296 + 1 < 4294967296
                      then pl.seq.val % 4294967296 + 1 else 0 := by
                    have h1 : row.incarnation.send.una.val % 4294967296 =
                        (pl.seq.val % 4294967296 + 1) % 4294967296 := by
                      rw [Nat.mod_add_mod]; congr 1; omega
                    rw [h1]; split <;> omega
                  rw [hu_mod] at hy_ge hout'
                  split_ifs at hy_ge hout' ⊢ <;> omega
              rw [hseglen_eq]
              exact hsub_y
            have : (streamSend inc.agreed (proj (entries inc.log)) tx.seg && occupies tx.seg y) = true := by
              rw [show proj (entries inc.log) = inc.proto from rfl]; simp [hstream_t, hocc_t]
            rw [this] at hsf; cases hsf
        · have hlf : lt32 (sndState inc.agreed inc.proto).nxt
              (tx.seg.header.seq + UInt32.ofNat tx.seg.segLen) = false := Bool.eq_false_iff.mpr hlt_e
          rw [hlf] at hout'
          unfold outstanding at hout' ⊢
          rw [hiss]; simpa using hout'
    exact hrm0.last_send_rto hft hest' y t0 r0 hout0 hls'

end TouchedFields

#print axioms rtoAfter_snoc_sent

#print axioms lastSend_snoc_sent

#print axioms ackedStreamOffset_snoc_sent


#print axioms rto_sync_after_emit

#print axioms last_send_rto_after_emit

end TcpLayerTopTimersRowEmitResidual
