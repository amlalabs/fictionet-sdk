import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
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
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Frame.Events
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.Conn.Rst.Host
import TcpLayer.Lemmas.Handshake.Conn.Rst.Step.AckDeadlinesSnocRst
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs.End
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Rfc.ValidTraceUntimedSnocReplyRst
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Rx
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Trace.ConnRstAfter
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Row
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Spec.ReducedThisWindowSnocNp
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Send.Rfc

/-! # Phase 1 (`Handshake`), SYN-SENT arrival: the row still matches its log after a bad ACK

RFC 9293 §3.10.7.3, SYN-SENT, first check: "If the ACK bit is set, If SEG.ACK =<
ISS or SEG.ACK > SND.NXT, send a reset (unless the RST bit is set, if so drop
the segment and return) <SEQ=SEG.ACK><CTL=RST> and discard the segment." The
Rust (`arrive.Conn.arrive_syn_sent`) leaves the row as it was except
`owes := true` (`TcpLayerTopHandshakeConnRstSlots.rowMatchesInc_owes` carries the match over that); the host
queues the reset. The log gains `CallsEv.connRstOwe`: `.received x m` with
`.replyRst`, then `.sent tx more` for the reset `tx = replyRstTx ...`.

`rowMatchesInc_snoc_synSent_connRst`: `RowMatchesInc` holds for the
row against the extended incarnation (`rstInc`), given
`NoPendingEndpointObligations` of the extended log (`connRst_hostReads` gives
it). It is the `hmatch'` premise of
`TcpLayerTopHandshakeConnRstStep.connRst_step_rel` for a SYN-SENT row.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopHandshakePreEstRxTrace
open TcpLayerTopHandshakeSynSentDropSpec
open TcpLayerTopHandshakeSynSentDropRow (peerSyn_none_of_synSent tsState_none_of_peerSyn_none
  receiveState_none_of_untaken)
open TcpLayerTopHandshakeSynRecvRstObs (QuietRst quietRst_replyRst quietRst_rstTx)
open TcpLayerTopHandshakeSynRecvRstRfc (replyRstTx rstTx)
open TcpLayerTopHandshakeConnRstStep (rstInc)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentConnRstRow

open TcpLayerTopHandshakeUserTrace (getElem?_snoc_lt take_snoc_le prefixes_snoc)

/-! ## A received segment that is not processed -/

section
variable {M : Type} {x : Rx} (hne : x.d.action ≠ .process)
include hne

theorem stalledSince_snoc_np (a : Agreed) (tr : List (Entry M)) (m : RecvMore) (y : UInt32)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    stalledSince a (tr ++ [.received x m]) y = stalledSince a tr y := by
  unfold stalledSince
  simp only [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil, proj_snoc_rx,
    sndState_snoc_np hne, hout, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false,
    beq_process_false hne, Bool.and_false, Bool.false_and, Bool.or_false]

end

/-! ## A sent reset -/

/-- A sent segment leaves the peer's FIN as it was. -/
theorem peerFinSeq_snoc_sent (a : Agreed) (p : List Event) (tx : Tx) :
    peerFinSeq a (p ++ [.sent tx]) = peerFinSeq a p := by
  unfold peerFinSeq
  rw [TcpLayerTopTimersSendRfc.receiveState_snoc_sent]
  cases receiveState a p <;> rfl

theorem state_flags_snoc_quiet (a : Agreed) (p : List Event) (tx : Tx) (hq : QuietRst tx) :
    timeWait a (p ++ [.sent tx]) = timeWait a p ∧
    closing a (p ++ [.sent tx]) = closing a p ∧
    lastAck a (p ++ [.sent tx]) = lastAck a p ∧
    ourFinAcked a (p ++ [.sent tx]) = ourFinAcked a p := by
  have h1 := TcpLayerTopHandshakeSynRecvRstObs.activeClose_snoc_quiet a p tx hq
  have h2 := TcpLayerTopHandshakeSynRecvRstObs.ourFinAcked_snoc_quiet a p tx hq
  have h3 := peerFinSeq_snoc_sent a p tx
  have h4 := TcpLayerTopHandshakeSynRecvRstObs.ourFinSeq_snoc_quiet p tx hq
  refine ⟨?_, ?_, ?_, h2⟩
  · unfold timeWait; rw [h1, h2, h3]
  · unfold closing; rw [h1, h2, h3]
  · unfold lastAck; rw [h1, h3, h4]

/-! ## The row after the bad ACK and its reset -/

/-- The SYN-SENT row against its log after an arrival answered by the reset
`rstTx` (either form). -/
theorem rowMatchesInc_snoc_synSent_connRst_rstTx {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm t : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {net : Network} {stamp : Option UInt32} {hold : UInt32 → Bool}
    {more : SendMore}
    (hss : row.state = .SynSent)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hact : x.d.action = .replyRst)
    (hce : x.d.ceHonored = false)
    (hb : TcpLayerTopFrame.RowBounds row)
    (hno' : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries (rstInc inc x m (rstTx net x.seg t stamp hold) more).log) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt)) :
    RowMatchesInc deviceMtu lwB lwE
      (l ++ [.connRstOwe t nm inc.pair x m (rstTx net x.seg t stamp hold) more]) nm
      row
      (rstInc inc x m (rstTx net x.seg t stamp hold) more) := by
  set tx := rstTx net x.seg t stamp hold with htx_def
  have hq : QuietRst tx := quietRst_rstTx net x.seg t stamp hold
  have hne : x.d.action ≠ .process := by rw [hact]; decide
  have hps : peerSyn inc.proto = none := peerSyn_none_of_synSent hss hm
  have hest : established inc.agreed inc.proto = false := by
    unfold established; simp [hps]
  have hnc : crossingSynAck inc.proto x = false := crossingSynAck_false_of_peerSyn_none hps x
  have hinc2 : rstInc inc x m tx more = ({ inc with own := (inc.own ++ [.entry (.received x m)]) ++ [.entry (.sent tx more)] } : Inc Msg) := rfl
  rw [hinc2] at hno' ⊢
  have hent : entries ({ inc with own := (inc.own ++ [.entry (.received x m)]) ++ [.entry (.sent tx more)] } : Inc Msg).log = ((entries inc.log) ++ [Entry.received x m]) ++ [.sent tx more] := by
    show entries (inc.carried ++ ((inc.own ++ [.entry (.received x m)]) ++ [.entry (.sent tx more)])) =
      (entries (inc.carried ++ inc.own) ++ [Entry.received x m]) ++ [.sent tx more]
    rw [← List.append_assoc, ← List.append_assoc, TcpLayerTopDataRfc.entries_snoc_entry,
      TcpLayerTopDataRfc.entries_snoc_entry]
  have hlog : ({ inc with own := (inc.own ++ [.entry (.received x m)]) ++ [.entry (.sent tx more)] } : Inc Msg).log = (inc.log ++ [.entry (.received x m)]) ++ [.entry (.sent tx more)] := by
    show inc.carried ++ ((inc.own ++ [.entry (.received x m)]) ++ [.entry (.sent tx more)]) =
      ((inc.carried ++ inc.own) ++ [.entry (.received x m)]) ++ [.entry (.sent tx more)]
    simp only [List.append_assoc]
  have hproto : ({ inc with own := (inc.own ++ [.entry (.received x m)]) ++ [.entry (.sent tx more)] } : Inc Msg).proto = (inc.proto ++ [.received x]) ++ [.sent tx] := by
    show proj (entries ({ inc with own := (inc.own ++ [.entry (.received x m)]) ++ [.entry (.sent tx more)] } : Inc Msg).log) = _
    rw [hent, TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent, proj_snoc_rx]
    rfl
  have hft : HasFourTuple row.state := by rw [hss]; trivial
  have hnot : ∀ {P : Prop}, row.state ≠ .SynSent → P := fun h => absurd hss h
  have hafter : owedReplies inc.agreed ((inc.proto ++ [.received x]) ++ [.sent tx]) =
        owedReplies inc.agreed inc.proto ∧
      ended ((inc.proto ++ [.received x]) ++ [.sent tx]) = false ∧
      awaitingRstClose ((inc.proto ++ [.received x]) ++ [.sent tx]) = false ∧
      pendingAbort inc.agreed ((inc.proto ++ [.received x]) ++ [.sent tx]) = false ∧
      sndState inc.agreed ((inc.proto ++ [.received x]) ++ [.sent tx]) =
        sndState inc.agreed (inc.proto ++ [.received x]) :=
    TcpLayerTopHandshakeSynRecvRstTrace.connRst_after_rstTx net inc.agreed inc.proto x t stamp
      hold (owedReplies inc.agreed inc.proto) rfl hm.no_owed_rst hact hm.not_ended
  -- The protocol-log observers after both events.
  have hsnd : sndState inc.agreed ((inc.proto ++ [.received x]) ++ [.sent tx]) =
      sndState inc.agreed inc.proto := by
    rw [TcpLayerTopHandshakeSynRecvRstObs.sndState_snoc_quiet _ _ _ hq, sndState_snoc_np hne]
  have hfl1 := state_flags_snoc_np hne inc.agreed inc.proto
  have hfl2 := state_flags_snoc_quiet inc.agreed (inc.proto ++ [.received x]) tx hq
  have hpsyn : peerSyn ((inc.proto ++ [.received x]) ++ [.sent tx]) = peerSyn inc.proto := by
    rw [TcpLayerTopInv.peerSyn_snoc_nonRx_keep _ _ (fun _ h => by cases h),
      TcpLayerTopInv.peerSyn_snoc_rx_keep _ _ (Or.inr (by rw [hact]; intro he; cases he))]
  have hosyn : ourSyns ((inc.proto ++ [.received x]) ++ [.sent tx]) = ourSyns inc.proto := by
    rw [TcpLayerTopHandshakeSynRecvRstObs.ourSyns_snoc_quiet _ _ hq, ourSyns_snoc_rx]
  have hphase : phase inc.agreed ((inc.proto ++ [.received x]) ++ [.sent tx]) =
      phase inc.agreed inc.proto := by
    rw [TcpLayerTopHandshakeSynRecvRstObs.phase_snoc_quiet _ _ _ hq, phase_snoc_np hne]
  have hbs : ∀ t0, bytesSent ((inc.proto ++ [.received x]) ++ [.sent tx]) t0 = bytesSent inc.proto t0 :=
    fun t0 => by
      rw [TcpLayerTopHandshakeSynRecvRstObs.bytesSent_snoc_quiet _ _ hq, bytesSent_snoc_rx]
  have hprocf : (rxs ((inc.proto ++ [.received x]) ++ [.sent tx])).filter
        (fun r => r.d.action == .process) =
      (rxs inc.proto).filter (fun r => r.d.action == .process) := by
    rw [TcpLayerTopTimersSendRfc.rxs_snoc_sent, rxs_snoc_rx, List.filter_append]
    simp [beq_process_false hne]
  have hts_none : tsState inc.agreed ((inc.proto ++ [.received x]) ++ [.sent tx]) = none :=
    tsState_none_of_peerSyn_none inc.agreed _
      (by rw [TcpLayerTopTimersSendRfc.peerSyn_snoc_sent, peerSyn_snoc_np hne]; exact hps)
  have hest2 : established inc.agreed ((inc.proto ++ [.received x]) ++ [.sent tx]) = false := by
    rw [TcpLayerTopHandshakeSynRecvRstObs.established_snoc_quiet _ _ _ hq, established_snoc_np hne]
    exact hest
  -- The endpoint-log observers after both events.
  have hnar1 : awaitingRstClose (proj ((entries inc.log) ++ [Entry.received x m])) = false := by
    rw [proj_snoc_rx]
    exact TcpLayerTopHandshakeSynRecvRstRx.awaitingRstClose_snoc_replyRst_rx _ _ hact
  have hset1 := TcpLayerTopHandshakeSynRecvRstRx.settings_observers_snoc_replyRst tcpEndpointConfig
    (entries inc.log) x m hact
  have hset2 := TcpLayerTopHandshakeSynRecvRstObsEnd.settings_observers_snoc_quiet
    ((entries inc.log) ++ [Entry.received x m]) tx more hq tcpEndpointConfig hnar1
  have hstr2 := TcpLayerTopHandshakeSynRecvRstObsEnd.stream_calls_snoc_quiet inc.agreed
    ((entries inc.log) ++ [Entry.received x m]) tx more hq
  have hcong2 := TcpLayerTopHandshakeSynRecvRstObsEnd.cong_observers_snoc_quiet inc.agreed
    ((entries inc.log) ++ [Entry.received x m]) tx more hq
  have hecn1 := ecn_snoc_np hne hnc inc.agreed
  have hecn2 := TcpLayerTopHandshakeSynRecvRstObs.ecn_observers_snoc_quiet inc.agreed
    (inc.proto ++ [.received x]) tx hq
  have hsnd1 : sndState inc.agreed (proj ((entries inc.log) ++ [Entry.received x m])) = sndState inc.agreed inc.proto := by
    rw [proj_snoc_rx, sndState_snoc_np hne]; rfl
  have hrto2 := TcpLayerTopHandshakeSynRecvRstObsEnd.retrans_rto_snoc_quiet inc.agreed
    ((entries inc.log) ++ [Entry.received x m]) tx more hq tcpEndpointConfig.rto
  have hlen2 : (((entries inc.log) ++ [Entry.received x m]) ++ [Entry.sent tx more]).length = (entries inc.log).length + 2 := by simp
  -- Positions of the endpoint log past `(entries inc.log)` hold the arrival and the reset.
  have hget_old : ∀ {i : Nat}, i < (entries inc.log).length →
      (((entries inc.log) ++ [Entry.received x m]) ++ [Entry.sent tx more])[i]? = (entries inc.log)[i]? := fun hi => by
    rw [getElem?_snoc_lt (by simp; omega), getElem?_snoc_lt hi]
  have htake_old : ∀ {i : Nat}, i ≤ (entries inc.log).length →
      (((entries inc.log) ++ [Entry.received x m]) ++ [Entry.sent tx more]).take i = (entries inc.log).take i := fun hi => by
    rw [take_snoc_le _ _ (by simp; omega), take_snoc_le _ _ hi]
  have hget_rx : (((entries inc.log) ++ [Entry.received x m]) ++ [Entry.sent tx more])[(entries inc.log).length]? =
      some (.received x m) := by
    rw [getElem?_snoc_lt (by simp)]; simp
  have hget_tx : (((entries inc.log) ++ [Entry.received x m]) ++ [Entry.sent tx more])[(entries inc.log).length + 1]? =
      some (.sent tx more) := by
    simp
  have hrs : receiveState inc.agreed inc.proto = none :=
    receiveState_none_of_untaken inc.agreed inc.proto ((hm.unacked_rx_le hft).1 hss)
  have hrx : TcpLayerTopFrame.RxQuiet inc.agreed inc.proto x :=
    ⟨Or.inr (Or.inr hact), (fun rs h => by rw [hrs] at h; cases h),
      (fun rs h => by rw [hrs] at h; cases h), hnc⟩
  have hnarRx : awaitingRstClose (inc.proto ++ [.received x]) = false :=
    TcpLayerTopHandshakeSynRecvRstRx.awaitingRstClose_snoc_replyRst_rx _ _ hact
  have htxq : TcpLayerTopFrame.TxQuiet inc.agreed (inc.proto ++ [.received x]) tx :=
    ⟨hq, (fun q h => by
      rw [TcpLayerTopDataArriveRfcCore.receiveState_snoc_nonProcess_none _ _ x hne hrs] at h; cases h),
      hnarRx, hafter.2.2.2.1⟩
  have hev : ∀ h0 ∈ toHostLog [(CallsEv.connRstOwe t nm inc.pair x m tx more : CallsEv Msg)],
      TcpLayerTopFrame.NonOpenOf nm h0 := by
    intro h0 hh0
    rw [TcpLayerTopHandshakeConnRstHost.toHostLog_connRst, List.mem_cons, List.mem_singleton] at hh0
    rcases hh0 with rfl | rfl <;> exact ⟨_, rfl, rfl⟩
  have hk := TcpLayerTopFrame.rxTx_kept (deviceMtu := deviceMtu) (nm := nm) (l := l) (mx := m) (mt := more) hrx htxq hev
  have hE : ({ inc with own := (inc.own ++ [.entry (.received x m)]) ++ [.entry (.sent tx more)] } : Inc Msg) =
      TcpLayerTopFrame.Inc.appendOwn inc [.entry (.received x m), .entry (.sent tx more)] := by
    simp [TcpLayerTopFrame.Inc.appendOwn, List.append_assoc]
  rw [hE]
  refine TcpLayerTopFrame.rowMatchesInc_frame hm (fun _ => hb) [] (fun p _ => TcpLayerTopFrame.Part.same_refl p row)
    _ hk ?_
  frame_rest
  case no_owed_rst =>
    rw [← hE]
    exact fun o h => by
        apply hm.no_owed_rst o
        rw [hproto, hafter.1] at h
        exact h
  case no_pending_obl =>
    rw [← hE]
    exact_flag hno'
  case listen_sync =>
    rw [← hE]
    exact fun h => absurd (show row.state = .Listen from h) (by rw [hss]; intro h0; cases h0)
  case syn_recv_listen_carried =>
    rw [← hE]
    exact fun h =>
        absurd (show row.state = .SynReceived from h) (by rw [hss]; intro h0; cases h0)
  case ts_sync =>
    rw [← hE]
    exact fun h hon => by
        obtain ⟨-, t2, t3, t4, t5, t6, -⟩ := hm.ts_sync h hon
        refine ⟨fun hn => absurd hss hn, t2, t3, ?_, ?_, ?_, ?_⟩
        · intro t0; simp only [hproto, hbs]; exact t4 t0
        · simp only [hproto, hbs]; exact t5
        · intro t0 ht0; simp only [hproto, hbs]; exact t6 t0 ht0
        · intro tc htc; rw [hproto, hts_none] at htc; cases htc
  case cong_sync =>
    rw [← hE]
    exact fun _ he => by
        rw [hproto, hest2] at he; exact absurd he (by decide)
  case cubic_sync =>
    rw [← hE]
    exact fun four _ active => by
        have prior := (hm.cubic_sync four (by rw [hss]; intro impossible; cases impossible) active).1
        rw [hest] at prior
        cases prior
  case ecn_sync =>
    rw [← hE]
    exact fun h => by
        obtain ⟨e1, e2, e3, e4, e5, e6, e7, e9, e10⟩ := hm.ecn_sync h
        rw [hproto, hent, hecn2.1, hecn2.2.1, hecn2.2.2.1, hecn2.2.2.2.1, hecn2.2.2.2.2,
          hecn1.1, hecn1.2.2.2, eceOn_snoc_rx hce hne,
          hcong2.2.2.2.2.2, reducedThisWindow_snoc_np hne, TcpLayerTopTimersSendRfc.peerSyn_snoc_sent,
          peerSyn_snoc_np hne]
        refine ⟨e1, fun may => e2 (hecn1.2.1 may), fun must => e3 (hecn1.2.2.1 must), e4, e5, e6, e7, fun htw i y m' hi hproc hece hmay hred c hc hcw hno => ?_,
          TcpLayerTopInv.reductionWindow_keep e10
            ((TcpLayerTopHandshakeSynRecvRstObsEnd.lastReductionOffset_snoc_quiet _ _ _ _ hq).trans (TcpLayerTopInv.lro_snoc_received _ _ _ _))
            ((TcpLayerTopHandshakeSynRecvRstObsEnd.stream_calls_snoc_quiet inc.agreed _ tx more hq).2.2.1.trans
              (TcpLayerTopInv.sentNew_snoc_rx_kept _ _ _ _))
            ((TcpLayerTopHandshakeSynRecvRstObs.ackedStreamOffset_snoc_quiet _ _ tx hq).trans
              (ackedStreamOffset_snoc_np hne _ _))
            rfl rfl rfl rfl id rfl⟩
        have hil : i < (entries inc.log).length := by
          rcases Nat.lt_or_ge i (entries inc.log).length with hlt | hge
          · exact hlt
          · exfalso
            have hlen : i < (((entries inc.log) ++ [Entry.received x m]) ++ [Entry.sent tx more]).length :=
              (List.getElem?_eq_some_iff.mp hi).1
            rw [hlen2] at hlen
            rcases Nat.lt_or_ge i ((entries inc.log).length + 1) with h1 | h1
            · have hieq : i = (entries inc.log).length := by omega
              subst hieq
              rw [hget_rx] at hi
              simp only [Option.some.injEq, Entry.received.injEq] at hi
              obtain ⟨rfl, -⟩ := hi
              exact hne hproc
            · have hieq : i = (entries inc.log).length + 1 := by omega
              subst hieq
              rw [hget_tx] at hi; cases hi
        rw [hget_old hil] at hi
        rw [htake_old (Nat.le_of_lt hil)] at hmay hred hc
        rw [TcpLayerTopHandshakeReclaim.rtoAtReaction_snoc_nonReaction _ _ _ _ rfl (by simp; omega),
          TcpLayerTopHandshakeReclaim.rtoAtReaction_snoc_nonReaction _ _ _ _ rfl hil]
        refine e9 htw i y m' hi hproc hece hmay hred c hc hcw fun j hij hjl e' he' => ?_
        exact hno j hij (by rw [hlen2]; omega) e' (by rw [hget_old hjl]; exact he')
  case owed_sync =>
    rw [← hE]
    exact fun h r hr => by
        rw [hproto, hafter.1] at hr; exact hm.owed_sync h r hr
  case ack_allowance_sync =>
    rw [← hE]
    exact fun _ h => hnot h
  case ack_owed_read =>
    rw [← hE]
    exact fun _ h => hnot h
  case invalid_ack_sync =>
    rw [← hE]
    exact fun h rb k => by
      rw [hproto, invalidAckAt_snoc_nonReceived _ _ _ _ (by intro _ h0; cases h0),
        invalidAckAt_snoc_agreed_of_peerSyn_none _ inc.agreed _ _ _ hps]
      exact hm.invalid_ack_sync h rb k

theorem rowMatchesInc_snoc_synSent_connRst {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm t : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {net : Network} {stamp : Option UInt32} {hold : UInt32 → Bool}
    {more : SendMore}
    (hss : row.state = .SynSent)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hact : x.d.action = .replyRst)
    (hack : x.seg.header.flags.ack = true)
    (hce : x.d.ceHonored = false)
    (hb : TcpLayerTopFrame.RowBounds row)
    (hno' : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries (rstInc inc x m (replyRstTx net x.seg t stamp hold) more).log) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt)) :
    RowMatchesInc deviceMtu lwB lwE
      (l ++ [.connRstOwe t nm inc.pair x m (replyRstTx net x.seg t stamp hold) more]) nm
      row
      (rstInc inc x m (replyRstTx net x.seg t stamp hold) more) := by
  rw [← TcpLayerTopHandshakeSynRecvRstRfc.rstTx_of_ack net x.seg t stamp hold hack] at hno' ⊢
  exact rowMatchesInc_snoc_synSent_connRst_rstTx lwB lwE hss hm hact hce hb hno'

#print axioms rowMatchesInc_snoc_synSent_connRst

end TcpLayerTopHandshakeSynSentConnRstRow
