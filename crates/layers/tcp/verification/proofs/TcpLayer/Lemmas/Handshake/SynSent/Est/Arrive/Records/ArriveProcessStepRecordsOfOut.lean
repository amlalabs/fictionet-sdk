import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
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
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Handshake.SynSent.Est.Arrive
import TcpLayer.Lemmas.Row.IdleProbeFar
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.RetransOriginSyncSame
import TcpLayer.Lemmas.Row.Recovery.Retx
import TcpLayer.Lemmas.Row.Recovery.Round
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.Sack.First
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.RowsInvPlus.Proc
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopDataGeneralProcRow
open TcpLayerTopHandshakeSynSentAgreedBase
open TcpLayerArrive (ok_inj)
open TcpLayerAcceptable (lift_seq_spec ok_of_spec)
open TcpLayerTopHandshakeEstRxTrace (estBurst estTail)
open TcpLayerTopHandshakeSynSentEstKept (synAckInc)
open TcpLayerTopHandshakeSynSentEstFacts (SynAckRowFacts)
open TcpLayerTopHandshakeSynSentEstFields (synAckSpecAgreed SynSentSnd)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstArriveRecords

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopDataHostBurst TcpLayerTopDataGeneralProcEvs TcpLayerTopDataRelOnTime

/-! # SYN-SENT `<SYN,ACK>` to ESTABLISHED: the bare arrival, with its records

RFC 9293 section 3.10.7.3, SYN-SENT: a `<SYN,ACK>` whose ACK is acceptable
(first check), without RST (second check), with SYN (fourth check) and no
URG, text or FIN, on a quiet SYN-SENT row whose SYN was sent, moves the row to
ESTABLISHED with no reply (`TcpLayerTopHandshakeSynSentEstArrive` has the
native run and the named inputs).

* `arrive_synSent_synAck_bare_records_of`: the arrival at a named witness
  `cs` (`ArriveOblRecords`). Its front is
  `arrive_selected_of_general_step_unicast_records`; then
  `take_general_synSent_synAck_bare`, `synAck_ten` and
  `synAck_bare_run_rowMatchesInc` give the new row's match, `synAck_trace`,
  `synAck_procRowOk` and `synAck_procOut` the row-level half,
  `rowRecords_synAck` the new row's records, and
  `arrive_process_step_records_of_out` the host step with its records step.
* `arrive_synSent_synAck_bare_of` (`ArriveObl`) and
  `arrive_synSent_synAck_bare_plus_of` (`ArriveOblPlus`), at the carried
  relation's witness with its records (`arriveObl_of_records_at`,
  `arriveOblPlus_of_records_at`), are that one path;
  `arrive_synSent_synAck_bare` names its inputs.
-/

variable {M Bf Rn Rw Ow : Type}

/-- **The records across text taken.** An ESTABLISHED row's records against a log carry
to the row after `arrive_text` / `arrive_fin` took the peer's text (and FIN), which
stays ESTABLISHED or moves to CLOSE-WAIT and changes only the receive side, the
receive buffer, the ACK owed and the timers: every clause reads fields the text
leaves, except the FIN's delayed ACK (`finAck`); the SYN-SENT, SYN-RECEIVED and
TIME-WAIT clauses do not apply. -/
theorem rowRecords_of_text_taken {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : TcpLayerTopRowsInvPlus.RowRecords deviceMtu lwE row inc)
    (est : row.state = .Established)
    (st' : row'.state = .Established ∨ row'.state = .CloseWait)
    (send : row'.send = row.send) (congestion : row'.congestion = row.congestion)
    (retrans : row'.retrans = row.retrans) (sendCold : row'.send_cold = row.send_cold)
    (agreed : row'.agreed = row.agreed) (ends : row'.ends = row.ends)
    (ka : row'.keep_alive_ms = row.keep_alive_ms)
    (probes : row'.probes_unanswered = row.probes_unanswered)
    (ecn : row'.ecn = row.ecn) (now : row'.now = row.now)
    (challenge : row'.challenge = row.challenge)
    (answered : row'.probe_answered = row.probe_answered)
    (karn : row'.karn = row.karn) (rtt : row'.rtt = row.rtt)
    (lastSend : row'.incarnation.last_send = row.incarnation.last_send)
    (sacked : row'.sacked = row.sacked)
    (finAck : TcpLayerTopRowReads.FinAckOwed row')
    (_isn : row'.isn = row.isn) (retransmit : row'.timers.retransmit = row.timers.retransmit)
    (finTaken : row'.state = .CloseWait → row'.recv.fin = true)
    (notTimeout : row.congestion.recovery ≠ .Timeout)
    (resend : row'.incarnation.resend = row.incarnation.resend) (flight : row'.flight = row.flight)
    (limBit : (row.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0 →
      (row'.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0)
    (settings : row'.settings.reports = row.settings.reports := by rr_keep)
    (iwBit : (row'.cold_mask.val &&& conn.COLD_IW.val) = (row.cold_mask.val &&& conn.COLD_IW.val))
    (sendBuf : row'.send_buffer = row.send_buffer) :
    TcpLayerTopRowsInvPlus.RowRecords deviceMtu lwE row' inc := by
  obtain ⟨rec, rd, path, sack⟩ := h
  have four : HasFourTuple row.state := by rw [est]; trivial
  have notSS0 : row.state ≠ .SynSent := by rw [est]; intro e; cases e
  have notSS : row'.state ≠ .SynSent := by
    rcases st' with e | e <;> rw [e] <;> intro e' <;> cases e'
  refine ⟨?_, ?_, ?_, ?_⟩
  have ntw : row'.state ≠ .TimeWait → row.state ≠ .TimeWait := fun _ => by
    rw [est]; intro e; cases e
  · exact rec.append_quiet
      (answered := TcpEffect.resendAnswered_frame answered send)
      (timerStart := fun o => o.of_same (fun f => ⟨four, ntw f.2⟩) (by rw [send]) (by rw [send])
        (by rw [retrans]) (by rw [retrans]) retransmit (by rw [rtt]))
      (holdStart := fun o => o.of_same (fun f => ⟨four, ntw f.2⟩) (by rw [send]) (by rw [send])
        (by rw [retrans]) retransmit ⟨by rw [ecn], by rw [ecn]⟩ (by rw [rtt]))
      (iwRow := fun h => TcpLayerTopRowIwCount.IwCount.of_same h (fun _ => four)
        (by rw [send]) (by rw [send]) (by rw [send]) (by rw [send]) (by rw [sendBuf]) iwBit
        (by rw [sendCold]) (by rw [congestion]) (by rw [congestion]) (by rw [congestion])
        (TcpLayerTopRowIwCount.IwLogKept.rfl _) ntw)
      (ltRow := fun h => TcpLayerTopRowIwCount.LtCredit.of_same h (fun _ => four)
        (by rw [sendCold]) (TcpLayerTopRowIwCount.LtLogKept.rfl _) ntw)
      (advisedKept := fun _ a s => ⟨by rw [retrans] at a; exact a, by rw [settings] at s; exact s⟩)
      (window := by rw [send]) (probeSince := by rw [retrans]) (may := (·.of_same send flight))
      (es := []) (inc' := inc) (fun _ => four) (by rw [send]) (by rw [send])
      (by rw [send]) (by rw [send]) (by rw [congestion]) (by rw [sendCold]) (by rw [retrans]) (fun _ => by rw [retrans])
      (by rw [retrans]) rfl (List.append_nil _).symm (fun _ hm => nomatch hm)
      (fun st => absurd st notSS) (by rw [congestion])
      (fun ku => TcpLayerTopRowRecovery.karnUnsampled_frame ku (fun _ => four)
        (by rw [agreed]) (fun act => by rw [karn]; exact ⟨act, rfl⟩) (Nat.le_of_eq (by rw [send]))
        (Nat.le_of_eq (by rw [send])) rfl (List.append_nil _).symm (fun _ h => nomatch h))
      (fun re _ => by rw [rtt]; exact re four)
      (fun ls _ t0 ht => by rw [lastSend]; exact ls four t0 ht)
      (fun old =>
        have hfh : row'.retrans.first_handoff = row.retrans.first_handoff := by rw [retrans]
        { unheld_deferred := fun _ _ _ h4 h5 h6 => by
            rw [hfh]; rw [send] at h4; rw [retransmit] at h5; rw [ecn] at h6
            exact old.unheld_deferred (by rw [est]; intro e; cases e) (by rw [est]; intro e; cases e)
              (by rw [est]; intro e; cases e) h4 h5 h6
          flight_no_handoff := fun hfl => by
            rw [send] at hfl; rw [hfh]; exact old.flight_no_handoff hfl
          non_live_no_handoff := fun hnl => by
            exfalso
            rcases st' with e | e <;> rcases hnl with h | h | h <;> rw [e] at h <;> cases h
          fin_acked_no_handoff := fun hfw => by
            exfalso
            rcases st' with e | e <;> rw [e] at hfw <;> cases hfw
          syn_prefix_sync := old.syn_prefix_sync
          idle_probe_sync := fun _ huna hdef o ho => by
            rw [send] at huna ⊢; rw [hfh] at hdef
            rw [show row'.retrans.probe_since = row.retrans.probe_since by rw [retrans]]
            exact old.idle_probe_sync four huna hdef o ho
          idle_probe_far := old.idle_probe_far.of_send (fun _ => four) send (by rw [retrans]) })
      (fun u => u.of_same (fun _ => four) (by rw [send]) (by rw [send]) (by rw [retrans])
        (by rw [retrans]) retransmit)
      (fun fc => TcpLayerTopRowRecovery.flightCover_of_same fc (fun _ => four) send
        (by rw [sendCold]) rfl ⟨[], (List.append_nil _).symm⟩)
      (by rw [sendCold])
      (fun o => TcpLayerTopRowRecovery.FastGate.append_quiet o (fun _ => four)
        ⟨fun e => absurd e notSS, fun e => absurd e notSS0⟩ (by rw [send]) (by rw [send])
        (by rw [congestion]) (by rw [congestion]) (by rw [congestion]) (by rw [agreed]) resend
        (by rw [sendCold]) (by rw [sendCold]) (by rw [sendCold]) (by rw [sendCold]) rfl
        (List.append_nil _).symm (fun _ hm => nomatch hm) limBit)
      (by rw [send]) (by rw [sendCold]) resend
      (by unfold TcpLayerTopRowRecovery.RoundColdKept; rw [sendCold]; simp)
      (by rw [congestion])
  · -- The row is in ESTABLISHED or CLOSE-WAIT: only the clauses those states leave to prove.
    refine TcpLayerTopRowReads.RowReads.of_states [.Established, .CloseWait] (by
      rcases st' with e | e <;> rw [e] <;> simp) ?_
    states_rest
    case fin_past_iss =>
      exact TcpLayerTopRowReads.finPastIss_of_send rd.fin_past_iss (fun _ => four) send
    case timer_resend_cursor =>
      exact TcpLayerTopRowReads.timeoutResendCursor_of_not_timeout (by rw [congestion]; exact notTimeout)
    case fast_recover_lt_ru =>
      exact fun _ on fast => by
        rw [agreed] at on
        rw [congestion] at fast
        rw [congestion, ecn]
        exact rd.fast_recover_lt_ru four on fast
    case fast_una_le =>
      exact fun _ fast => by
        rw [congestion] at fast
        rw [send, congestion]
        exact rd.fast_una_le four fast
    case cwnd_le_largest =>
      exact fun _ => by
        rw [congestion]
        exact rd.cwnd_le_largest four
    case cwnd_floor =>
      exact fun _ => by
        rw [congestion]
        exact rd.cwnd_floor four
    case mss_pos =>
      exact fun _ => by
        rw [congestion]
        exact rd.mss_pos four
    case ka_off_probes =>
      exact fun _ hka => by
        rw [probes]; exact rd.ka_off_probes four (ka.symm.trans hka)
    case ecn_off_quiet =>
      exact fun _ hoff => by
        rw [agreed] at hoff; rw [ecn]; exact rd.ecn_off_quiet four hoff
    case ecn_may_mark =>
      exact fun _ _ _ hon => by
        rw [agreed] at hon
        exact rd.ecn_may_mark four notSS0 (by intro syn; rw [est] at syn; cases syn) hon
    case challenge_sync =>
      exact fun _ => by rw [challenge, now]; exact rd.challenge_sync four
    case probe_sync =>
      exact fun _ _ => by
        rw [retrans, answered]; exact rd.probe_sync four (by rw [est]; exact conn.State.noConfusion)
    case fin_ack_owed =>
      exact finAck
    case syn_unseen =>
      exact fun _ =>
        TcpLayerTopRowSynUnacked.unseen_of_step
          (rd.syn_unseen (by rw [est]; exact conn.State.noConfusion)) (fun _ => four)
          (fun same => by rw [← send]; exact same)
          (fun seen => by rw [← retrans]; exact seen)
    case synack_head =>
      exact fun _ _ => rd.synack_head four (by rw [est]; exact conn.State.noConfusion)
    case shift_off =>
      exact fun _ _ off => by
        rw [agreed] at off ⊢
        exact rd.shift_off four notSS0 off
    case rto_armed =>
      exact fun _ hold lt => by
        rw [ecn] at hold
        rw [send] at lt
        exact TcpLayerTopRowReads.rtoDisj_of_same retransmit (by rw [rtt]) (by rw [now])
          (rd.rto_armed four hold lt) 
    case recv_fin_state =>
      exact ⟨finTaken, fun e' => absurd e' (by
        rcases st' with e | e <;> rw [e] <;> exact conn.State.noConfusion)⟩
  · exact path.of_append (es := []) (inc' := inc)
      (fun _ _ => ⟨four, by rw [est]; intro e; cases e⟩) (by rw [ends])
      (by rw [sendCold]) (by rw [congestion]) (by rw [agreed]) (sm := by rw [agreed]) (ss := fun h => absurd h notSS) (List.append_nil _).symm
      (fun _ hm => nomatch hm)
  · exact sack.of_quiet (es := []) (inc' := inc) (fun _ => four)
      (by rintro (syn | syn) <;> rcases st' with e | e <;> cases e.symm.trans syn) rfl (List.append_nil _).symm
      (fun _ hm => nomatch hm) send sacked resend (by rw [congestion]) (by rw [sendCold])
      (by rw [congestion]) (by rw [sendCold]) fun waits => nomatch est.symm.trans waits

#print axioms rowRecords_of_text_taken

/-- An arrival whose obligation holds at the carried relation's witness, with its
records: its obligation. -/
theorem arriveObl_of_records_at
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (step : ∀ cs,
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu s cs l → NotBeforeInv deviceMtu mem laws s cs l → DueInv deviceMtu mem laws s cs l →
      TcpLayerTopRowsInvPlus.RecordsInv deviceMtu laws s cs →
      TcpLayerTopRowsInvPlus.ArriveOblRecords mem laws config key cookieKey deviceMtu s cs l h now b) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now b := by
  obtain ⟨cs, reads, rows, notBefore, due, records⟩ := H.witness_records
  exact (step cs reads rows notBefore due records).toArriveObl

#print axioms arriveObl_of_records_at

end TcpLayerTopHandshakeSynSentEstArriveRecords

namespace TcpLayerTopHandshakeSynSentEstArrive

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- The row facts of `SynSentFactsOk` with the row records of the witness, as
`SynSentFactsAt` with the row records for `R`. -/
theorem synSentFactsAt_of_ok
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Array U8 32#usize} (facts : (SynSentFactsOk cookieKey deviceMtu)) :
    SynSentFactsAt mem laws config key cookieKey deviceMtu
      (fun r inc => TcpLayerTopRowsInvPlus.RowRecords deviceMtu (runsLaw laws) r inc) :=
  fun {_} {_} {_} {_} {at_} {row} {_} {inc} rel reads rows recs slot st sn list matched =>
    have fs := facts rel reads rows recs slot st sn list matched
    ⟨fs.1, fs.2, (recs.records at_ row slot).last inc (by rw [list]; simp)⟩

#print axioms synSentFactsAt_of_ok

end TcpLayerTopHandshakeSynSentEstArrive
