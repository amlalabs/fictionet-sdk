import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.Log
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame (Part RowAgree)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowReads

section
variable {Bf Rn : Type}

/-! ## Each clause across a step -/

/-- A clause holds after a step that keeps every part and group of log
observers it reads. -/
theorem Clause.frame (c : Clause) {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (hs : RowAgree c.rowReads row row') (hx : XAgree c.xReads row row')
    (hk : ∀ o ∈ c.logReads, o.Kept inc inc') (h : c.holds row inc) : c.holds row' inc' := by
  cases c
  case ka_off_probes =>
    exact kaOffProbes_of_same h (hs .state (by decide)) (hs .keepAliveMs (by decide))
      (hs .probesUnanswered (by decide))
  case tw_probes_zero =>
    exact twProbesZero_of_same h (hs .state (by decide)) (hs .probesUnanswered (by decide))
  case ecn_off_quiet =>
    have eag : row'.agreed = row.agreed := hs .agreed (by decide)
    exact ecnOffQuiet_of_same h (hs .state (by decide)) (by rw [eag]) (hx .eceOwed (by decide))
  case ecn_may_mark =>
    have eag : row'.agreed = row.agreed := hs .agreed (by decide)
    exact ecnMayMark_of_mono h (hs .state (by decide)) (by rw [eag])
      (ecnMayMarkReady_of_same (hs .state (by decide)) (hs .sendIss (by decide))
        (hs .sendMax (by decide)))
      (hk .ecnMark (by decide))
  case tw_no_handoff =>
    exact twNoHandoff_of_same h (hs .state (by decide)) (hx .firstHandoff (by decide))
  case challenge_sync =>
    have st : row'.state = row.state := hs .state (by decide)
    have enow : row.now.val ≤ row'.now.val := hs .now (by decide)
    have ech : row'.challenge = row.challenge := hx .challenge (by decide)
    have kc : ∀ (rb : Usize) (key : Std.Array U8 32#usize) (w : Nat),
        TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb key) inc.agreed
            (entries inc.log) w ≤
          TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb key) inc'.agreed
            (entries inc'.log) w := hk .challenge (by decide)
    dsimp only [Clause.holds] at h ⊢
    intro four
    obtain ⟨hw, hc⟩ := h (by rw [← st]; exact four)
    rw [ech]
    exact ⟨Nat.le_trans hw enow, fun rb key => Nat.le_trans (hc rb key) (kc rb key _)⟩
  case syn_sent =>
    have eag : row'.agreed = row.agreed := hs .agreed (by decide)
    have eiss : row'.send.iss = row.send.iss := hs .sendIss (by decide)
    have emax : row'.send.max = row.send.max := hs .sendMax (by decide)
    have econg : row'.congestion = row.congestion := hs .congestion (by decide)
    have ehand : row'.retrans.first_handoff = row.retrans.first_handoff :=
      hx .firstHandoff (by decide)
    have eats : row'.send_cold.active_ts_offer = row.send_cold.active_ts_offer :=
      hx .activeTsOffer (by decide)
    have kowed : owedReplies inc'.agreed inc'.proto = owedReplies inc.agreed inc.proto :=
      hk .owed (by decide)
    have kbytes : ∀ t, bytesSent inc'.proto t = bytesSent inc.proto t := hk .bytes (by decide)
    have kour : ∀ (B E : Type) (r : conn.Conn B E), OurSynIss r inc.proto → OurSynIss r inc'.proto :=
      hk .ourSyn (by decide)
    have enext : row'.send.next = row.send.next := hs .sendNext (by decide)
    exact synSent_of_same h (fun h0 => by rw [hx .limitedCredit (by decide)]; exact h0)
      (fun h0 => by rw [eiss, emax, enext, econg]; exact h0)
      (hs .state (by decide)) (hs .timersAck (by decide))
      (hs .recvUnack (by decide)) (hs .recvColdUrgent (by decide)).1 (hs .recvNext (by decide))
      (hs .recvEdge (by decide)) (hs .recvColdFin (by decide))
      (fun h0 => by rw [kowed]; exact h0)
      (hs .sendColdTs (by decide)).1 (hs .sendColdTs (by decide)).2 (hs .now (by decide))
      (hs .sendColdLoss (by decide)).2.2.2.2.2.2
      (hx .eceOwed (by decide)) (hx .ecnHold (by decide))
      (fun h0 t => by rw [kbytes t]; exact h0 t)
      (by rw [eag]) (hs .retransState (by decide)).2.1
      (fun h0 => ourSynIss_of_same (kour _ _ row h0) eiss emax rfl)
      (by rw [eag]) (hs .opened (by decide))
      (fun h0 => by rw [econg, eiss]; exact h0)
      (fun h0 => by rw [eiss, emax, ehand]; exact h0)
      (fun h0 => by rw [econg]; exact h0)
      (fun _ h0 => by rw [emax, eiss, eats]; exact h0)
  case probe_sync =>
    exact probeSync_of_same h (hs .state (by decide)) (hx .probeSeen (by decide))
      (hs .probeAnswered (by decide)) (hk .probes (by decide))
  case crossing_taken =>
    have ks : ourSyns inc'.proto = ourSyns inc.proto ∧ peerSyns inc'.proto = peerSyns inc.proto ∧
        passiveOpen inc'.proto = passiveOpen inc.proto := hk .syns (by decide)
    exact crossingTaken_of_same h (hs .state (by decide)) (hs .crossing (by decide))
      (by rw [ks.1]) (by rw [ks.2.1]; exact id)
  case crossing_awaited =>
    have ks : ourSyns inc'.proto = ourSyns inc.proto ∧ peerSyns inc'.proto = peerSyns inc.proto ∧
        passiveOpen inc'.proto = passiveOpen inc.proto := hk .syns (by decide)
    have kca : crossingAckSeen inc'.proto = crossingAckSeen inc.proto := hk .crossingAck (by decide)
    exact crossingAwaited_of_same h (hs .state (by decide)) (hs .crossing (by decide)) ks.2.2
      (by rw [ks.2.1, kca]; exact id)
  case unsent_wnd =>
    have st : row'.state = row.state := hs .state (by decide)
    have eiss : row'.send.iss = row.send.iss := hs .sendIss (by decide)
    have emax : row'.send.max = row.send.max := hs .sendMax (by decide)
    have enext : row'.recv.next = row.recv.next := hs .recvNext (by decide)
    have eedge : row'.recv.edge = row.recv.edge := hs .recvEdge (by decide)
    intro sr hmax
    rw [enext, eedge]
    rw [emax, eiss] at hmax
    exact h (by rw [← st]; exact sr) hmax
  case unsent_crossing =>
    have st : row'.state = row.state := hs .state (by decide)
    have eiss : row'.send.iss = row.send.iss := hs .sendIss (by decide)
    have emax : row'.send.max = row.send.max := hs .sendMax (by decide)
    have ecr : row'.incarnation.send_cold.crossing = row.incarnation.send_cold.crossing :=
      hs .crossing (by decide)
    intro sr hmax
    rw [ecr]
    rw [emax, eiss] at hmax
    exact h (by rw [← st]; exact sr) hmax
  case awaited_syns =>
    have ks : ourSyns inc'.proto = ourSyns inc.proto ∧ peerSyns inc'.proto = peerSyns inc.proto ∧
        passiveOpen inc'.proto = passiveOpen inc.proto := hk .syns (by decide)
    have kpeer : ∀ (B E : Type) (r : conn.Conn B E), PeerSynIrs r inc.proto →
        PeerSynIrs r inc'.proto := hk .peerIrs (by decide)
    have kour : ∀ (B E : Type) (r : conn.Conn B E), OurSynIss r inc.proto →
        OurSynIss r inc'.proto := hk .ourSyn (by decide)
    exact awaitedSyns_of_same h (hs .state (by decide)) (hs .crossing (by decide)) ks.2.2
      (fun hpo => ⟨peerSynIrs_of_same (kpeer _ _ row hpo.1) (hs .recvIrs (by decide)) rfl,
        ourSynIss_of_same (kour _ _ row hpo.2) (hs .sendIss (by decide))
          (hs .sendMax (by decide)) rfl⟩)
  case reopened_settled =>
    exact reopenedSettled_of_same h (hs .state (by decide)) (hs .reopenFromTw (by decide))
      (hs .crossing (by decide))
  case fin_ack_owed =>
    have eow : row'.ack_owed = row.ack_owed := hs .ackOwed (by decide)
    exact finAckOwed_of_same h (hs .state (by decide)) (hs .recvFin (by decide))
      (hs .timersAck (by decide)) (fun h0 => by rw [eow]; exact h0)
  case awaited_fresh =>
    have eag : row'.agreed = row.agreed := hs .agreed (by decide)
    have ks : ourSyns inc'.proto = ourSyns inc.proto ∧ peerSyns inc'.proto = peerSyns inc.proto ∧
        passiveOpen inc'.proto = passiveOpen inc.proto := hk .syns (by decide)
    exact awaitedFresh_of_same h (hs .state (by decide)) (hs .crossing (by decide)) (by rw [eag])
      (hs .offerTs (by decide)) (hs .lastAckSent (by decide)) (hs .recvNext (by decide))
      (hs .recvIrs (by decide)) (hs .sendColdTs (by decide)).1 (hs .sendColdTs (by decide)).2
      (hs .now (by decide)) ks.2.2 (hk .bytes (by decide)) (hk .ts (by decide)) ks.1
  case synrecv_max =>
    exact synRecvMaxLe_of_same h (hs .state (by decide)) (hs .sendIss (by decide))
      (hs .sendMax (by decide))
  case awaited_open =>
    have eag : row'.agreed = row.agreed := hs .agreed (by decide)
    exact awaitedOpen_of_same h (hs .state (by decide)) (hs .crossing (by decide)) (by rw [eag])
      (by rw [eag]) (hk .awaitedLog (by decide))
  case awaited_quiet =>
    have ks : ourSyns inc'.proto = ourSyns inc.proto ∧ peerSyns inc'.proto = peerSyns inc.proto ∧
        passiveOpen inc'.proto = passiveOpen inc.proto := hk .syns (by decide)
    exact awaitedQuiet_of_same h (hs .state (by decide)) (hs .crossing (by decide)) ks.2.2
      (hx .eceOwed (by decide)) (hk .ect (by decide))
  case syn_unseen =>
    exact synUnseen_of_same h (hs .state (by decide)) (hs .sendIss (by decide))
      (hs .sendUna (by decide)) (hx .probeSeen (by decide))
  case synack_head =>
    have st : row'.state = row.state := hs .state (by decide)
    have khead : TcpLayerTopRowSynUnacked.SynAckOwedHead inc →
        TcpLayerTopRowSynUnacked.SynAckOwedHead inc' := hk .synHead (by decide)
    dsimp only [Clause.holds] at h ⊢
    intro four ntw
    exact khead (h (by rw [← st]; exact four) (by rw [← st]; exact ntw))
  case shift_off =>
    have eag : row'.agreed = row.agreed := hs .agreed (by decide)
    exact shiftOff_of_same h (hs .state (by decide)) (by rw [eag]) (by rw [eag])
  case closing_no_text =>
    have ebuf : row'.send_buffer = row.send_buffer := hs .sendBuffer (by decide)
    exact closingNoText_of_same h (hs .state (by decide)) (hs .sendUna (by decide))
      (hs .sendIss (by decide)) (by rw [ebuf])
  case synack_ack =>
    have st : row'.state = row.state := hs .state (by decide)
    have euna : row'.send.una = row.send.una := hs .sendUna (by decide)
    have eiss : row'.send.iss = row.send.iss := hs .sendIss (by decide)
    have emax : row'.send.max = row.send.max := hs .sendMax (by decide)
    have eow : row'.ack_owed = row.ack_owed := hs .ackOwed (by decide)
    have kowed : owedReplies inc'.agreed inc'.proto = owedReplies inc.agreed inc.proto :=
      hk .owed (by decide)
    intro sus hu howed
    rw [euna, eiss] at hu
    rw [kowed] at howed
    rw [emax, eiss, eow]
    exact h (by rw [← st]; exact sus) hu howed
  case seat_reads =>
    have st : row'.state = row.state := hs .state (by decide)
    have eiss : row'.send.iss = row.send.iss := hs .sendIss (by decide)
    have emax : row'.send.max = row.send.max := hs .sendMax (by decide)
    have ered : row'.ecn.reduced_until = row.ecn.reduced_until := hx .reducedUntil (by decide)
    have ehold : row'.ecn.timer_hold = row.ecn.timer_hold := hx .ecnHold (by decide)
    have eisn : row'.isn = row.isn := hx .isn (by decide)
    have ehand : row'.retrans.first_handoff = row.retrans.first_handoff :=
      hx .firstHandoff (by decide)
    have kred : lastReductionOffset inc.agreed (entries inc.log) = none →
        lastReductionOffset inc'.agreed (entries inc'.log) = none := hk .reduction (by decide)
    intro sts hmax hisn
    rw [emax, eiss] at hmax
    rw [eisn] at hisn
    have econg : row'.congestion = row.congestion := hs .congestion (by decide)
    obtain ⟨r1, r2, r3, r4, r5⟩ := h (by rw [← st]; exact sts) hmax hisn
    refine ⟨by rw [ered]; exact r1, by rw [ehand]; exact r2, by rw [ehold]; exact r3, kred r4,
      by rw [econg]; exact r5⟩
  case syn_recv_fresh =>
    have eag : row'.agreed = row.agreed := hs .agreed (by decide)
    have econg : row'.congestion = row.congestion := hs .congestion (by decide)
    have eiss : row'.send.iss = row.send.iss := hs .sendIss (by decide)
    have emax : row'.send.max = row.send.max := hs .sendMax (by decide)
    have eisn : row'.isn = row.isn := hx .isn (by decide)
    exact synRecvFresh_of_same h (hs .state (by decide)) (by rw [econg]) (by rw [eag])
      (by rw [econg]) (hs .sendColdLoss (by decide)).2.2.2.2.2.2 (by rw [econg])
      (hs .recvColdFin (by decide)) (fun old hm hd => by
        rw [eiss, emax] at hm; rw [eisn] at hd; rw [econg, eiss]; exact old hm hd)
  case rto_armed =>
    have ertt : row'.rtt = row.rtt := hs .rtt (by decide)
    exact rtoArmed_of_same h (hs .state (by decide)) (hx .ecnHold (by decide))
      (hs .sendUna (by decide)) (hs .sendMax (by decide)) (hs .timersRetransmit (by decide))
      (by rw [ertt]) (hs .now (by decide))
  case syn_recv_lost =>
    have econg : row'.congestion = row.congestion := hs .congestion (by decide)
    have ks : ourSyns inc'.proto = ourSyns inc.proto ∧ peerSyns inc'.proto = peerSyns inc.proto ∧
        passiveOpen inc'.proto = passiveOpen inc.proto := hk .syns (by decide)
    exact synRecvLost_of_same h (hs .state (by decide)) (by rw [econg]) (by rw [econg])
      (hs .sendNext (by decide)) (hs .sendIss (by decide)) (hs .sendMax (by decide))
      (hk .lost (by decide)) (by rw [ks.1])
  case fw1_syn_cong =>
    have eag : row'.agreed = row.agreed := hs .agreed (by decide)
    have econg : row'.congestion = row.congestion := hs .congestion (by decide)
    have ks : ourSyns inc'.proto = ourSyns inc.proto ∧ peerSyns inc'.proto = peerSyns inc.proto ∧
        passiveOpen inc'.proto = passiveOpen inc.proto := hk .syns (by decide)
    exact fw1SynCong_of_same h (hs .state (by decide)) (hs .sendUna (by decide))
      (hs .sendIss (by decide)) (by rw [econg]) (by rw [eag]) (by rw [econg])
      (hs .sendColdLoss (by decide)).2.2.2.2.2.2 (by rw [econg]) (hs .sendNext (by decide))
      (hk .lost (by decide)) (by rw [ks.1])
  case recv_fin_state =>
    exact recvFinState_of_same h (hs .state (by decide)) (hs .recvFin (by decide))
  case fin_past_iss =>
    have st : row'.state = row.state := hs .state (by decide)
    exact finPastIss_of_same h (fun f => st ▸ f) (hs .sendFin (by decide)) (hs .sendIss (by decide))
      (hs .sendMax (by decide))
  case fast_una_le =>
    exact fastUnaLe_of_same h (hs .state (by decide)) (hs .congestion (by decide))
      (hs .sendUna (by decide))
  case cwnd_le_largest =>
    exact cwndLeLargest_of_same h (hs .state (by decide)) (hs .congestion (by decide))
  case iss_guard =>
    exact issGuard_of_same h (hs .state (by decide)) (hs .sendUna (by decide))
      (hs .sendIss (by decide)) (hx .ecnHold (by decide)) (hs .congestion (by decide))
      (hs .sendMax (by decide)) (hs .sendFin (by decide)) (hx .reducedUntil (by decide))
  case isn_due_passive =>
    exact isnDuePassive_of_same h (hs .state (by decide)) (hs .sendMax (by decide))
      (hs .sendIss (by decide)) (hx .isn (by decide)) (hs .opened (by decide))
      (hs .reopenFromTw (by decide))
  case syn_sent_timeout =>
    exact synSentTimeoutCwnd_of_same h (hs .state (by decide)) (hs .congestion (by decide))
      (hs .sendUna (by decide)) (hs .sendIss (by decide))
  case mss_pos =>
    exact mssPos_of_same h (hs .state (by decide)) (hs .congestion (by decide))
  case fast_recover_lt_ru =>
    exact fastRecoverLtRu_of_same h (hs .state (by decide)) (hs .agreed (by decide))
      (hs .congestion (by decide)) (hx .reducedUntil (by decide))
  case syn_recv_unheld =>
    exact synRecvUnheld_of_same h (hs .state (by decide)) (hx .ecnHold (by decide))
  case syn_timers_quiet =>
    exact synTimersQuiet_of_same h (hs .state (by decide)) (hs .timersAck (by decide))
      (hx .persist (by decide)) (hs .probesUnanswered (by decide))
  case timer_resend_cursor =>
    have econg : row'.congestion = row.congestion := hs .congestion (by decide)
    exact timeoutResendCursor_of_kept h (fun f => (hs .state (by decide)) ▸ f) (by rw [econg])
      (hs .sendUna (by decide)) (hs .sendNext (by decide)) (hs .sendMax (by decide))
      (hx .resend (by decide)) (hx .timerResentEnd (by decide))
  case cwnd_floor =>
    exact cwndFloor_of_same h (hs .state (by decide)) (hs .congestion (by decide))
      (hs .sendUna (by decide)) (hs .sendIss (by decide)) (hx .probeAt (by decide))
  case first_syn_ack =>
    have st : row'.state = row.state := hs .state (by decide)
    have euna : row'.send.una = row.send.una := hs .sendUna (by decide)
    have eiss : row'.send.iss = row.send.iss := hs .sendIss (by decide)
    have emax : row'.send.max = row.send.max := hs .sendMax (by decide)
    have efsa : row'.send_cold.first_syn_ack = row.send_cold.first_syn_ack :=
      hx .firstSynAck (by decide)
    have kowed : owedReplies inc'.agreed inc'.proto = owedReplies inc.agreed inc.proto :=
      hk .owed (by decide)
    have ks : ourSyns inc'.proto = ourSyns inc.proto ∧ peerSyns inc'.proto = peerSyns inc.proto ∧
        passiveOpen inc'.proto = passiveOpen inc.proto := hk .syns (by decide)
    intro four
    obtain ⟨hA, hB⟩ := h (by rw [← st]; exact four)
    refine ⟨fun sus hu hlt hm => ?_, fun ho => ?_⟩
    · rw [efsa]
      rw [st] at sus
      rw [euna, eiss] at hu
      rw [emax, eiss] at hlt
      rw [kowed] at hm
      exact hA sus hu hlt hm
    · rw [efsa] at ho
      obtain ⟨h1, h2⟩ := hB ho
      refine ⟨by rw [st]; exact h1, fun sus hu => ?_⟩
      rw [ks.1]
      rw [euna, eiss] at hu
      exact h2 (by rw [← st]; exact sus) hu
  case closing_tw_early =>
    have st : row'.state = row.state := hs .state (by decide)
    have ee : row'.early = row.early := hs .recvEarly (by decide)
    dsimp only [Clause.holds, ClosingTwEarly] at h ⊢
    rw [ee, st]
    exact h

end

/-- The frame theorem: a step that changes only the row parts in `changed` and
`changedX` and keeps the groups of log observers in `kept`, to a row in one of
the states `sts`, keeps every clause that reads none of them; the step proves
the touched clauses that are not vacuous in every state of `sts`. -/
theorem RowReads.frame {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : RowReads row inc)
    (changed : List Part) (hrow : ∀ p, p ∉ changed → p.Same row row')
    (changedX : List XPart) (hrowX : ∀ p, p ∉ changedX → p.Same row row')
    (kept : List RObs) (hlog : ∀ o ∈ kept, o.Kept inc inc')
    (sts : List conn.State) (hst : row'.state ∈ sts)
    (hrest : ∀ c : Clause, c.Touched changed changedX kept = true →
      sts.all c.offIn = false → c.holds row' inc') :
    RowReads row' inc' := by
  refine RowReads.ofClauses fun c => ?_
  cases ht : c.Touched changed changedX kept with
  | true =>
    cases hoff : sts.all c.offIn with
    | true => exact c.off_holds (List.all_eq_true.mp hoff _ hst)
    | false => exact hrest c ht hoff
  | false =>
    obtain ⟨hr, hx, hl⟩ := Clause.untouched ht
    exact c.frame (fun p hp => hrow p (hr p hp)) (fun p hp => hrowX p (hx p hp))
      (fun o ho => hlog o (hl o ho)) (h.clause c)

end TcpLayerTopRowReads

#print axioms TcpLayerTopRowReads.Clause.frame
#print axioms TcpLayerTopRowReads.RowReads.frame
