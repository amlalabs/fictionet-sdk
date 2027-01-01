import TcpProtoSpec.Progress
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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Call.Observers
import TcpLayer.Lemmas.Close.Call.RowRecords.RowReadsSnocClose
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Close.User.Rfc.ValidTraceUntimedSnocAbortRst
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.Retx
import TcpLayer.Lemmas.Row.Recovery.Round
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.Sack.First
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseUserRfc
open TcpLayerTopCloseHelpers
open TcpLayerTopHandshakeReclaim
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseCall

section

variable {Bf Rn : Type}

/-- **The row records over a live CLOSE** (`call_close` in SYN-RECEIVED, ESTABLISHED or
CLOSE-WAIT): the row queues its FIN, keeps every field the records read, and its log
gains the call. -/
theorem rowRecords_snoc_close
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {t : Nat}
    (h : TcpLayerTopRowsInvPlus.RowRecords deviceMtu lwE row inc)
    (sync : row.state = .SynReceived ∨ row.state = .Established ∨ row.state = .CloseWait)
    (state : row'.state = TcpLayerTopCloseSpec.finQueuedState row.state)
    (iss : row'.send.iss = row.send.iss) (una : row'.send.una = row.send.una)
    (smax : row'.send.max = row.send.max)
    (congestion : row'.congestion = row.congestion) (retrans : row'.retrans = row.retrans)
    (sendCold : row'.send_cold = row.send_cold)
    (marker : row'.incarnation.send_cold.crossing = row.incarnation.send_cold.crossing)
    (agreedRow : row'.agreed = row.agreed) (ends : row'.ends = row.ends)
    (ka : row'.keep_alive_ms = row.keep_alive_ms)
    (probes : row'.probes_unanswered = row.probes_unanswered)
    (ecn : row'.ecn = row.ecn) (clock : row.now.val ≤ row'.now.val)
    (challenge : row'.challenge = row.challenge)
    (answered : row'.probe_answered = row.probe_answered)
    (karn : row'.karn = row.karn) (rtt : row'.rtt = row.rtt)
    (lastSend : row'.incarnation.last_send = row.incarnation.last_send)
    (sacked : row'.sacked = row.sacked)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ [.user t .close])
    (next : row'.recv.next = row.recv.next) (edge : row'.recv.edge = row.recv.edge)
    (recvIrs : row'.recv.irs = row.recv.irs) (fromTw : row'.reopen.from_tw = row.reopen.from_tw)
    (recvFin : row'.recv.fin = row.recv.fin) (ackTimer : row'.timers.ack = row.timers.ack)
    (ackOwed : row'.ack_owed = row.ack_owed)
    (lastAck : row'.last_ack_sent = row.last_ack_sent)
    (offer : TcpLayerUser.connSynTimestampOffer row' = TcpLayerUser.connSynTimestampOffer row)
    (tsBytes : row'.send_cold.ts_bytes = row.send_cold.ts_bytes)
    (tsBytesAt : row'.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at)
    (window : row'.send.window = row.send.window)
    (retransmit : row'.timers.retransmit = row.timers.retransmit)
    (estUna : row.state = .Established → row.send.una ≠ row.send.iss)
    (isnEq : row'.isn = row.isn)
    (chosenEq : row'.incarnation.isn_chosen_at = row.incarnation.isn_chosen_at)
    (rtTimer : row'.timers.retransmit = row.timers.retransmit)
    (finNone : row.send.fin = conn.Fin.None)
    (sendNext : row'.send.next = row.send.next)
    (earlyFin : row'.recv_cold.early_fin = row.recv_cold.early_fin)
    (estFin : row.state = .Established → row.recv.fin = false)
    (finQ : row'.send.fin = conn.Fin.Queued)
    (openedEq : row'.opened = row.opened)
    (persistTimer : row'.timers.persist = row.timers.persist)
    (sendLen : row'.send_buffer.len = row.send_buffer.len)
    (keepIwBit : row.send.una.val = row.send.iss.val + 1 →
      row.send.max.val < textStart row + row.send_buffer.len.val →
      (row.cold_mask.val &&& conn.COLD_IW.val) ≠ 0 →
      (row'.cold_mask.val &&& conn.COLD_IW.val) ≠ 0)
    (resend : row'.incarnation.resend = row.incarnation.resend := by rfl)
    (flight : row'.flight = row.flight := by rfl)
    (settings : row'.settings.reports = row.settings.reports := by rr_keep)
    (limitedBit : (row.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0 →
      (row'.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0 := by intro h; exact h)
    (flag : inc.own.any Ev.isRebuilt = inc'.own.any Ev.isRebuilt := by cookie_flag) :
    TcpLayerTopRowsInvPlus.RowRecords deviceMtu lwE row' inc' := by
  obtain ⟨recovery, reads, path, sack⟩ := h
  obtain ⟨four0, _, tw0, _, _, _⟩ := finQueued_facts sync state
  have iwCount : TcpLayerTopRowIwCount.IwCount row inc → TcpLayerTopRowIwCount.IwCount row' inc' := by
    intro prior _ _ est dataAcked entered queued
    have beforeEst : established inc.agreed inc.proto = true := by
      change established inc'.agreed (proj (entries inc'.log)) = true at est
      rwa [agreed, log, proj_snoc_close_user, established_snoc_closeRequested] at est
    have beforeData : firstDataAcked inc.agreed inc.proto = false := by
      change firstDataAcked inc'.agreed (proj (entries inc'.log)) = false at dataAcked
      rw [agreed, log] at dataAcked
      exact TcpLayerTopRowRecovery.firstDataAcked_snoc_false _ _ _ dataAcked
    have beforeEntered : recoveryEntered inc.agreed (entries inc.log) = false := by
      rw [agreed, log] at entered
      exact TcpLayerTopRowRecovery.recoveryEntered_false_of_append _ _ _ entered
    have countEq : TcpLayerTopRowIwCount.iwSends inc'.agreed (entries inc'.log) =
        TcpLayerTopRowIwCount.iwSends inc.agreed (entries inc.log) := by
      rw [agreed, log, TcpLayerTopRowIwCount.iwSends_snoc_not_sent]
      intro _ _ impossible
      cases impossible
    have sameLost : synLost inc'.proto = synLost inc.proto := by
      change synLost (proj (entries inc'.log)) = synLost inc.proto
      rw [log, proj_snoc_close_user]
      exact TcpLayerTopRowReads.synLost_congr (ourSyns_snoc_closeRequested _ _) (rxs_snoc_closeRequested _ _)
    have pending := queued.resolve_left (by rw [finQ]; nofun)
    unfold textStart at pending
    rw [una, iss, smax, sendLen] at pending
    obtain ⟨bit, oldUna, count, lost⟩ := prior four0 tw0 beforeEst beforeData beforeEntered (Or.inl finNone)
    refine ⟨keepIwBit oldUna pending bit, by rw [una, iss]; exact oldUna, ?_, fun hs => ?_⟩
    · rw [countEq, sendCold]
      exact count
    · rw [congestion]
      exact lost (by rwa [sameLost] at hs)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact rowRecovery_snoc_close (flag := flag) recovery sync state iss una smax congestion retrans
      (by rw [sendCold]) agreedRow karn rtt lastSend window retransmit (by rw [ecn]) agreed log finNone (by rw [sendCold])
      (by rw [sendCold])
      (fun o => TcpLayerTopRowRecovery.FastGate.snoc_same o (fun _ => four0)
        ⟨fun e => absurd e (finQueued_facts sync state).2.2.2.1,
          fun e => absurd e (finQueued_facts sync state).2.1⟩
        sendNext smax (by rw [congestion]) (by rw [congestion]) (by rw [congestion])
        (by rw [agreedRow]) resend (by rw [sendCold]) (by rw [sendCold]) (by rw [sendCold])
        (by rw [sendCold]) agreed log (lossEpisode_snoc_close _ _ _) (fun _ _ h => by cases h)
        (fun he => by
          change established inc'.agreed (proj (entries inc'.log)) = true at he
          rw [agreed, log, proj_snoc_close_user, established_snoc_closeRequested] at he
          exact he) limitedBit) sendNext (by rw [sendCold]) resend
      (by unfold TcpLayerTopRowRecovery.RoundColdKept; rw [sendCold]; simp) (by rw [ecn]) settings
      (TcpEffect.resendAnswered_congr answered smax una)
      (Or.imp (fun atUna => sendNext.symm.trans (atUna.trans una)) (·.of_le una
        (by rw [finQ, finNone]; exact ⟨nofun, nofun⟩) (flight ▸ .refl _))) iwCount
      (fun lt => TcpLayerTopRowIwCount.LtCredit.of_same lt (fun _ => four0) (by rw [sendCold])
        (ltLogKept_snoc_close agreed log)
        (fun _ => by rcases sync with st | st | st <;> rw [st] <;> nofun))
  · exact rowReads_snoc_close reads sync state ka probes agreedRow ecn retrans clock challenge
      answered marker agreed log iss una smax next edge recvIrs fromTw recvFin ackTimer ackOwed
      lastAck offer tsBytes tsBytesAt estUna isnEq chosenEq rtTimer (by rw [rtt]) congestion sendCold sendNext earlyFin
      estFin finNone finQ openedEq persistTimer resend
  · exact path.of_append (fun _ _ => ⟨four0, tw0⟩) (by rw [ends]) (by rw [sendCold])
      (by rw [congestion]) (by rw [agreedRow]) (sm := by rw [agreedRow]) (ss := fun h => by rcases sync with s | s | s <;> rw [state, s] at h <;> simp [TcpLayerTopCloseSpec.finQueuedState] at h) log
      (fun e he _ _ => by
        rw [List.mem_singleton] at he
        subst he
        exact ⟨nofun, nofun⟩)
  · exact sack.of_append (waits := fun waiting => by rcases sync with is | is | is <;> cases is.symm.trans waiting)
      (fun _ => four0) (by rw [sacked]) agreed log
      (fun e he _ => by rw [List.mem_singleton] at he; subst he; exact nofun)
      (fun e he _ _ => by rw [List.mem_singleton] at he; subst he; exact nofun)
      una (by rw [smax])
      (TcpLayerTopRowSack.FirstOwed.frame (es := [.user t .close]) sack.first_owed (fun _ => four0)
        (fun h => resend.symm.trans h)
        (by rw [congestion]) una (fun h => by rw [smax] at h; exact h)
        (fun _ => by rw [sendNext]) (by rw [sendCold]) sacked (by rw [congestion]) agreed log
        (fun e he => by rw [List.mem_singleton] at he; subst he; exact
          ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ h => by cases h),
            (fun _ _ h => by cases h)⟩)
        (by rw [TcpLayerTopCloseUserRfc.proj_snoc_close_user,
          TcpLayerTopCloseUserRfc.sndState_snoc_closeRequested]))
      (by rw [sendCold]) fun old => old.of_positions (fun syn => by
        rcases sync with s | s | s <;>
          simp [TcpLayerSackInv.Unanswered, state, s, TcpLayerTopCloseSpec.finQueuedState] at syn ⊢) iss sendNext smax
        (by rw [sendCold]) sacked

end
end TcpLayerTopCloseCall
