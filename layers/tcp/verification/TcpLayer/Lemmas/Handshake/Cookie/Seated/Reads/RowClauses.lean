import TcpLayer.Lemmas.Handshake.Cookie.Seated.Reads.Facts
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen

/-!
# The `RowReads` clauses that read only the seated row's fields

Each clause below follows from `SeatedFacts c` alone (and, for the
clauses that take a log, holds for every log): a SYN-RECEIVED row with ISS
seated, SND.MAX = ISS + 1, no awaited crossing, no probe, no ECN, the
congestion state `accept_syn` opens, `recover` at the ISS.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowReads

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieSeatedPremises.SeatedFacts

variable {Bf Rn : Type} {c : conn.Conn Bf Rn} (f : SeatedFacts c) (inc : Inc Msg)

include f

theorem four : HasFourTuple c.state := by rw [f.state]; trivial

theorem not_state {st : conn.State} (h : st ≠ .SynReceived) : c.state ≠ st :=
  fun e => h (e.symm.trans f.state)

theorem max_ne : c.send.max ≠ c.send.iss := by
  intro h
  have hv := congrArg UScalar.val h
  have := f.max
  omega

theorem iss_lt : c.send.iss.val < c.send.max.val := by
  have := f.max
  omega

theorem ka_off_probes :
    HasFourTuple c.state → c.keep_alive_ms = seq.FAR → c.probes_unanswered = 0#u8 :=
  kaOffProbes_of_zero f.probes

theorem tw_probes_zero : c.state = .TimeWait → c.probes_unanswered = 0#u8 :=
  fun h => absurd h (f.not_state (by intro h; cases h))

theorem ecn_off_quiet :
    HasFourTuple c.state → c.agreed.ecn = conn.Ecn.Off → c.ecn.ece_owed = false :=
  fun _ _ => f.eceOwed

theorem ecn_may_mark :
    HasFourTuple c.state → c.state ≠ .SynSent → EcnMayMarkReady c → c.agreed.ecn = conn.Ecn.On →
      TcpProtoSpec.ecnMayMark inc.proto = true :=
  fun _ _ _ on => by rw [f.ecn] at on; cases on

theorem tw_no_handoff : c.state = .TimeWait → c.retrans.first_handoff = conn.FirstHandoff.None :=
  fun h => absurd h (f.not_state (by intro h; cases h))

theorem challenge_sync :
    HasFourTuple c.state → c.challenge.window_ms.val ≤ c.now.val ∧
      ∀ (rb : Usize) (key : Std.Array U8 32#usize), c.challenge.count.val ≤
        TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb deviceMtu key) inc.agreed
          (entries inc.log) c.challenge.window_ms.val :=
  challengeSync_of_zero f.challengeWindow f.challengeCount

theorem syn_sent : c.state = .SynSent → SynSentFresh c inc :=
  fun h => absurd h (f.not_state (by intro h; cases h))

theorem crossing_awaited : CrossingAwaited c inc := crossingAwaited_of_not_awaited f.crossing

theorem unsent_wnd : UnsentWnd c := fun _ h => absurd h f.max_ne

theorem unsent_crossing : UnsentCrossing c := fun _ h => absurd h f.max_ne

theorem awaited_syns : AwaitedSyns c inc := awaitedSyns_of_not_awaited f.crossing

theorem reopened_settled : ReopenedSettled c := reopenedSettled_of_not_awaited f.crossing

theorem fin_ack_owed : FinAckOwed c := finAckOwed_of_not_fin f.recvFin

theorem awaited_fresh : AwaitedFresh c inc := awaitedFresh_of_not_awaited f.crossing

theorem synrecv_max : SynRecvMaxLe c := synRecvMaxLe_of_le (Nat.le_of_eq f.max)

theorem awaited_open : AwaitedOpen c inc := awaitedOpen_of_not_awaited f.crossing

theorem awaited_quiet : AwaitedQuiet c inc := awaitedQuiet_of_not_awaited f.crossing

theorem syn_unseen : c.state ≠ .TimeWait → TcpLayerTopRowSynUnacked.SynUnackedUnseen c :=
  synUnseen_of_probe_false f.probeSeen

theorem shift_off : ShiftOff c := fun _ _ _ => f.sendShift

theorem closing_no_text : ClosingNoText c := fun h => absurd h (f.not_state (by intro h; cases h))

theorem seat_reads : SeatReads c inc := fun _ _ due => by rw [f.isn] at due; cases due

theorem syn_recv_fresh : SynRecvFresh c :=
  synRecvFresh_of_cong
    { mss_eq := f.congMss
      not_fast := by rw [f.recovery]; intro h; cases h
      prev_loss_zero := f.prevLoss
      iw_cap := Nat.le_of_eq f.cwnd
      early_far := f.earlyFin
      recover_iss := fun _ => f.recover }

theorem fw1_syn_cong : Fw1SynCong c inc := fun h _ =>
  (h.elim (f.not_state (by intro h; cases h)) (f.not_state (by intro h; cases h))).elim

theorem recv_fin_state : RecvFinState c :=
  ⟨fun h => absurd h (f.not_state (by intro h; cases h)), fun h => absurd h (f.not_state (by intro h; cases h))⟩

theorem fin_past_iss : FinPastIss c :=
  finPastIss_of_not_sent (fun at' h => by rw [f.sendFin] at h; cases h)

theorem fast_una_le : FastUnaLe c :=
  fastUnaLe_of_not_fast (by rw [f.recovery]; intro h; cases h)

theorem cwnd_le_largest : CwndLeLargest c :=
  cwndLeLargest_of_iw (Nat.le_of_eq f.cwnd) (by have := f.mssLe; have := f.receiveMssLt; omega)
    (by rw [f.ssthresh]; decide)

theorem iss_guard : IssGuard c := issGuard_of_iw f.timerHold f.mssPos f.cwnd

theorem isn_due_passive : IsnDuePassive c := fun _ _ due => by rw [f.isn] at due; cases due

theorem syn_sent_timeout : SynSentTimeoutCwnd c := fun h => absurd h (f.not_state (by intro h; cases h))

theorem mss_pos : MssPos c := mssPos_of_pos f.mssPos

theorem fast_recover_lt_ru : FastRecoverLtRu c :=
  fastRecoverLtRu_of_not_fast (by rw [f.recovery]; intro h; cases h)

theorem syn_recv_unheld : SynRecvUnheld c := synRecvUnheld_of_clear f.timerHold

theorem syn_timers_quiet : SynTimersQuiet c :=
  synTimersQuiet_of_vals f.timerAck f.timerPersist f.probes

theorem timer_resend_cursor : TimeoutResendCursor c :=
  timeoutResendCursor_of_not_timeout (by rw [f.recovery]; intro h; cases h)

theorem cwnd_floor : CwndFloor c := fun _ =>
  ⟨by rw [f.ssthresh]; have := f.mssLe; have := f.receiveMssLt; omega,
    fun _ => by rw [f.cwnd]; exact le_initialWindow _, Or.inl f.probeAt⟩

theorem closing_tw_early : ClosingTwEarly c := fun h =>
  (h.elim (f.not_state (by intro h; cases h)) (f.not_state (by intro h; cases h))).elim

theorem rto_armed : RtoArmed c := by
  intro _ _ _
  by_cases h : c.timers.retransmit = seq.FAR
  · right
    have hsat := congrArg UScalar.val (h.symm.trans f.timerRetransmit)
    rw [core.num.U64.saturating_add_val_eq, TcpEffect.rtoMs_val, f.rto, seq.FAR_val] at hsat
    rw [f.rto, seq.FAR_val]
    simp only [Nat.max_self] at hsat ⊢
    omega
  · exact Or.inl h

end TcpLayerCookieSeatedPremises.SeatedFacts
