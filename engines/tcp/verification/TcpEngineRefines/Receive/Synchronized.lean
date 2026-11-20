import TcpEngineRefines.Contracts
import TcpEngineRefines.Events.Abort
import TcpEngineRefines.Acks
import TcpEngineRefines.Receive.TrimSyn
import TcpEngineRefines.Events.RecentMid
import TcpEngineRefines.Receive.Urgent
import TcpEngineRefines.Send.Record
import TcpEngineRefines.DecorateFlags
import TcpEngineSpec.InnerKeep
import TcpEngineSpec.Fresh
import TcpEngineRefines.Receive.AckNeed
import TcpEngineRefines.Receive.Data
import TcpEngineRefines.Send.AckLeaves
import TcpEngineRefines.Events.Recent
import TcpEngineSpec.InnerMid
import TcpEngineSpec.SendHandlers

/-! # A segment in a synchronized state (unit T13, RFC 9293 section 3.10.7.4)

The functions `receive_synchronized` calls for a segment in a state that
holds sequence space, other than SYN-SENT, against their contracts in
`Contracts.lean`:

- `syn_awaited_of`: `syn_awaited` is `TcpSpec.synAwaited`
  (`SynAwaitedContract`).
- `return_to_listen_mid`: `return_to_listen` is `TcpSpec.returnToListen`,
  for a TCB whose retransmission queue carries no text. The engine keeps
  its retained text (the ranges) and unsent count, which the spec keeps as
  `unsent`; the spec drops the queue's text with the queue.
- `return_to_listen_of`: `ReturnToListenContract`. A SYN-RECEIVED
  connection has sent no text (`Tcb.SynText`, which `Inside` carries), so
  `return_to_listen_mid` applies.
- `receive_reset_of`: `receive_reset` is `TcpSpec.receiveReset`
  (`ReceiveResetContract`) over `ReturnToListenContract`, which only the
  passive SYN-RECEIVED arm calls (`return_to_listen_of` discharges it).
- `challenge_room`: `challenge_mid` with the room the contracts give (a
  rate-limited challenge stages nothing).
- `finish_handshake_of`: `finish_handshake` is `TcpSpec.finishHandshake`
  (`FinishHandshakeContract`), through `finish_handshake_mid`, which
  reads nothing of `Inside`.
- `complete_ack_of`: `complete_ack` is `TcpSpec.completeAck`
  (`CompleteAckContract`) over `ReceiveAckContract`; `receive_data_of`
  and `acknowledge_room` are used directly. The ACK keeps the retained SYN
  (`receiveAck_rt`): when the handshake completes the started TCB is not
  LAST-ACK. Not counted until `ReceiveAckContract` is discharged.
- `receive_accepted_of`: `receive_accepted` is `TcpSpec.receiveAccepted`
  (`ReceiveAcceptedContract`) over `CompleteAckContract`. Not counted until
  that contract is discharged.
- `receive_synchronized_of`: `receive_synchronized` is
  `TcpSpec.receiveSynchronized` (`ReceiveSynchronizedContract`) over
  `ReceiveResetContract`, `ReturnToListenContract` and
  `ReceiveAcceptedContract`. Not counted until those are discharged. The
  TCB `receive_accepted` starts from is `updateRecent`'s, with the ECN echo
  set when ECN is on (RFC 3168 section 6.1.3): `Inside` of it is
  `updateRecent_inner` and `updateRecent_side`, read field by field, since
  neither `Inner` nor `Side` reads `echoCe`. The trimmed SYN is
  `trim_syn_spec` (`Receive/TrimSyn.lean`).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-! ## `syn_awaited` -/

/-- RFC 9293 section 3.10.7.4: our SYN is not yet acknowledged in
SYN-RECEIVED, and in FIN-WAIT-1 and CLOSING while SND.UNA is the ISS. -/
theorem syn_awaited_of (W : World B S) :
    SynAwaitedContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER := by
  intro s a n t fx mid _
  have r := mid.body.tcb
  have hst := r.state
  have hu : (s.tcb.snd_una.val : Int) = t.sndUna := r.sndUna
  have hi : (s.tcb.iss.val : Int) = t.iss := r.iss
  have eq : s.tcb.snd_una = s.tcb.iss ↔ t.sndUna = t.iss := by
    rw [← hu, ← hi]
    constructor
    · intro h; rw [h]
    · intro h
      have : s.tcb.snd_una.val = s.tcb.iss.val := by exact_mod_cast h
      exact UScalar.eq_of_val_eq this
  unfold rules.TcpConnection.syn_awaited
  cases h : s.tcb.state <;> rw [h] at hst <;> simp only [state] at hst <;>
    simp [← hst, TcpSpec.synAwaited, eq]

/-! ## `finish_handshake` -/

/-- RFC 6298 rule 5.7 and RFC 5681 section 3.1 (`TcpSpec.finishHandshake`):
after a lost SYN, data transmission begins with an RTO of at least three
seconds and a congestion window of one segment, and the lost-SYN flag is
cleared; otherwise nothing changes. The engine rebuilds the estimator's
slot with `TcpConnection::new` only to move the old estimator out, then runs
`begin_data` on it (`handshake_rel`). It reads nothing of `Inside`, so
`complete_ack` runs it on the TCB in its new state. -/
theorem finish_handshake_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {fx : List TcpSpec.Effect} (mid : Mid W s a t [] fx) :
    ∃ s', rules.TcpConnection.finish_handshake W.asRef W.asMut W.clone W.services s = ok s' ∧
      Mid W s' a (TcpSpec.finishHandshake t a.choice) [] fx := by
  have r := mid.body.tcb
  have hc : choice s.choice = a.choice := mid.frame.choice
  unfold rules.TcpConnection.finish_handshake TcpSpec.finishHandshake
  rw [r.synRetransmitted]
  cases hs : t.synRetransmitted with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨s, rfl, mid⟩
  | true =>
    simp only [↓reduceIte]
    have rel := r.rtt
    rw [hs] at rel
    have hh := handshake_rel (st' := t.state) rel
    simp only [↓reduceIte] at hh
    obtain ⟨r', hr, rel'⟩ := hh
    obtain ⟨tn, htn, -⟩ := TableProofs.ok_of_spec (RttProofs.tcp_new_spec s.tcb.rtt_config rel.valid)
    obtain ⟨i, hi, hiv, -⟩ := TableProofs.ok_of_spec
      (pick_spec s.choice.one_segment 1#u64 s.tcb.congestion.mss)
    let t' : TcpSpec.Tcb :=
      { t with
        rtt := { t.rtt with rto := max 3000 t.rtt.rto },
        congestion := { t.congestion with
          cwnd := TcpSpec.pick a.choice.oneSegment 1 t.congestion.mss },
        synRetransmitted := false }
    let tc : control.Tcb :=
      { s.tcb with
        congestion := { s.tcb.congestion with cwnd := i }
        syn_retransmitted := false
        rtt := r' }
    have r'' : TcbRel tc t' :=
      { r with
        congestion := by
          have hcg := r.congestion
          show cong { s.tcb.congestion with cwnd := i } =
            { t.congestion with cwnd := TcpSpec.pick a.choice.oneSegment 1 t.congestion.mss }
          rw [← hcg, ← hc]
          simp [cong, choice, hiv]
        synRetransmitted := rfl
        rtt := rel' }
    have k : Keeps t t' := by constructor <;> rfl
    refine ⟨_, ?_, mid_tcb mid r'' k (SendShape.keep k rfl)⟩
    simp [htn, hr, hi, core.mem.replace, tc]

/-- `finish_handshake` is `TcpSpec.finishHandshake` (`finish_handshake_mid`). -/
theorem finish_handshake_of (W : World B S) :
    FinishHandshakeContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER :=
  fun _ _ _ _ _ mid _ => finish_handshake_mid W mid

/-! ## `return_to_listen` -/

/-- RFC 9293 section 3.10.7.4 (`TcpSpec.returnToListen`): a passive
SYN-RECEIVED connection returns to LISTEN. The incarnation's queue,
scoreboard, held text, deferred segments, retained SYN, timers (all but
the application's) and negotiated options go; the queued SEND text and
the receive and send sequence variables stay. `quiet`: the queue carries
no text, so the retained text is the unsent text alone. -/
theorem return_to_listen_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {fx : List TcpSpec.Effect} (mid : Mid W s a t [] fx)
    (quiet : t.outstanding.flatMap (·.data) = []) :
    ∃ s', rules.TcpConnection.return_to_listen W.asRef W.asMut W.clone W.services s = ok s' ∧
      Mid W s' a (TcpSpec.returnToListen t) [] fx := by
  have idle := mid.releasing_zero
  have b := mid.body
  have r := b.tcb
  obtain ⟨x, hx⟩ : ∃ x : control.Tcb, x =
    { s.tcb with
      state := .Listen
      rcv_up := none
      held_fin := none
      fin_seq := none
      user_deadline := none
      keep_probes := 0#u64 } := ⟨_, rfl⟩
  obtain ⟨tt1, h1, i1, r1⟩ := set_deadline_spec x (by rw [hx]; exact r.table)
    control.KEEP (by rw [keep_val]; omega) none
  obtain ⟨tt2, h2, i2, r2⟩ := set_deadline_spec { x with timers := tt1 } i1
    control.RETRANSMIT (by rw [retransmit_val]; omega) none
  obtain ⟨tt3, h3, i3, r3⟩ := set_deadline_spec { x with timers := tt2 } i2
    control.TIME_WAIT (by rw [time_wait_val]; omega) none
  obtain ⟨tt4, h4, i4, r4⟩ := set_deadline_spec { x with timers := tt3 } i3
    control.PENDING (by rw [pending_val]; omega) none
  obtain ⟨tt5, h5, i5, r5⟩ := set_deadline_spec { x with timers := tt4 } i4
    control.PROBE (by rw [probe_val]; omega) none
  obtain ⟨tt6, h6, i6, r6⟩ := set_deadline_spec { x with timers := tt5 } i5
    control.OVERRIDE (by rw [override_val]; omega) none
  obtain ⟨tt7, h7, i7, r7⟩ := set_deadline_spec { x with timers := tt6 } i6
    control.ACK_DUE (by rw [ack_due_val]; omega) none
  have rows : ∀ n, n < 8 → n ≠ 1 → TimersProofs.specDeadline tt7 n = none := by
    intro n hn h1n
    simp only [r7, r6, r5, r4, r3, r2, r1, keep_val, retransmit_val, time_wait_val,
      pending_val, probe_val, override_val, ack_due_val, Option.map_none]
    rcases (show n = 0 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 by omega) with
      h | h | h | h | h | h | h <;> subst h <;> rfl
  have app : TimersProofs.specDeadline tt7 1 = row s.tcb 1 := by
    simp only [r7, r6, r5, r4, r3, r2, r1, keep_val, retransmit_val, time_wait_val,
      pending_val, probe_val, override_val, ack_due_val]
    simp only [show ¬ (1 : Nat) = 4 by omega, show ¬ (1 : Nat) = 6 by omega,
      show ¬ (1 : Nat) = 5 by omega, show ¬ (1 : Nat) = 0 by omega,
      show ¬ (1 : Nat) = 2 by omega, show ¬ (1 : Nat) = 3 by omega,
      show ¬ (1 : Nat) = 7 by omega, ↓reduceIte]
    rw [hx]; rfl
  -- The send side: the retained text is the unsent text; the queue empties.
  obtain ⟨base, text, view, sv, hu, hdrop, htext, -⟩ := b.send
  obtain ⟨q, hq, qv, -⟩ := sent_clear_spec s.sent sv.head base text
  -- The scoreboard: no bit set.
  have bd := b.board
  obtain ⟨pb, hpb, pw, pc, pclear⟩ := board_clear_spec s.peer bd.words bd.count
  -- The receive window drops its held text.
  have w := b.window
  obtain ⟨wn, hwn, sh', re', rd', nx', hd'⟩ := clear_held_refines s.window w.shape w.runs
  let y : control.Tcb :=
    { x with
      timers := tt7
      scaling := false
      timestamps_active := false
      sack_peer := false
      sack_reported := false
      ecn_active := false
      send_scale := 0#u8
      receive_scale := 0#u8
      unacked_bytes := 0#u64
      unacked_segments := 0#u64
      timing := none
      ts_recent := none
      echo_ce := false
      cwr_pending := false
      ecn_blocked_until := none
      sack_history_len := 0#usize }
  obtain ⟨d, hd⟩ := clear_deferred_spec W
    { s with
      tcb := y
      sent := q
      window := wn
      peer := pb
      retained_syn := none }
  refine ⟨{ s with
      tcb := y
      sent := q
      window := wn
      peer := pb
      retained_syn := none
      deferred := d
      deferred_len := 0#usize }, ?_, ?_⟩
  · unfold rules.TcpConnection.return_to_listen
    rw [← hx]
    simp only [h1, h2, h3, h4, h5, h6, h7, hq, hpb, hwn, bind_ok]
    exact hd
  subst hx
  have row_none : ∀ k : Usize, k.val < 8 → k.val ≠ 1 →
      storedRow (TimersProofs.specDeadline tt7 k.val) none := by
    intro k hk h1k; unfold storedRow; rw [rows k.val hk h1k]; rfl
  have r' : TcbRel y (TcpSpec.returnToListen t) :=
    { r with
      state := rfl
      scaling := rfl
      timestampsActive := rfl
      sackPeer := rfl
      sackReported := rfl
      ecnActive := rfl
      sendScale := rfl
      receiveScale := rfl
      rcvUp := by intro p; simp [TcpSpec.returnToListen]
      heldFin := by intro p; simp [TcpSpec.returnToListen]
      finSeq := by intro p; simp [TcpSpec.returnToListen]
      userDeadline := rfl
      table := i7
      pending := row_none control.PENDING (by rw [pending_val]; omega) (by rw [pending_val]; omega)
      application := by
        have h := r.application
        unfold row at h ⊢
        rw [application_val] at h ⊢
        rw [app]; exact h
      timeWait := row_none control.TIME_WAIT (by rw [time_wait_val]; omega)
        (by rw [time_wait_val]; omega)
      retransmit := row_none control.RETRANSMIT (by rw [retransmit_val]; omega)
        (by rw [retransmit_val]; omega)
      ackDue := row_none control.ACK_DUE (by rw [ack_due_val]; omega) (by rw [ack_due_val]; omega)
      probe := row_none control.PROBE (by rw [probe_val]; omega) (by rw [probe_val]; omega)
      override := row_none control.OVERRIDE (by rw [override_val]; omega)
        (by rw [override_val]; omega)
      keep := row_none control.KEEP (by rw [keep_val]; omega) (by rw [keep_val]; omega)
      unackedBytes := rfl
      unackedSegments := rfl
      timing := rfl
      rtt := r.rtt.leave
      tsRecent := rfl
      echoCe := rfl
      cwrPending := rfl
      ecnBlocked := rfl
      sackHistoryLen := by rw [show (0#usize).val = 0 from rfl]; omega
      sackHistory := by rw [show (0#usize).val = 0 from rfl]; simp [TcpSpec.returnToListen]
      keepProbes := rfl }
  have o := mid.outlets
  have f := mid.frame
  exact
    { body :=
        { tcb := r'
          window := ⟨sh', re', by rw [nx']; exact w.next, by rw [rd']; exact w.ready,
            by rw [hd']; exact List.Perm.nil⟩
          send := ⟨base, text, view, by simpa [liveStamps, TcpSpec.returnToListen] using qv, hu,
            hdrop, by rw [htext, quiet]; simp [TcpSpec.returnToListen],
            ⟨fun h => by simp [TcpSpec.returnToListen, TcpSpec.holdsSequence] at h, trivial,
              fun h => by simp [TcpSpec.returnToListen] at h, fun _ => rfl⟩⟩
          gather := b.gather
          board := board_clear_view pw pc pclear bd.span bd.una
            (by simp [TcpSpec.currentBoard, TcpSpec.returnToListen])
          deferredLen := by simp
          deferredFull := by simp
          deferred := by simp [taken, TcpSpec.returnToListen]
          deferredExact := by simp [taken]
          retained := rfl
          retainedExact := fun _ h => by cases h
          retainedFormed := fun _ h => by cases h
          options := b.options
          sentCapacity := b.sentCapacity
          recvFits := b.recvFits
          sackFits := b.sackFits
          clock := b.clock }
      outlets := ⟨o.ip, o.user⟩
      frame := ⟨f.pair, f.ipCapacity, f.userCapacity, f.batchReserve, f.choice, f.serves,
        f.recv, f.deferFits⟩
      staged := mid.staged
      releasing := Or.inl idle
      released := by simp [releasedFx, taken, idle]
      owed := mid.owed }

/-- `return_to_listen` is `TcpSpec.returnToListen` (`ReturnToListenContract`):
a SYN-RECEIVED queue carries no text (`Tcb.SynText`, carried by `Inside`;
RFC 9293 sections 3.10.7.2 and 3.10.7.3), which is `return_to_listen_mid`'s
premise. -/
theorem return_to_listen_of (W : World B S) :
    ReturnToListenContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER :=
  fun _ _ _ _ _ mid hin hs => return_to_listen_mid W mid (hin.1.carried.synText.received hs)

/-! ## `receive_reset` -/

/-- Flush to CLOSED, then stage an error and a notice. -/
theorem flush_fail_tell_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {fx : List TcpSpec.Effect} (mid : Mid W s a t [] fx)
    (rcvBound : t.rcvNext + 2 ^ 32 < 2 ^ 63) (e : types.Error) (nt : types.Notice B)
    (room : fx.length + 2 ≤ 24) :
    ∃ s', (do
        let s1 ← rules.TcpConnection.flush W.asRef W.asMut W.clone W.services s .Closed
        let s2 ← rules.TcpConnection.fail W.asRef W.asMut W.clone W.services s1 e
        rules.TcpConnection.tell W.asRef W.asMut W.clone W.services s2 nt) = ok s' ∧
      Mid W s' a (TcpSpec.flush t) [] (fx ++ [.error (error e), notice W.view nt]) := by
  obtain ⟨s1, h1, m1⟩ := flush_mid W mid rcvBound
  obtain ⟨s2, h2, -, m2⟩ := fail_mid W m1 e (by omega)
  obtain ⟨s3, h3, -, m3⟩ := tell_mid W m2 nt (by simp; omega)
  exact ⟨s3, by simp only [h1, h2, h3, bind_ok], by simpa using m3⟩

/-- Flush to CLOSED, then stage a notice. -/
theorem flush_tell_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {fx : List TcpSpec.Effect} (mid : Mid W s a t [] fx)
    (rcvBound : t.rcvNext + 2 ^ 32 < 2 ^ 63) (nt : types.Notice B)
    (room : fx.length + 1 ≤ 24) :
    ∃ s', (do
        let s1 ← rules.TcpConnection.flush W.asRef W.asMut W.clone W.services s .Closed
        rules.TcpConnection.tell W.asRef W.asMut W.clone W.services s1 nt) = ok s' ∧
      Mid W s' a (TcpSpec.flush t) [] (fx ++ [notice W.view nt]) := by
  obtain ⟨s1, h1, m1⟩ := flush_mid W mid rcvBound
  obtain ⟨s2, h2, -, m2⟩ := tell_mid W m1 nt (by omega)
  exact ⟨s2, by simp only [h1, h2, bind_ok], m2⟩

/-- RFC 9293 sections 3.5.3 and 3.10.7.4 (`TcpSpec.receiveReset`), in the
states `receive_synchronized` runs in: a passive SYN-RECEIVED returns to
LISTEN (`return_to_listen`'s contract), an active one is refused, CLOSING
and LAST-ACK report the reset, TIME-WAIT closes, and the other
synchronized states report the error and the reset. -/
theorem receive_reset_of (W : World B S)
    (hRTL : ReturnToListenContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) :
    ReceiveResetContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER := by
  intro s a n t fx mid hin holds notSent room
  have rcvBound := hin.1.positions.rcvHigh
  have r := mid.body.tcb
  have hst := r.state
  have hp : s.tcb.passive = t.passive := r.passive
  unfold rules.TcpConnection.receive_reset
  cases h : s.tcb.state <;> rw [h] at hst <;> simp only [state] at hst <;>
    simp only [← hst, TcpSpec.holdsSequence] at holds notSent <;>
    simp only [TcpSpec.receiveReset, ← hst] at room ⊢
  -- SYN-RECEIVED
  case SynReceived =>
    rw [hp]
    cases hpv : t.passive
    · simp only [hpv, Bool.false_eq_true, ↓reduceIte] at room ⊢
      obtain ⟨s', h', m'⟩ := flush_fail_tell_mid W mid rcvBound .Refused .Reset (by simpa using room)
      exact ⟨s', h', by simpa [error, notice] using m'⟩
    · simp only [and_self, ↓reduceIte, List.append_nil]
      exact hRTL s a n t fx mid hin hst.symm
  -- CLOSED, PENDING, LISTEN and SYN-SENT are excluded; the synchronized
  -- states report a reset.
  all_goals first
    | exact absurd holds (by decide)
    | exact absurd rfl notSent
    | (obtain ⟨s', h', m'⟩ := flush_fail_tell_mid W mid rcvBound .Reset .Reset
          (by simpa using room)
       exact ⟨s', h', by simpa [error, notice] using m'⟩)
    | (obtain ⟨s', h', m'⟩ := flush_tell_mid W mid rcvBound .Reset (by simpa using room)
       exact ⟨s', h', by simpa [notice] using m'⟩)
    | (obtain ⟨s', h', m'⟩ := flush_tell_mid W mid rcvBound .Closed (by simpa using room)
       exact ⟨s', h', by simpa [notice] using m'⟩)

/-! ## The challenge ACK with the room its contract gives -/

/-- RFC 5961 section 7: `challenge_mid` with the room for the effect the
spec stages (`fx.length + (challenge t).2.length ≤ 24`), as the contracts
state room. A rate-limited challenge stages nothing and needs no room.
The same proof as `challenge_mid` (`Events/Challenge.lean`), which asks a
free place even when nothing is staged. -/
theorem challenge_room (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    (scale : t.receiveScale ≤ 14) (room : fx.length + (TcpSpec.challenge t).2.length ≤ 24) :
    ∃ s', rules.TcpConnection.challenge W.asRef W.asMut W.clone W.services s = ok s' ∧
      Mid W s' a (TcpSpec.challenge t).1 rel (fx ++ (TcpSpec.challenge t).2) := by
  have r := mid.body.tcb
  have hs := r.challengeStart
  have hi := r.challengeInterval
  have hc := r.challengeCount
  have hl := r.challengeLimit
  have hn := r.now
  obtain ⟨i, hi0, hiv⟩ := TableProofs.ok_of_spec (sub0_spec s.tcb.now s.tcb.challenge_start)
  have fresh : ((decide (s.tcb.challenge_start ≤ s.tcb.now)) &&
      (decide (s.tcb.challenge_interval ≤ i))) =
      decide (t.challengeStart + t.challengeInterval ≤ t.now) := by
    have a : (s.tcb.challenge_start ≤ s.tcb.now) ↔ s.tcb.challenge_start.val ≤ s.tcb.now.val :=
      Iff.rfl
    have b : (s.tcb.challenge_interval ≤ i) ↔ s.tcb.challenge_interval.val ≤ i.val := Iff.rfl
    by_cases h : t.challengeStart + t.challengeInterval ≤ t.now
    · have h' : @LE.le Nat instLENat (t.challengeStart + t.challengeInterval) t.now := h
      have h1 : s.tcb.challenge_start ≤ s.tcb.now := by rw [a]; omega
      have h2 : s.tcb.challenge_interval ≤ i := by rw [b, hiv]; omega
      simp [h, h1, h2]
    · have h' : ¬ @LE.le Nat instLENat (t.challengeStart + t.challengeInterval) t.now := h
      have h3 : ¬ (s.tcb.challenge_start ≤ s.tcb.now ∧ s.tcb.challenge_interval ≤ i) := by
        rw [a, b, hiv]; omega
      simp only [h, decide_false, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases h1 : s.tcb.challenge_start ≤ s.tcb.now
      · exact Or.inr fun h2 => h3 ⟨h1, h2⟩
      · exact Or.inl h1
  unfold rules.TcpConnection.challenge
  rw [hi0, bind_ok]
  by_cases hf : t.challengeStart + t.challengeInterval ≤ t.now
  · have hf' : (decide (s.tcb.challenge_start ≤ s.tcb.now) &&
        decide (s.tcb.challenge_interval ≤ i)) = true := by rw [fresh]; simpa using hf
    simp only [hf', ↓reduceIte, bind_ok]
    by_cases hlim : 0 < t.challengeLimit
    · have hl' : (0#u64 : U64) < s.tcb.challenge_limit := by
        show (0 : Nat) < s.tcb.challenge_limit.val; omega
      obtain ⟨one, hone, honev⟩ := TableProofs.ok_of_spec (U64.add_spec (x := 0#u64) (y := 1#u64)
        (by scalar_tac))
      simp only [hl', ↓reduceIte, hone, bind_ok]
      have room' : fx.length < 24 := by
        simp only [TcpSpec.challenge, hf, decide_true, ↓reduceIte, hlim,
          List.length_singleton] at room
        omega
      have r' : TcbRel { s.tcb with challenge_start := s.tcb.now, challenge_count := one }
          { t with challengeStart := t.now, challengeCount := 0 + 1 } :=
        { r with challengeStart := hn, challengeCount := by rw [honev]; rfl }
      have k : Keeps t { t with challengeStart := t.now, challengeCount := 0 + 1 } := by
        constructor <;> rfl
      obtain ⟨s', h, -, m⟩ :=
        emit_acknowledgment_mid W (mid_tcb mid r' k (SendShape.keep k rfl)) scale room'
      refine ⟨s', h, ?_⟩
      simp only [TcpSpec.challenge, hf, decide_true, ↓reduceIte, hlim]
      exact m
    · have hl' : ¬ (0#u64 : U64) < s.tcb.challenge_limit := by
        show ¬ (0 : Nat) < s.tcb.challenge_limit.val; omega
      simp only [hl', ↓reduceIte]
      have r' : TcbRel { s.tcb with challenge_start := s.tcb.now, challenge_count := 0#u64 }
          { t with challengeStart := t.now, challengeCount := 0 } :=
        { r with challengeStart := hn, challengeCount := rfl }
      have k : Keeps t { t with challengeStart := t.now, challengeCount := 0 } := by
        constructor <;> rfl
      refine ⟨_, rfl, ?_⟩
      simp only [TcpSpec.challenge, hf, decide_true, ↓reduceIte, hlim, List.append_nil]
      exact mid_tcb mid r' k (SendShape.keep k rfl)
  · have hf' : (decide (s.tcb.challenge_start ≤ s.tcb.now) &&
        decide (s.tcb.challenge_interval ≤ i)) = false := by rw [fresh]; simpa using hf
    simp only [hf', Bool.false_eq_true, ↓reduceIte, bind_ok]
    by_cases hlim : t.challengeCount < t.challengeLimit
    · have hl' : s.tcb.challenge_count < s.tcb.challenge_limit := by
        show s.tcb.challenge_count.val < s.tcb.challenge_limit.val; omega
      obtain ⟨c1, hc1, hc1v⟩ := TableProofs.ok_of_spec
        (U64.add_spec (x := s.tcb.challenge_count) (y := 1#u64) (by scalar_tac))
      simp only [hl', ↓reduceIte, hc1, bind_ok]
      have room' : fx.length < 24 := by
        simp only [TcpSpec.challenge, hf, decide_false, Bool.false_eq_true, ↓reduceIte, hlim,
          List.length_singleton] at room
        omega
      have r' : TcbRel { s.tcb with challenge_start := s.tcb.challenge_start, challenge_count := c1 }
          { t with challengeStart := t.challengeStart, challengeCount := t.challengeCount + 1 } :=
        { r with challengeCount := by rw [hc1v, hc]; rfl }
      have k : Keeps t
          { t with challengeStart := t.challengeStart, challengeCount := t.challengeCount + 1 } := by
        constructor <;> rfl
      obtain ⟨s', h, -, m⟩ :=
        emit_acknowledgment_mid W (mid_tcb mid r' k (SendShape.keep k rfl)) scale room'
      refine ⟨s', h, ?_⟩
      simp only [TcpSpec.challenge, hf, decide_false, Bool.false_eq_true, ↓reduceIte, hlim]
      exact m
    · have hl' : ¬ s.tcb.challenge_count < s.tcb.challenge_limit := by
        show ¬ s.tcb.challenge_count.val < s.tcb.challenge_limit.val; omega
      simp only [hl', ↓reduceIte]
      let tc := s.tcb
      have r' : TcbRel
          { tc with challenge_start := tc.challenge_start, challenge_count := tc.challenge_count }
          { t with challengeStart := t.challengeStart, challengeCount := t.challengeCount } := r
      have k : Keeps t
          { t with challengeStart := t.challengeStart, challengeCount := t.challengeCount } := by
        constructor <;> rfl
      refine ⟨_, rfl, ?_⟩
      simp only [TcpSpec.challenge, hf, decide_false, Bool.false_eq_true, ↓reduceIte, hlim,
        List.append_nil]
      exact mid_tcb mid r' k (SendShape.keep k rfl)

/-! ## The acknowledgment with the room its contract gives -/

/-- RFC 9293 section 3.8.6.3 (`TcpSpec.acknowledge`): `acknowledge_mid`
(`Receive/AckNeed.lean`) with the room for the effect the spec stages, as
the contracts state room. No need, or a delayed one, stages nothing and
needs no room. -/
theorem acknowledge_room (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    (pos : Positions t) (need : rules.AckNeed)
    (room : fx.length + (TcpSpec.acknowledge t (choice s.choice) (ackNeed need)).2.length ≤ 24) :
    ∃ s', rules.TcpConnection.acknowledge W.asRef W.asMut W.clone W.services s need = ok s' ∧
      Mid W s' a (TcpSpec.acknowledge t (choice s.choice) (ackNeed need)).1 rel
        (fx ++ (TcpSpec.acknowledge t (choice s.choice) (ackNeed need)).2) := by
  by_cases h : fx.length < 24
  · exact acknowledge_mid W mid pos h need
  have r := mid.body.tcb
  cases need with
  | None =>
    refine ⟨s, rfl, ?_⟩
    simpa [ackNeed, TcpSpec.acknowledge] using mid
  | Immediate =>
    simp [ackNeed, TcpSpec.acknowledge] at room
    omega
  | Delayable =>
    unfold rules.TcpConnection.acknowledge
    cases hd : s.choice.ack_delay with
    | none =>
      have e : (choice s.choice).ackDelay = none := by simp [choice, hd]
      simp [ackNeed, TcpSpec.acknowledge, e] at room
      omega
    | some d =>
      have e : (choice s.choice).ackDelay = some d.val := by simp [choice, hd]
      obtain ⟨cur, hcur, hcv⟩ := deadline_spec s.tcb control.ACK_DUE
      have hrow : cur.map (·.val) = t.ackDue.map (min · far) := by
        rw [hcv]; exact r.ackDue
      simp only [hcur, bind_ok]
      cases hc : cur with
      | some x =>
        have hs : ∃ y, t.ackDue = some y := by
          rw [hc] at hrow
          cases h : t.ackDue with
          | none => rw [h] at hrow; cases hrow
          | some y => exact ⟨y, rfl⟩
        obtain ⟨y, hy⟩ := hs
        refine ⟨s, by simp [core.option.Option.is_none], ?_⟩
        have keep : t.ackDue.or (some (t.now + d.val)) = t.ackDue := by rw [hy]; rfl
        simp only [ackNeed, TcpSpec.acknowledge, e, keep, List.append_nil]
        exact mid
      | none =>
        have hn : t.ackDue = none := by
          rw [hc] at hrow
          cases h : t.ackDue with
          | none => rfl
          | some y => rw [h] at hrow; cases hrow
        obtain ⟨u, hu, huv⟩ := later_spec s.tcb.now d
        obtain ⟨tt, hset, inv, rows⟩ := set_deadline_spec s.tcb r.table control.ACK_DUE
          (by rw [ack_due_val]; omega) (some u)
        refine ⟨{ s with tcb := { s.tcb with timers := tt } }, ?_, ?_⟩
        · simp [core.option.Option.is_none, hu, hset]
        · have now : s.tcb.now.val = t.now := r.now
          have r' : TcbRel { s.tcb with timers := tt } { t with ackDue := some (t.now + d.val) } :=
            { r with
              table := inv
              pending := by
                have h := r.pending
                unfold storedRow row at h ⊢
                rw [pending_val] at h ⊢
                rw [rows, ack_due_val]; exact h
              application := by
                have h := r.application
                unfold storedRow row at h ⊢
                rw [application_val] at h ⊢
                rw [rows, ack_due_val]; exact h
              timeWait := by
                have h := r.timeWait
                unfold storedRow row at h ⊢
                rw [time_wait_val] at h ⊢
                rw [rows, ack_due_val]; exact h
              retransmit := by
                have h := r.retransmit
                unfold storedRow row at h ⊢
                rw [retransmit_val] at h ⊢
                rw [rows, ack_due_val]; exact h
              ackDue := by
                unfold storedRow row
                rw [rows]
                simp [ack_due_val, huv, now]
              probe := by
                have h := r.probe
                unfold storedRow row at h ⊢
                rw [probe_val] at h ⊢
                rw [rows, ack_due_val]; exact h
              override := by
                have h := r.override
                unfold storedRow row at h ⊢
                rw [override_val] at h ⊢
                rw [rows, ack_due_val]; exact h
              keep := by
                have h := r.keep
                unfold storedRow row at h ⊢
                rw [keep_val] at h ⊢
                rw [rows, ack_due_val]; exact h }
          simp only [ackNeed, TcpSpec.acknowledge, e, hn, Option.none_or, List.append_nil]
          have k : Keeps t { t with ackDue := some (t.now + d.val) } := by constructor <;> rfl
          exact mid_tcb mid r' k (SendShape.keep k rfl)

/-! ## `complete_ack` -/

/-- A branch taken. -/
theorem if_holds {α : Sort _} {c : Prop} [Decidable c] {x y : α} (h : c) :
    (if c then x else y) = x := by
  simp [h]

/-- A branch not taken. -/
theorem if_fails {α : Sort _} {c : Prop} [Decidable c] {x y : α} (h : ¬c) :
    (if c then x else y) = y := by
  simp [h]

/-- Retransmitting the head of the queue keeps the retained SYN. -/
theorem retransmitHead_rt (u : TcpSpec.Tcb) :
    (TcpSpec.retransmitHead u).1.retainedSyn = u.retainedSyn := by
  unfold TcpSpec.retransmitHead
  split
  · rfl
  · dsimp only
    split_ifs <;> rfl

/-- Sending a FIN keeps the retained SYN. -/
theorem sendFin_rt (u : TcpSpec.Tcb) : (TcpSpec.sendFin u).1.retainedSyn = u.retainedSyn := by
  unfold TcpSpec.sendFin
  split <;> rfl

/-- Sending new data keeps the retained SYN. -/
theorem dispatch_rt (u : TcpSpec.Tcb) (c : TcpSpec.Choice) (count : Nat) :
    (TcpSpec.dispatch u c count).1.retainedSyn = u.retainedSyn := by
  unfold TcpSpec.dispatch
  dsimp only
  split
  · rw [sendFin_rt]
  · rw [sendFin_rt]

/-- Our FIN acknowledged keeps the retained SYN, except in LAST-ACK, where
the connection is flushed (RFC 9293 section 3.10.7.4). -/
theorem ackFin_rt (t : TcpSpec.Tcb) (ack : Int) (u : TcpSpec.Tcb) (h : t.state ≠ .lastAck) :
    (TcpSpec.ackFin t ack u).retainedSyn = u.retainedSyn := by
  unfold TcpSpec.ackFin
  split
  · split
    all_goals first
      | rfl
      | (rename_i hs; exact absurd hs h)
  · rfl

/-- An acceptable ACK outside LAST-ACK keeps the retained SYN. -/
theorem receiveAck_rt (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (p : TcpSpec.Segment) (ack : Int)
    (h : t.state ≠ .lastAck) : (TcpSpec.receiveAck t c p ack).1.retainedSyn = t.retainedSyn := by
  have ha : (TcpSpec.reactEcn t (TcpSpec.ackAdvance t c p ack) p).retainedSyn = t.retainedSyn :=
    (congrArg TcpSpec.SendReach.SV.retained
      (TcpSpec.SendReach.reactEcn_view t (TcpSpec.ackAdvance t c p ack) p)).trans
      (TcpSpec.SendReach.ackAdvance_rt t c p ack)
  have hw := congrArg TcpSpec.SendReach.SV.retained
    (TcpSpec.SendReach.ackWindow_view t p ack (TcpSpec.reactEcn t (TcpSpec.ackAdvance t c p ack) p))
  have hu : (TcpSpec.ackFin t ack (TcpSpec.ackWindow t p ack
      (TcpSpec.reactEcn t (TcpSpec.ackAdvance t c p ack) p))).retainedSyn = t.retainedSyn :=
    (ackFin_rt _ _ _ h).trans (hw.trans ha)
  unfold TcpSpec.receiveAck
  extract_lets advanced u effects result
  have hres : result.1.retainedSyn = t.retainedSyn := by
    simp only [result]
    split
    · rw [retransmitHead_rt]; exact hu
    · exact hu
  split
  · dsimp only
    rw [dispatch_rt]
    exact hres
  · exact hres

/-- The state the handshake's end gives: SYN-RECEIVED moves to ESTABLISHED,
or to FIN-WAIT-1 when a CLOSE is queued (RFC 9293 section 3.10.7.4). -/
theorem startedOf_state (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (p : TcpSpec.Segment) (ack : Int) :
    (TcpSpec.Work.startedOf t c p ack).state =
      if t.state = .synReceived then (if t.closeQueued then .finWaitOne else .established)
      else t.state := by
  have hs : (TcpSpec.ackStart t c ack).state =
      if t.state = .synReceived then (if t.closeQueued then .finWaitOne else .established)
      else t.state := by
    unfold TcpSpec.ackStart
    dsimp only
    by_cases hk : TcpSpec.completes t ack
    · rw [if_holds hk, TcpSpec.SendReach.finishHandshake_state]
      split_ifs <;> rfl
    · rw [if_fails hk]
      split_ifs <;> rfl
  have e : (TcpSpec.Work.startedOf t c p ack).state = (TcpSpec.ackStart t c ack).state := by
    unfold TcpSpec.Work.startedOf
    split <;> rfl
  rw [e]
  exact hs

/-- The handshake's end keeps the retained SYN and what `Fresh` reads. -/
theorem startedOf_keeps (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (p : TcpSpec.Segment) (ack : Int) :
    (TcpSpec.Work.startedOf t c p ack).retainedSyn = t.retainedSyn ∧
      (TcpSpec.Work.startedOf t c p ack).tsHistory = t.tsHistory ∧
      (TcpSpec.Work.startedOf t c p ack).sndUna = t.sndUna ∧
      (TcpSpec.Work.startedOf t c p ack).sndNext = t.sndNext := by
  have hs : (TcpSpec.ackStart t c ack).retainedSyn = t.retainedSyn ∧
      (TcpSpec.ackStart t c ack).tsHistory = t.tsHistory ∧
      (TcpSpec.ackStart t c ack).sndUna = t.sndUna ∧
      (TcpSpec.ackStart t c ack).sndNext = t.sndNext := by
    unfold TcpSpec.ackStart TcpSpec.finishHandshake
    dsimp only
    split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
  unfold TcpSpec.Work.startedOf
  split_ifs
  · exact hs
  · exact hs

/-- `completeAck` with its started TCB named (`TcpSpec.Work.startedOf`). -/
theorem completeAck_eq (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (p : TcpSpec.Segment) (ack : Int) :
    TcpSpec.completeAck t c p ack =
      ((TcpSpec.acknowledge
          (TcpSpec.receiveData
            (TcpSpec.retainedData t ack (TcpSpec.receiveAck (TcpSpec.Work.startedOf t c p ack) c p ack).1).1
            p).1 c
          ((TcpSpec.retainedData t ack
              (TcpSpec.receiveAck (TcpSpec.Work.startedOf t c p ack) c p ack).1).2.2.join
            (TcpSpec.receiveData
              (TcpSpec.retainedData t ack
                (TcpSpec.receiveAck (TcpSpec.Work.startedOf t c p ack) c p ack).1).1 p).2.2)).1,
        (if TcpSpec.completes t ack then [TcpSpec.Effect.established] else []) ++
          (TcpSpec.receiveAck (TcpSpec.Work.startedOf t c p ack) c p ack).2 ++
          (TcpSpec.retainedData t ack
            (TcpSpec.receiveAck (TcpSpec.Work.startedOf t c p ack) c p ack).1).2.1 ++
          (TcpSpec.receiveData
            (TcpSpec.retainedData t ack
              (TcpSpec.receiveAck (TcpSpec.Work.startedOf t c p ack) c p ack).1).1 p).2.1 ++
          (TcpSpec.acknowledge
            (TcpSpec.receiveData
              (TcpSpec.retainedData t ack
                (TcpSpec.receiveAck (TcpSpec.Work.startedOf t c p ack) c p ack).1).1 p).1 c
            ((TcpSpec.retainedData t ack
                (TcpSpec.receiveAck (TcpSpec.Work.startedOf t c p ack) c p ack).1).2.2.join
              (TcpSpec.receiveData
                (TcpSpec.retainedData t ack
                  (TcpSpec.receiveAck (TcpSpec.Work.startedOf t c p ack) c p ack).1).1 p).2.2)).2,
        decide (t.sndUna ≤ ack ∧ ack ≤ t.sndNext ∧
          ((TcpSpec.receiveAck (TcpSpec.Work.startedOf t c p ack) c p ack).1.sndUna +
              ((TcpSpec.receiveAck (TcpSpec.Work.startedOf t c p ack) c p ack).1.sndWindow : Int) <
            (TcpSpec.receiveAck (TcpSpec.Work.startedOf t c p ack) c p ack).1.sndNext ∨
          (TcpSpec.receiveAck (TcpSpec.Work.startedOf t c p ack) c p ack).1.sndWindow = 0))) := rfl

/-- A TCB with no retained SYN is its own clearing. -/
theorem clear_retained_none (x : TcpSpec.Tcb) (h : x.retainedSyn = none) :
    { x with retainedSyn := none } = x := by
  cases x
  simp only at h
  simp [h]

/-- The retained SYN taken out of the engine (`Option::take`): the spec's
is cleared with it. -/
theorem mid_clear_retained {W : World B S}
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx) :
    Mid W { s with retained_syn := none } a { t with retainedSyn := none } rel fx := by
  have b := mid.body
  have o := mid.outlets
  have f := mid.frame
  have w := b.window
  have bd := b.board
  obtain ⟨base, text, rv, sv, hu, hu2, htext, c⟩ := b.send
  exact
    { body :=
        { tcb := { b.tcb with }
          window := ⟨w.shape, w.runs, w.next, w.ready, w.held⟩
          send := ⟨base, text, rv, sv, hu, hu2, htext, ⟨c.cursor, c.packed, c.fin, c.quiet⟩⟩
          gather := b.gather
          board := ⟨bd.words, bd.span, bd.una, bd.marked, bd.clear, bd.count⟩
          deferredLen := b.deferredLen
          deferredFull := b.deferredFull
          deferred := b.deferred
          deferredExact := b.deferredExact
          retained := rfl
          retainedExact := fun _ h => by cases h
          retainedFormed := fun _ h => by cases h
          options := b.options
          sentCapacity := b.sentCapacity
          clock := b.clock
          recvFits := b.recvFits
          sackFits := b.sackFits }
      outlets := ⟨o.ip, o.user⟩
      frame := ⟨f.pair, f.ipCapacity, f.userCapacity, f.batchReserve, f.choice, f.serves,
        f.recv, f.deferFits⟩
      staged := mid.staged
      releasing := mid.releasing
      released := mid.released
      owed := mid.owed }

/-- RFC 9293 section 3.10.7.4: an acceptable ACK moves SYN-RECEIVED to
ESTABLISHED, or to FIN-WAIT-1 when a CLOSE is queued. No field `Body`
reads besides the state changes, and both states hold sequence space. -/
theorem enter_opened_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {fx : List TcpSpec.Effect} (mid : Mid W s a t [] fx)
    (hs : t.state = .synReceived) (st : types.State)
    (hst : state st = if t.closeQueued then .finWaitOne else .established) :
    Mid W { s with tcb := { s.tcb with state := st } } a
      { t with state := if t.closeQueued then .finWaitOne else .established } [] fx := by
  have r := mid.body.tcb
  have r' : TcbRel { s.tcb with state := st }
      { t with state := if t.closeQueued then .finWaitOne else .established } :=
    { r with state := hst, rtt := RttRel.leave r.rtt }
  have k : Keeps t { t with state := if t.closeQueued then .finWaitOne else .established } := by
    constructor <;> rfl
  refine mid_tcb mid r' k (SendShape.keep k ?_)
  dsimp only
  rw [hs]
  split <;> rfl

/-- RFC 9293 section 3.10.7.4: in SYN-RECEIVED the ACK that completes the
handshake also sets the send window from the segment (SND.WND, SND.WL1,
SND.WL2) and the largest window seen. No field `Body` reads besides
`TcbRel` changes. -/
theorem take_window_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {fx : List TcpSpec.Effect} (mid : Mid W s a t [] fx)
    (offered sq ack mw : U64) (wnd mx : Nat) (wl1 : Int)
    (ho : offered.val = wnd) (hm : mw.val = mx) (hq : rpos sq wl1) :
    Mid W
      { s with
        tcb := { s.tcb with
          snd_window := offered
          snd_wl1 := sq
          snd_wl2 := ack
          max_window := mw } } a
      { t with sndWindow := wnd, maxWindow := mx, sndWl1 := wl1, sndWl2 := (ack.val : Int) }
      [] fx := by
  have r := mid.body.tcb
  have r' : TcbRel
      { s.tcb with
        snd_window := offered
        snd_wl1 := sq
        snd_wl2 := ack
        max_window := mw }
      { t with sndWindow := wnd, maxWindow := mx, sndWl1 := wl1, sndWl2 := (ack.val : Int) } :=
    { r with sndWindow := ho, sndWl1 := hq, sndWl2 := rfl, maxWindow := hm }
  have k : Keeps t
      { t with sndWindow := wnd, maxWindow := mx, sndWl1 := wl1, sndWl2 := (ack.val : Int) } := by
    constructor <;> rfl
  exact mid_tcb mid r' k (SendShape.keep k rfl)

/-- The handshake's end leaves the send scale, so the window a segment
offers reads the same from it. -/
theorem offeredWindow_ackStart (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (ack : Int)
    (p : TcpSpec.Segment) :
    TcpSpec.offeredWindow (TcpSpec.ackStart t c ack) p = TcpSpec.offeredWindow t p := by
  have h : (TcpSpec.ackStart t c ack).sendScale = t.sendScale := by
    unfold TcpSpec.ackStart TcpSpec.finishHandshake
    dsimp only
    split_ifs <;> rfl
  unfold TcpSpec.offeredWindow
  rw [h]

/-- The handshake's end leaves SND.UNA, SND.NXT, the timestamp records and
the retained SYN where they were, and enters no state but ESTABLISHED or
FIN-WAIT-1 from SYN-RECEIVED. -/
theorem startedOf_holds (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (p : TcpSpec.Segment) (ack : Int)
    (holds : TcpSpec.holdsSequence t.state = true) (notSent : t.state ≠ .synSent) :
    TcpSpec.holdsSequence (TcpSpec.Work.startedOf t c p ack).state = true ∧
      (TcpSpec.Work.startedOf t c p ack).state ≠ .synSent := by
  rw [startedOf_state]
  by_cases h : t.state = .synReceived
  · rw [if_holds h]
    split <;> exact ⟨rfl, by decide⟩
  · rw [if_fails h]
    exact ⟨holds, notSent⟩

/-- The end of the handshake and the window SYN-RECEIVED takes grow no
word: `finishHandshake` sets cwnd to at most one MSS. -/
theorem startedOf_grows (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (p : TcpSpec.Segment) (ack : Int)
    (mss : t.congestion.mss ≤ 65535) : t.Grows 0 (TcpSpec.Work.startedOf t c p ack) := by
  unfold TcpSpec.Work.startedOf
  split
  · exact (TcpSpec.ackStart_grows t c ack mss).then
      (TcpSpec.Tcb.Grows.of_same rfl (TcpSpec.Tcb.HeadLe.same (Or.inl rfl)) rfl)
  · exact TcpSpec.ackStart_grows t c ack mss

/-- RFC 9293 section 3.10.7.4, steps five to eight for an acceptable ACK
(`TcpSpec.completeAck`): SYN-RECEIVED moves to ESTABLISHED or FIN-WAIT-1;
the ACK of our SYN ends the handshake (`finish_handshake`) and tells the
user; in SYN-RECEIVED the send window comes from the segment; then the ACK
(`receive_ack`), the text of the retained SYN (`receive_data` on the SYN
taken out), the segment's own text, and one acknowledgment for both
(`acknowledge`). The Bool is the window probe's refresh (MUST-37). Over
`ReceiveAckContract`; `receive_data_of` is used directly. -/
theorem complete_ack_of (W : World B S)
    (hRK : ReceiveAckContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) :
    CompleteAckContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER := by
  intro s a n t fx p ack mid hin room4 near holds notSent clip fresh room
  have r := mid.body.tcb
  have pos := hin.1.positions
  have hc : choice s.choice = a.choice := mid.frame.choice
  have hst := r.state
  have hu : (s.tcb.snd_una.val : Int) = t.sndUna := r.sndUna
  have hn : (s.tcb.snd_next.val : Int) = t.sndNext := r.sndNext
  obtain ⟨b, hb, hbv⟩ := syn_awaited_of W s a n t fx mid hin
  obtain ⟨sq, hsq, hsqv⟩ := rcv_lift_rpos_spec W s r ⟨pos.base, pos.rcvHigh⟩ p.seq
  have hcomp : (b && decide (s.tcb.snd_una < ack)) = true ↔
      TcpSpec.completes t (ack.val : Int) := by
    rw [Bool.and_eq_true, hbv, decide_eq_true_iff]
    have e : s.tcb.snd_una < ack ↔ s.tcb.snd_una.val < ack.val := Iff.rfl
    rw [e]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
  have hsr : decide (state s.tcb.state = state .SynReceived) = decide (t.state = .synReceived) := by
    rw [hst]; rfl
  -- The TCB the handshake's end gives, and what it keeps.
  have hkeep := startedOf_keeps t a.choice (segment W.view p) (ack.val : Int)
  have ⟨holds1, notSent1⟩ := startedOf_holds t a.choice (segment W.view p) (ack.val : Int)
    holds notSent
  obtain ⟨S0, Y0, D0, side0⟩ := hin.2
  have ins1 : Inside a.choice (n + 1) (TcpSpec.Work.startedOf t a.choice (segment W.view p) ack.val) :=
    ⟨TcpSpec.startedOf_inner _ _ hin.1 (by omega) holds notSent,
      S0, Y0, D0, TcpSpec.startedOf_side t a.choice _ _ side0⟩
  have fresh1 : Fresh (TcpSpec.Work.startedOf t a.choice (segment W.view p) ack.val) := by
    intro h hh hle
    rw [hkeep.2.1] at hh
    rw [hkeep.2.2.1] at hle ⊢
    rw [hkeep.2.2.2]
    exact fresh h hh hle
  -- Stage one: the state, and the end of the handshake (`ackStart`).
  obtain ⟨st, hst1, s1, hs1, m1⟩ : ∃ st,
      (if decide (state s.tcb.state = state .SynReceived) then
          (if s.tcb.close_queued then ok types.State.FinWaitOne else ok types.State.Established)
        else ok s.tcb.state) = ok st ∧
      ∃ s1, (if (b && decide (s.tcb.snd_una < ack)) then
            rules.TcpConnection.finish_handshake W.asRef W.asMut W.clone W.services
              { s with tcb := { s.tcb with state := st } }
          else ok { s with tcb := { s.tcb with state := st } }) = ok s1 ∧
        Mid W s1 a (TcpSpec.ackStart t a.choice ack.val) [] fx := by
    -- The state SYN-RECEIVED leaves for, and the relation in it.
    obtain ⟨st, hst1, m0⟩ : ∃ st,
        (if decide (state s.tcb.state = state .SynReceived) then
            (if s.tcb.close_queued then ok types.State.FinWaitOne else ok types.State.Established)
          else ok s.tcb.state) = ok st ∧
        Mid W { s with tcb := { s.tcb with state := st } } a
          (if t.state = .synReceived then
            { t with state := if t.closeQueued then .finWaitOne else .established } else t) [] fx := by
      rw [hsr]
      by_cases hs : t.state = .synReceived
      · rw [if_holds (by simpa using hs), r.closeQueued, if_holds hs]
        refine ⟨if t.closeQueued then types.State.FinWaitOne else types.State.Established,
          by split <;> rfl, enter_opened_mid W mid hs _ (by split <;> rfl)⟩
      · rw [if_fails (by simpa using hs), if_fails hs]
        exact ⟨s.tcb.state, rfl, mid⟩
    refine ⟨st, hst1, ?_⟩
    unfold TcpSpec.ackStart
    dsimp only
    by_cases hk : TcpSpec.completes t (ack.val : Int)
    · rw [if_holds (hcomp.mpr hk), if_holds hk]
      obtain ⟨s1, h1, m1⟩ := finish_handshake_mid W m0
      exact ⟨s1, h1, m1⟩
    · rw [if_fails (mt hcomp.mp hk), if_fails hk]
      exact ⟨_, rfl, m0⟩
  -- Stage two: in SYN-RECEIVED the window from the segment.
  obtain ⟨s2, hs2, m2⟩ : ∃ s2,
      (if decide (state s.tcb.state = state .SynReceived) then
          (do
            let offered ← rules.TcpConnection.offered_window W.asRef W.asMut W.clone W.services s1 p
            let i ← control.max64 s.tcb.max_window offered
            ok
              { s1 with
                tcb := { s1.tcb with
                  snd_window := offered
                  snd_wl1 := sq
                  snd_wl2 := ack
                  max_window := i } })
        else ok s1) = ok s2 ∧
      Mid W s2 a (TcpSpec.Work.startedOf t a.choice (segment W.view p) ack.val) [] fx := by
    rw [hsr]
    unfold TcpSpec.Work.startedOf
    by_cases hs : t.state = .synReceived
    · rw [if_holds (by simpa using hs), if_holds hs]
      obtain ⟨o, ho, hov⟩ := offered_window_spec W s1 m1.body.tcb p
      obtain ⟨mw, hmw, hmwv⟩ := TableProofs.ok_of_spec (max64_spec s.tcb.max_window o)
      refine ⟨_, by simp only [ho, hmw, bind_ok]; rfl, ?_⟩
      exact take_window_mid W m1 o sq ack mw (TcpSpec.offeredWindow t (segment W.view p))
        (max t.maxWindow (TcpSpec.offeredWindow t (segment W.view p))) _
        (by rw [hov, offeredWindow_ackStart])
        (by rw [hmwv, hov, offeredWindow_ackStart, r.maxWindow]) hsqv
    · rw [if_fails (by simpa using hs), if_fails hs]
      exact ⟨s1, rfl, m1⟩
  -- Stage three: the user hears the connection is established.
  have hroom := room
  rw [completeAck_eq] at hroom
  simp only [List.length_append] at hroom
  obtain ⟨s3, hs3, m3⟩ : ∃ s3,
      (if (b && decide (s.tcb.snd_una < ack)) then
          rules.TcpConnection.tell W.asRef W.asMut W.clone W.services s2 types.Notice.Established
        else ok s2) = ok s3 ∧
      Mid W s3 a (TcpSpec.Work.startedOf t a.choice (segment W.view p) ack.val) []
        (fx ++ if TcpSpec.completes t (ack.val : Int) then [TcpSpec.Effect.established] else []) := by
    by_cases hk : TcpSpec.completes t (ack.val : Int)
    · rw [if_holds (hcomp.mpr hk)]
      rw [if_holds hk] at hroom ⊢
      obtain ⟨s3, h3, -, m3⟩ := tell_mid W m2 types.Notice.Established
        (by simp at hroom; omega)
      exact ⟨s3, h3, by simpa [notice] using m3⟩
    · rw [if_fails (mt hcomp.mp hk), if_fails hk]
      exact ⟨s2, rfl, by simpa using m2⟩
  -- Stage four: the ACK (`receive_ack`).
  obtain ⟨s4, hs4, m4⟩ := hRK s3 a (n + 1) _ _ p ack m3 ins1 (by omega)
    ((startedOf_grows t a.choice (segment W.view p) ack.val hin.1.sendFacts.1.1.1).near near)
    clip.2 fresh1 holds1
    notSent1 (by simp only [List.length_append] at hroom ⊢; omega)
  have iu := TcpSpec.receiveAck_inner (segment W.view p) (ack.val : Int) ins1.1 (by omega)
  have su := (TcpSpec.SendReach.receiveAck_side _ a.choice (segment W.view p) (ack.val : Int)
    (TcpSpec.startedOf_side t a.choice (segment W.view p) (ack.val : Int) side0) holds1 notSent1).1
  have r4 := m4.body.tcb
  have hu4 : (s4.tcb.snd_una.val : Int) = _ := r4.sndUna
  have hn4 : (s4.tcb.snd_next.val : Int) = _ := r4.sndNext
  have hw4 : s4.tcb.snd_window.val = _ := r4.sndWindow
  have sw4 := iu.positions.sendWindow
  obtain ⟨i, hi, hiv⟩ := add_ok s4.tcb.snd_una s4.tcb.snd_window (by
    have : ((s4.tcb.snd_una.val + s4.tcb.snd_window.val : Nat) : Int) < 2 ^ 64 := by
      push_cast; rw [hu4, hw4]; exact sw4
    exact_mod_cast this)
  -- What the ACK leaves of the retained SYN: the started TCB is not LAST-ACK
  -- when the handshake completes (our SYN is awaited only in SYN-RECEIVED,
  -- FIN-WAIT-1 and CLOSING).
  have hret : TcpSpec.completes t (ack.val : Int) →
      (TcpSpec.receiveAck (TcpSpec.Work.startedOf t a.choice (segment W.view p) ack.val)
        a.choice (segment W.view p) ack.val).1.retainedSyn = t.retainedSyn := by
    intro hk
    have hnl : (TcpSpec.Work.startedOf t a.choice (segment W.view p) ack.val).state ≠
        .lastAck := by
      rw [startedOf_state]
      rcases hk.1 with h | ⟨h | h, -⟩
      · rw [if_holds h]
        split <;> decide
      · rw [if_fails (by rw [h]; decide), h]
        decide
      · rw [if_fails (by rw [h]; decide), h]
        decide
    exact (receiveAck_rt _ _ _ _ hnl).trans hkeep.1
  have hbr := m4.body.retained
  -- Name the TCBs the spec passes along.
  rw [completeAck_eq]
  set U := TcpSpec.receiveAck (TcpSpec.Work.startedOf t a.choice (segment W.view p) ack.val)
    a.choice (segment W.view p) ack.val with hU
  set R := TcpSpec.retainedData t ack.val U.1 with hR
  set V := TcpSpec.receiveData R.1 (segment W.view p) with hV
  set E : List TcpSpec.Effect :=
    if TcpSpec.completes t (ack.val : Int) then [TcpSpec.Effect.established] else [] with hE
  have iR : TcpSpec.Inner a.choice (n + 3) R.1 := TcpSpec.retainedData_inner t _ iu (by omega)
  have sR := (TcpSpec.SendReach.retainedData_side t ack.val U.1 su).1
  -- The window probe's refresh (MUST-37).
  have hbool : (decide (s.tcb.snd_una ≤ ack) && decide (ack ≤ s.tcb.snd_next) &&
      (decide (i < s4.tcb.snd_next) || decide (s4.tcb.snd_window = 0#u64))) =
      decide (t.sndUna ≤ (ack.val : Int) ∧ (ack.val : Int) ≤ t.sndNext ∧
        (U.1.sndUna + (U.1.sndWindow : Int) < U.1.sndNext ∨ U.1.sndWindow = 0)) := by
    have e1 : s.tcb.snd_una ≤ ack ↔ s.tcb.snd_una.val ≤ ack.val := Iff.rfl
    have e2 : ack ≤ s.tcb.snd_next ↔ ack.val ≤ s.tcb.snd_next.val := Iff.rfl
    have e3 : i < s4.tcb.snd_next ↔ i.val < s4.tcb.snd_next.val := Iff.rfl
    have e4 : s4.tcb.snd_window = 0#u64 ↔ s4.tcb.snd_window.val = 0 :=
      ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff, e1, e2, e3, e4]
    have hiv' : (i.val : Int) = s4.tcb.snd_una.val + s4.tcb.snd_window.val := by
      exact_mod_cast hiv
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨by omega, by omega, ?_⟩
      rcases h3 with h3 | h3
      · left; omega
      · right; omega
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rcases h3 with h3 | h3
      · left; omega
      · right; omega
  -- The segment's own text and the one acknowledgment, after the retained
  -- SYN's text (or nothing).
  have tail : ∀ (s5 : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
      (nd5 : rules.AckNeed), Mid W s5 a R.1 [] (fx ++ E ++ U.2 ++ R.2.1) →
      ackNeed nd5 = R.2.2 →
      ∃ cur s6 z s7,
        rules.TcpConnection.receive_data W.asRef W.asMut W.clone W.services s5 p = ok (cur, s6) ∧
        rules.join nd5 cur = ok z ∧
        rules.TcpConnection.acknowledge W.asRef W.asMut W.clone W.services s6 z = ok s7 ∧
        Mid W s7 a (TcpSpec.acknowledge V.1 a.choice (R.2.2.join V.2.2)).1 []
          (fx ++ (E ++ U.2 ++ R.2.1 ++ V.2.1 ++
            (TcpSpec.acknowledge V.1 a.choice (R.2.2.join V.2.2)).2)) := by
    intro s5 nd5 m5 hnd5
    obtain ⟨cur, s6, h6, hcur, m6⟩ := receive_data_of W s5 a (n + 3) R.1 _ p m5
      ⟨iR, S0, Y0, D0, sR⟩ (by omega) clip (by rw [← hV]; simp only [List.length_append]; omega)
    obtain ⟨z, hz, hzv⟩ := join_spec nd5 cur
    have hch : choice s6.choice = a.choice := m6.frame.choice
    have pos6 := (TcpSpec.receiveData_inner (segment W.view p) iR (by omega)).positions
    have hzr : ackNeed z = R.2.2.join V.2.2 := by rw [hzv, hnd5, hcur]
    obtain ⟨s7, h7, m7⟩ := acknowledge_room W m6 pos6 z
      (by rw [hch, hzr, ← hV]; simp only [List.length_append]; omega)
    rw [hch, hzr] at m7
    exact ⟨cur, s6, z, s7, h6, hz, h7, by simpa only [List.append_assoc] using m7⟩
  unfold rules.TcpConnection.complete_ack
  simp only [hb, state_eq_spec, hsq, bind_ok, hst1, hs1, hs2, hs3, hs4, hi]
  by_cases hk : TcpSpec.completes t (ack.val : Int)
  · rw [if_holds (hcomp.mpr hk)]
    have ht := hret hk
    cases hrs : s4.retained_syn with
    | none =>
      have hun : U.1.retainedSyn = none := by rw [hbr, hrs]; rfl
      have hRv : R = (U.1, [], TcpSpec.AckNeed.none) := by
        rw [hR]
        unfold TcpSpec.retainedData
        rw [if_holds hk, ← ht, hun]
      have m5 := mid_clear_retained m4
      rw [clear_retained_none _ hun] at m5
      obtain ⟨cur, s6, z, s7, h6, hz, h7, m7⟩ := tail { s4 with retained_syn := none } .None
        (by rw [hRv]; simpa using m5) (by rw [hRv]; rfl)
      refine ⟨s7, ?_, m7⟩
      simp only [core.option.Option.take]
      conv_lhs => arg 1; change ok ({ s4 with retained_syn := none }, rules.AckNeed.None)
      rw [bind_pair_ok rfl, bind_pair_ok h6, hz, bind_ok, h7, bind_ok, hbool]
    | some syn =>
      have hts : t.retainedSyn = some (segment W.view syn) := by rw [← ht, hbr, hrs]; rfl
      have hRv : R = TcpSpec.receiveData { U.1 with retainedSyn := none } (segment W.view syn) := by
        rw [hR]
        unfold TcpSpec.retainedData
        rw [if_holds hk, hts]
      have clipSyn : Clipped W.view syn :=
        ⟨m4.body.retainedFormed syn hrs,
          m4.body.retainedExact syn hrs⟩
      have hroom' := hroom
      rw [hRv] at hroom'
      dsimp only at hroom'
      obtain ⟨nd, s5, h5, hnd, m5⟩ := receive_data_of W _ a (n + 2) _ _ syn
        (mid_clear_retained m4)
        ⟨TcpSpec.clearRetainedSyn_inner iu, S0, Y0, D0, TcpSpec.clearRetainedSyn_side su⟩
        (by omega) clipSyn (by simp only [List.length_append]; omega)
      obtain ⟨cur, s6, z, s7, h6, hz, h7, m7⟩ := tail s5 nd
        (by rw [hRv]; simpa only [List.append_assoc] using m5) (by rw [hRv]; exact hnd)
      refine ⟨s7, ?_, m7⟩
      simp only [core.option.Option.take]
      conv_lhs =>
        arg 1
        change (do
          let (retained1, self6) ← rules.TcpConnection.receive_data W.asRef W.asMut W.clone W.services
            { s4 with retained_syn := none } syn
          ok (self6, retained1))
      rw [bind_pair_ok h5, bind_pair_ok rfl, bind_pair_ok h6, hz, bind_ok, h7, bind_ok, hbool]
  · rw [if_fails (mt hcomp.mp hk)]
    have hRv : R = (U.1, [], TcpSpec.AckNeed.none) := by
      rw [hR]
      unfold TcpSpec.retainedData
      rw [if_fails hk]
    obtain ⟨cur, s6, z, s7, h6, hz, h7, m7⟩ := tail s4 rules.AckNeed.None
      (by rw [hRv]; simpa using m4) (by rw [hRv]; rfl)
    refine ⟨s7, ?_, m7⟩
    rw [bind_pair_ok rfl, bind_pair_ok h6, hz, bind_ok, h7, bind_ok, hbool]

/-! ## `receive_accepted` -/

/-- Up to six cycles past the margin, SND.UNA is below `2^63`, so
`lift_seq` places an acknowledgment number against it. -/
theorem una_below {c : TcpSpec.Choice} {n : Nat} {t : TcpSpec.Tcb} (i : TcpSpec.Inner c n t) :
    t.sndUna < 2 ^ 63 := by
  have ord : t.sndUna ≤ t.sndNext := i.wf.2.1.1
  have w := i.within.1
  rw [TcpSpec.horizon_margin] at w
  have few := i.few
  unfold TcpSpec.innerSlack at few
  have spread : (n : Int) * 2 ^ 32 ≤ 6 * 2 ^ 32 :=
    Int.mul_le_mul_of_nonneg_right (by exact_mod_cast few) (by norm_num)
  omega

/-- RFC 9293 section 3.10.7.4, step five (`TcpSpec.receiveAccepted`): a
segment without ACK is dropped; `ack_action` (RFC 5961 section 5.2) answers
an unacceptable ACK with an ACK, or in SYN-RECEIVED with a reset; an
acceptable one goes to `complete_ack` with the acknowledgment number lifted
against SND.UNA. -/
theorem receive_accepted_of (W : World B S)
    (hCA : CompleteAckContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) :
    ReceiveAcceptedContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER := by
  intro s a n t fx p mid hin room4 near holds notSent clip fresh room
  have r := mid.body.tcb
  have pos := hin.1.positions
  have hAck : (segment W.view p).ack =
      if p.flags.val.testBit 4 = true then some (seq p.ack) else none := by
    by_cases h : p.flags.val.testBit 4 = true <;> simp [TcpSpec.Segment.ack, segment, flags, h]
  unfold rules.TcpConnection.receive_accepted
  simp only [has_ack, bind_ok]
  unfold TcpSpec.receiveAccepted at room ⊢
  rw [hAck] at room ⊢
  by_cases hb : p.flags.val.testBit 4 = true
  swap
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    exact ⟨s, rfl, by simpa using mid⟩
  simp only [hb, ↓reduceIte] at room ⊢
  have hst := r.state
  obtain ⟨i, hi, hiv⟩ := wire_spos _ _ r.sndUna
  obtain ⟨i1, hi1, hi1v⟩ := wire_spos _ _ r.sndNext
  obtain ⟨act, hact, hactv⟩ := TableProofs.ok_of_spec (ack_action_spec s.tcb.ack_mitigation
    (decide (state s.tcb.state = state .SynReceived)) i i1 s.tcb.max_window p.ack)
  simp only [state_eq_spec, hi, hi1, hact, bind_ok]
  have hsyn : (t.state == .synReceived) = decide (state s.tcb.state = state .SynReceived) := by
    rw [hst]; cases t.state <;> rfl
  have hspec : TcpProtoSpec.ackAction t.ackMitigation (t.state == .synReceived)
      (TcpSpec.wireSeq t.sndUna) (TcpSpec.wireSeq t.sndNext) t.maxWindow (seq p.ack) =
      action act := by
    rw [hactv, hiv, hi1v, r.ackMitigation, r.maxWindow, hsyn]
  rw [hspec] at room ⊢
  cases act
  · -- An ACK outside the window: answer with an ACK.
    simp only [action] at room ⊢
    obtain ⟨s1, h1, -, m1⟩ := emit_acknowledgment_mid W mid pos.scale (by simp at room; omega)
    exact ⟨s1, by simp only [h1, bind_ok], m1⟩
  · -- SYN-RECEIVED, an ACK of nothing we sent: <SEQ=SEG.ACK><CTL=RST>.
    simp only [action] at room ⊢
    obtain ⟨o, ho, hov⟩ := reset_reply_spec W p clip.2
    rw [← hov] at room ⊢
    cases o with
    | none => exact ⟨s, by simp only [ho, bind_ok], by simpa using mid⟩
    | some g =>
      obtain ⟨s1, h1, -, m1⟩ := emit_mid W mid g (by simp at room; omega)
        (reset_reply_built W p g ho)
      exact ⟨s1, by simp only [ho, h1, bind_ok], by simpa [effect] using m1⟩
  · -- An acceptable ACK.
    simp only [action] at room ⊢
    have hu : (s.tcb.snd_una.val : Int) = t.sndUna := r.sndUna
    have low := (hin.1.sndPositions holds).1
    have high := una_below hin.1
    obtain ⟨ack, hack, hackv⟩ := TableProofs.ok_of_spec (lift_seq_spec s.tcb.snd_una p.ack
      (by omega) (by omega))
    have hv : ((ack.val : Nat) : Int) = TcpSpec.liftSeq t.sndUna (seq p.ack) := by
      rw [hackv, hu]
    obtain ⟨s', h', m'⟩ := hCA s a n t fx p ack mid hin room4 near holds notSent clip fresh
      (by rw [hv]; exact room)
    rw [← hv]
    exact ⟨s', by simp only [hack, bind_ok]; exact h', m'⟩

/-! ## `receive_synchronized` -/

/-- RFC 7323 section 4.3: recording the peer's timestamp touches neither
the timestamp history nor SND.UNA and SND.NXT. -/
theorem fresh_updateRecent {t : TcpSpec.Tcb} (p : TcpSpec.Segment) (h : Fresh t) :
    Fresh (TcpSpec.updateRecent t p) := by
  unfold TcpSpec.updateRecent
  split
  · split
    · exact h
    · split
      · exact h
      · exact h
  · exact h

/-- RFC 5961 section 4: the engine's test for a SYN to challenge is the
spec's. -/
theorem syn_cond (y : Bool) (st : TcpSpec.State) (pv : Bool) :
    (y && decide ¬((decide (st = .synReceived) && pv) = true)) = true ↔
      (y = true ∧ ¬(st = .synReceived ∧ pv = true)) := by
  cases y <;> cases pv <;> by_cases hs : st = .synReceived <;> simp [hs]

/-- RFC 9293 section 3.10.7.4 (`TcpSpec.receiveSynchronized`): the
timestamp checks (RFC 7323 sections 3.2 and 5.3), then RST (RFC 5961
section 3), SYN (RFC 5961 section 4), the TIME-WAIT FIN retransmission,
the sequence check, a SYN in the window of a passive SYN-RECEIVED, the
recent timestamp and the ECN echo (RFC 3168 section 6.1.3), and the rest
of the segment with a SYN before the window trimmed off. -/
theorem receive_synchronized_of (W : World B S)
    (hRR : ReceiveResetContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (hRTL : ReturnToListenContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (hRA : ReceiveAcceptedContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) :
    ReceiveSynchronizedContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER := by
  intro s a n t fx p ce mid hin room4 near holds notSent clip fresh room
  have r := mid.body.tcb
  have pos := hin.1.positions
  have rb : 0 ≤ t.rcvNext ∧ t.rcvNext + 2 ^ 32 < 2 ^ 63 := ⟨pos.base, pos.rcvHigh⟩
  have hrn : (s.tcb.rcv_next.val : Int) = t.rcvNext + 2 ^ 32 := r.rcvNext
  have hrw : s.tcb.rcv_window.val = t.rcvWindow := r.rcvWindow
  have hhw : TcpSpec.honoredWindow t < 2 ^ 32 := pos.window
  have hrwle : t.rcvWindow ≤ TcpSpec.honoredWindow t := by
    unfold TcpSpec.honoredWindow; omega
  have hS : (segment W.view p).seq = seq p.seq := rfl
  have hR : (segment W.view p).rst = p.flags.val.testBit 2 := rfl
  have hY : (segment W.view p).syn = p.flags.val.testBit 1 := rfl
  have hF : (segment W.view p).fin = p.flags.val.testBit 0 := rfl
  unfold rules.TcpConnection.receive_synchronized
  unfold TcpSpec.receiveSynchronized at room ⊢
  rw [missing_timestamp_spec W s r p, bind_ok]
  by_cases hm : TcpSpec.missingTimestamp t (segment W.view p) = true
  · simp only [hm, ↓reduceIte]
    exact ⟨s, rfl, by simpa using mid⟩
  simp only [hm, Bool.false_eq_true, ↓reduceIte] at room ⊢
  rw [paws_reject_spec W s r p, bind_ok]
  by_cases hpw : TcpSpec.pawsReject t (segment W.view p) = true
  · simp only [hpw, ↓reduceIte] at room ⊢
    obtain ⟨s1, h1, -, m1⟩ := emit_acknowledgment_mid W mid pos.scale (by simp at room; omega)
    exact ⟨s1, by simp only [h1, bind_ok], m1⟩
  simp only [hpw, Bool.false_eq_true, ↓reduceIte] at room ⊢
  obtain ⟨position, hposE, hposv⟩ := rcv_lift_rpos_spec W s r rb p.seq
  have hpv : (position.val : Int) = TcpSpec.liftSeq t.rcvNext (seq p.seq) + 2 ^ 32 := hposv
  have range := TcpSpec.liftSeq_range t.rcvNext (seq p.seq)
  simp only [hposE, has_rst, has_syn, has_fin, bind_ok]
  simp only [hS, hR, hY, hF] at room ⊢
  have heq : position = s.tcb.rcv_next ↔ TcpSpec.liftSeq t.rcvNext (seq p.seq) = t.rcvNext := by
    constructor
    · intro h; rw [h] at hpv; omega
    · intro h
      apply UScalar.eq_of_val_eq
      omega
  -- RST (RFC 5961 section 3).
  by_cases hr : p.flags.val.testBit 2 = true
  · simp only [hr, ↓reduceIte] at room ⊢
    by_cases he : TcpSpec.liftSeq t.rcvNext (seq p.seq) = t.rcvNext
    · simp only [he, ↓reduceIte, heq.mpr he, TcpSpec.quiet] at room ⊢
      obtain ⟨s1, h1, m1⟩ := hRR s a n t fx mid hin holds notSent room
      exact ⟨s1, by simp only [h1, bind_ok], m1⟩
    · have hne : ¬ position = s.tcb.rcv_next := fun h => he (heq.mp h)
      simp only [he, hne, ↓reduceIte] at room ⊢
      rw [in_window_ok _ _ _ (by omega), bind_ok]
      have hiw : (s.tcb.rcv_next.val ≤ position.val ∧
          position.val < s.tcb.rcv_next.val + s.tcb.rcv_window.val) ↔
          TcpProtoSpec.rstInCurrentWindow t.rcvNext t.rcvWindow
            (TcpSpec.liftSeq t.rcvNext (seq p.seq)) := by
        unfold TcpProtoSpec.rstInCurrentWindow
        constructor <;> intro h <;> omega
      by_cases hw : TcpProtoSpec.rstInCurrentWindow t.rcvNext t.rcvWindow
          (TcpSpec.liftSeq t.rcvNext (seq p.seq))
      · have hb : decide (s.tcb.rcv_next.val ≤ position.val ∧
            position.val < s.tcb.rcv_next.val + s.tcb.rcv_window.val) = true := by
          simpa using hiw.mpr hw
        rw [if_holds hb]
        rw [if_holds hw] at room ⊢
        simp only [TcpSpec.quiet] at room ⊢
        obtain ⟨s1, h1, m1⟩ := challenge_room W mid pos.scale room
        exact ⟨s1, by simp only [h1, bind_ok], m1⟩
      · have hb : ¬ decide (s.tcb.rcv_next.val ≤ position.val ∧
            position.val < s.tcb.rcv_next.val + s.tcb.rcv_window.val) = true := by
          simpa using fun h => hw (hiw.mp h)
        rw [if_fails hb]
        rw [if_fails hw]
        exact ⟨s, rfl, by simpa using mid⟩
  rw [if_fails hr] at room ⊢
  rw [if_fails hr]
  -- SYN outside a passive SYN-RECEIVED (RFC 5961 section 4).
  have hst := r.state
  have hp : s.tcb.passive = t.passive := r.passive
  simp only [state_eq_spec, bind_ok]
  have hsr : decide (state s.tcb.state = state .SynReceived) = decide (t.state = .synReceived) := by
    rw [hst]; rfl
  rw [hsr, hp]
  by_cases hc : p.flags.val.testBit 1 = true ∧ ¬(t.state = .synReceived ∧ t.passive = true)
  · have hc' := (syn_cond _ _ _).mpr hc
    rw [if_holds hc']
    rw [if_holds hc] at room ⊢
    simp only [TcpSpec.quiet] at room ⊢
    obtain ⟨s1, h1, m1⟩ := challenge_room W mid pos.scale room
    exact ⟨s1, by simp only [h1, bind_ok], m1⟩
  have hc' := mt (syn_cond _ _ _).mp hc
  rw [if_fails hc']
  rw [if_fails hc] at room ⊢
  -- TIME-WAIT: the peer's FIN again restarts the 2 MSL timer.
  obtain ⟨len, hlen, hlenv⟩ := segment_length_spec W p clip.2
  have hlong := segmentLength_long (segment W.view p)
  have hlenb : len.val < 2 ^ 34 := by
    rw [hlenv]; unfold longText; split_ifs <;> omega
  obtain ⟨i1, hi1, hi1v⟩ := add_ok position len (by omega)
  simp only [hlen, hi1, bind_ok]
  have htw : decide (state s.tcb.state = state .TimeWait) = decide (t.state = .timeWait) := by
    rw [hst]; rfl
  rw [htw]
  have hfinEq : i1 = s.tcb.rcv_next ↔
      TcpSpec.liftSeq t.rcvNext (seq p.seq) + (TcpSpec.segmentLength (segment W.view p) : Int) =
        t.rcvNext := by
    have hv : (i1.val : Int) = position.val + len.val := by exact_mod_cast hi1v
    constructor
    · intro h
      have h' : (i1.val : Int) = s.tcb.rcv_next.val := by rw [h]
      rcases hlong with e | ⟨l1, l2, l3⟩
      · rw [← hlenv] at e; omega
      · rw [← hlenv] at l1; omega
    · intro h
      apply UScalar.eq_of_val_eq
      rcases hlong with e | ⟨l1, l2, l3⟩
      · rw [← hlenv] at e; omega
      · omega
  by_cases htwc : t.state = .timeWait ∧ p.flags.val.testBit 0 = true ∧
      TcpSpec.liftSeq t.rcvNext (seq p.seq) + (TcpSpec.segmentLength (segment W.view p) : Int) =
        t.rcvNext
  · have hb : (decide (t.state = .timeWait) && p.flags.val.testBit 0 &&
        decide (i1 = s.tcb.rcv_next)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨htwc.1, htwc.2.1⟩, hfinEq.mpr htwc.2.2⟩
    rw [if_holds hb]
    rw [if_holds htwc] at room ⊢
    obtain ⟨s1, h1, m1⟩ := update_recent_mid W mid rb p
    have iu := TcpSpec.updateRecent_inner (segment W.view p) hin.1
    have hus := TcpSpec.SendReach.updateRecent_state t (segment W.view p)
    have hold' : TcpSpec.holdsSequence (TcpSpec.updateRecent t (segment W.view p)).state = true := by
      rw [hus, htwc.1]; rfl
    obtain ⟨s2, h2, m2⟩ := enter_time_wait_mid W m1 hold'
    have itw := TcpSpec.enterTimeWait_inner iu hold'
    obtain ⟨s3, h3, -, m3⟩ := emit_acknowledgment_mid W m2 itw.positions.scale
      (by simp at room; omega)
    exact ⟨s3, by simp only [h1, h2, h3, bind_ok], m3⟩
  have hb : ¬ (decide (t.state = .timeWait) && p.flags.val.testBit 0 &&
      decide (i1 = s.tcb.rcv_next)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rw [hfinEq]
    exact fun ⟨⟨x, y⟩, z⟩ => htwc ⟨x, y, z⟩
  rw [if_fails hb]
  rw [if_fails htwc] at room ⊢
  -- The sequence check (first check), with the RCV.WND = 0 allowance.
  obtain ⟨acc, hacc, haccv⟩ := acceptable_spec W s r pos p clip.2
  simp only [hacc, has_ack, has_urg, bind_ok]
  have hA := segment_ack W.view p
  have hU := segment_urgent W.view p
  have hrw0 : s.tcb.rcv_window = 0#u64 ↔ t.rcvWindow = 0 := by
    rw [← hrw]
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact UScalar.eq_of_val_eq (by rw [h]; rfl)
  have hseq : (decide ¬acc = true && decide ¬(decide (s.tcb.rcv_window = 0#u64) &&
        (decide (position = s.tcb.rcv_next) && p.flags.val.testBit 4 || p.flags.val.testBit 5)) =
          true) = true ↔
      (¬TcpSpec.acceptable t (segment W.view p) ∧
        ¬(t.rcvWindow = 0 ∧ ((TcpSpec.liftSeq t.rcvNext (seq p.seq) = t.rcvNext ∧
          (segment W.view p).ack.isSome = true) ∨ (segment W.view p).urgent.isSome = true))) := by
    rw [hA, hU, ← haccv]
    simp only [heq, hrw0]
    cases acc <;> cases p.flags.val.testBit 4 <;> cases p.flags.val.testBit 5 <;>
      simp [imp_iff_not_or]
  by_cases hsq : ¬TcpSpec.acceptable t (segment W.view p) ∧
      ¬(t.rcvWindow = 0 ∧ ((TcpSpec.liftSeq t.rcvNext (seq p.seq) = t.rcvNext ∧
        (segment W.view p).ack.isSome = true) ∨ (segment W.view p).urgent.isSome = true))
  · rw [if_holds (hseq.mpr hsq)]
    rw [if_holds hsq] at room ⊢
    obtain ⟨s1, h1, -, m1⟩ := emit_acknowledgment_mid W mid pos.scale (by simp at room; omega)
    exact ⟨s1, by simp only [h1, bind_ok], m1⟩
  rw [if_fails (mt hseq.mp hsq)]
  rw [if_fails hsq] at room ⊢
  -- A SYN in the window of a passive SYN-RECEIVED returns it to LISTEN.
  obtain ⟨hw, hwE, hwv⟩ := honored_window_spec r
  simp only [hwE, bind_ok]
  rw [in_window_ok _ _ _ (by omega), bind_ok]
  have hsw : (p.flags.val.testBit 1 && decide (s.tcb.rcv_next.val ≤ position.val ∧
        position.val < s.tcb.rcv_next.val + hw.val)) = true ↔
      (p.flags.val.testBit 1 = true ∧ TcpSpec.inWindow t.rcvNext (TcpSpec.honoredWindow t)
        (TcpSpec.liftSeq t.rcvNext (seq p.seq))) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, TcpSpec.inWindow]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by omega, by omega⟩
  by_cases hsy : p.flags.val.testBit 1 = true ∧ TcpSpec.inWindow t.rcvNext
      (TcpSpec.honoredWindow t) (TcpSpec.liftSeq t.rcvNext (seq p.seq))
  · rw [if_holds (hsw.mpr hsy)]
    rw [if_holds hsy] at room ⊢
    have hsr' : t.state = .synReceived := by
      by_contra h
      exact hc ⟨hsy.1, fun h' => h h'.1⟩
    obtain ⟨s1, h1, m1⟩ := hRTL s a n t fx mid hin hsr'
    exact ⟨s1, by simp only [h1, bind_ok], by simpa using m1⟩
  rw [if_fails (mt hsw.mp hsy)]
  rw [if_fails hsy] at room ⊢
  -- The recent timestamp, the ECN echo, then the rest of the segment.
  obtain ⟨s1, h1, m1⟩ := update_recent_mid W mid rb p
  simp only [h1, bind_ok]
  have iu := TcpSpec.updateRecent_inner (segment W.view p) hin.1
  obtain ⟨S', Y', D', side⟩ := hin.2
  have su := TcpSpec.SendReach.updateRecent_side t (segment W.view p) side
  have hus := TcpSpec.SendReach.updateRecent_state t (segment W.view p)
  have hecn : (s.tcb.ecn_active && decide ¬p.flags.val.testBit 1 = true) =
      (t.ecnActive && !p.flags.val.testBit 1) := by
    rw [r.ecnActive]; cases p.flags.val.testBit 1 <;> rfl
  rw [hecn]
  -- The TCB `receive_accepted` starts from, and the engine there.
  obtain ⟨s2, u, h2, m2, iu', hu2⟩ : ∃ s2 u,
      (if (t.ecnActive && !p.flags.val.testBit 1) = true then do
          let b7 ← types.Payload.is_empty W.asRef p.payload
          let b8 ← rules.has p.flags fictionet_proto_tcp.tcp.flags.CWR
          ok { s1 with tcb := { s1.tcb with echo_ce := ((ce && decide ¬b7 = true) && acc) ||
            (s.tcb.echo_ce && decide ¬b8 = true) } }
        else ok s1) = ok s2 ∧
      Mid W s2 a u [] fx ∧ Inside a.choice n u ∧
      u = (if (t.ecnActive && !p.flags.val.testBit 1) = true then
        { TcpSpec.updateRecent t (segment W.view p) with
          echoCe := (ce && !(segment W.view p).data.isEmpty &&
            decide (TcpSpec.acceptable t (segment W.view p))) ||
            (t.echoCe && !(segment W.view p).header.flags.cwr) }
        else TcpSpec.updateRecent t (segment W.view p)) := by
    by_cases he : (t.ecnActive && !p.flags.val.testBit 1) = true
    · rw [if_holds he, if_holds he]
      rw [payload_empty_spec W p.payload clip.2, has_cwr]
      simp only [bind_ok]
      have hdec : decide (TcpSpec.acceptable t (segment W.view p)) = acc := by
        by_cases h : TcpSpec.acceptable t (segment W.view p) <;> cases acc <;>
          simp [h] at haccv ⊢
      have r1 := m1.body.tcb
      have r' : TcbRel { s1.tcb with echo_ce := ((ce && decide ¬(payload W.view p.payload).isEmpty = true) &&
            acc) || (s.tcb.echo_ce && decide ¬p.flags.val.testBit 7 = true) }
          { TcpSpec.updateRecent t (segment W.view p) with
            echoCe := (ce && !(segment W.view p).data.isEmpty &&
              decide (TcpSpec.acceptable t (segment W.view p))) ||
              (t.echoCe && !(segment W.view p).header.flags.cwr) } :=
        { r1 with
          echoCe := by
            rw [hdec, r.echoCe]
            show _ = ((ce && !(payload W.view p.payload).isEmpty && acc) ||
              (t.echoCe && !p.flags.val.testBit 7))
            cases (payload W.view p.payload).isEmpty <;> cases p.flags.val.testBit 7 <;> rfl }
      have k : Keeps (TcpSpec.updateRecent t (segment W.view p))
          { TcpSpec.updateRecent t (segment W.view p) with
            echoCe := (ce && !(segment W.view p).data.isEmpty &&
              decide (TcpSpec.acceptable t (segment W.view p))) ||
              (t.echoCe && !(segment W.view p).header.flags.cwr) } := by
        constructor <;> rfl
      exact ⟨_, _, rfl, mid_tcb m1 r' k (SendShape.keep k rfl),
        ⟨⟨iu.wf, iu.allowed, iu.base, iu.capacity, iu.peerWindow, iu.within, iu.few, iu.clock,
          iu.carried⟩, S', Y', D', su.of_view rfl⟩, rfl⟩
    · rw [if_fails he, if_fails he]
      exact ⟨s1, _, rfl, m1, ⟨iu, S', Y', D', su⟩, rfl⟩
  have huS : u.state = t.state := by
    rw [hu2]; split
    · exact hus
    · exact hus
  have freshU : Fresh u := by
    rw [hu2]
    split <;> exact TcpSpec.updateRecent_fresh t (segment W.view p) fresh
  have nearU : u.WordsNear := by
    obtain ⟨e1, e2, e3⟩ := TcpSpec.updateRecent_words t (segment W.view p)
    rw [hu2]
    split
    · exact TcpSpec.Tcb.WordsBelow.congr near e1 e2 e3
    · exact TcpSpec.Tcb.WordsBelow.congr near e1 e2 e3
  rw [← hu2] at room ⊢
  simp only [h2, bind_ok]
  by_cases hsyn : p.flags.val.testBit 1 = true
  · rw [if_holds hsyn]
    obtain ⟨g, hk, hg, hclip⟩ := trim_syn_spec W t p clip position hposv (by omega)
      (by rw [hY]; exact hsyn)
      (fun g => rules.TcpConnection.receive_accepted W.asRef W.asMut W.clone W.services s2 g)
    rw [hk]
    rw [← hg] at room ⊢
    exact hRA s2 a n u fx g m2 iu' room4 nearU (by rw [huS]; exact holds) (by rw [huS]; exact notSent)
      hclip freshU room
  · rw [if_fails hsyn]
    have ht : TcpSpec.trimSyn t (segment W.view p) = segment W.view p := by
      unfold TcpSpec.trimSyn; rw [hY]; simp [hsyn]
    rw [ht] at room ⊢
    exact hRA s2 a n u fx p m2 iu' room4 nearU (by rw [huS]; exact holds) (by rw [huS]; exact notSent)
      clip freshU room



#print axioms syn_awaited_of
#print axioms finish_handshake_of
#print axioms return_to_listen_mid
#print axioms return_to_listen_of
#print axioms flush_fail_tell_mid
#print axioms flush_tell_mid
#print axioms challenge_room
#print axioms acknowledge_room
#print axioms receive_reset_of
#print axioms una_below
#print axioms receive_accepted_of
#print axioms fresh_updateRecent
#print axioms if_holds
#print axioms if_fails
#print axioms syn_cond
#print axioms receive_synchronized_of
#print axioms finish_handshake_mid
#print axioms retransmitHead_rt
#print axioms sendFin_rt
#print axioms dispatch_rt
#print axioms ackFin_rt
#print axioms receiveAck_rt
#print axioms startedOf_state
#print axioms startedOf_keeps
#print axioms completeAck_eq
#print axioms clear_retained_none
#print axioms mid_clear_retained
#print axioms enter_opened_mid
#print axioms take_window_mid
#print axioms offeredWindow_ackStart
#print axioms startedOf_holds
#print axioms complete_ack_of

end TcpEngineRefines
