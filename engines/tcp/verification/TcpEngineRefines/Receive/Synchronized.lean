import TcpEngineRefines.Contracts
import TcpEngineRefines.Events.Abort
import TcpEngineRefines.Acks

/-! # A segment in a synchronized state (unit T13, RFC 9293 section 3.10.7.4)

The functions `receive_synchronized` calls for a segment in a state that
holds sequence space, other than SYN-SENT, against their contracts in
`Contracts.lean`:

- `syn_awaited_of`: `syn_awaited` is `TcpSpec.synAwaited`
  (`SynAwaitedContract`).
- `return_to_listen_mid`: `return_to_listen` is `TcpSpec.returnToListen`,
  for a TCB whose retransmission queue carries no text. The engine keeps
  its retained text (the ranges) and unsent count, which the spec keeps as
  `unsent`; the spec drops the queue's text with the queue. A
  SYN-RECEIVED connection has sent no text (`sending` is false there), but
  no invariant says so yet: the ledger's counterexample to
  `ReturnToListenContract` (T13, 03:01) asks the spec service for it.
- `receive_reset_of`: `receive_reset` is `TcpSpec.receiveReset`
  (`ReceiveResetContract`) over `ReturnToListenContract`, which only the
  passive SYN-RECEIVED arm calls. Not counted until that contract is
  discharged.
- `challenge_room`: `challenge_mid` with the room the contracts give (a
  rate-limited challenge stages nothing).
- `receive_accepted_of`: `receive_accepted` is `TcpSpec.receiveAccepted`
  (`ReceiveAcceptedContract`) over `CompleteAckContract`. Not counted until
  that contract is discharged.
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
  unfold rules.Tcp.syn_awaited
  cases h : s.tcb.state <;> rw [h] at hst <;> simp only [state] at hst <;>
    simp [← hst, TcpSpec.synAwaited, eq]

/-! ## `return_to_listen` -/

/-- RFC 9293 section 3.10.7.4 (`TcpSpec.returnToListen`): a passive
SYN-RECEIVED connection returns to LISTEN. The incarnation's queue,
scoreboard, held text, deferred segments, retained SYN, timers (all but
the application's) and negotiated options go; the queued SEND text and
the receive and send sequence variables stay. `quiet`: the queue carries
no text, so the retained text is the unsent text alone. -/
theorem return_to_listen_mid (W : World B S)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {fx : List TcpSpec.Effect} (mid : Mid W s a t [] fx)
    (quiet : t.outstanding.flatMap (·.data) = []) :
    ∃ s', rules.Tcp.return_to_listen W.asRef W.asMut W.clone W.services s = ok s' ∧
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
  · unfold rules.Tcp.return_to_listen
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
      rtt := r.rtt.leave (by simp [TcpSpec.returnToListen])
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
          retained := rfl
          retainedExact := fun _ h => by cases h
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

/-! ## `receive_reset` -/

/-- Flush to CLOSED, then stage an error and a notice. -/
theorem flush_fail_tell_mid (W : World B S)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {fx : List TcpSpec.Effect} (mid : Mid W s a t [] fx)
    (rcvBound : t.rcvNext + 2 ^ 32 < 2 ^ 63) (e : types.Error) (nt : types.Notice B)
    (room : fx.length + 2 ≤ 24) :
    ∃ s', (do
        let s1 ← rules.Tcp.flush W.asRef W.asMut W.clone W.services s .Closed
        let s2 ← rules.Tcp.fail W.asRef W.asMut W.clone W.services s1 e
        rules.Tcp.tell W.asRef W.asMut W.clone W.services s2 nt) = ok s' ∧
      Mid W s' a (TcpSpec.flush t) [] (fx ++ [.error (error e), notice W.view nt]) := by
  obtain ⟨s1, h1, m1⟩ := flush_mid W mid rcvBound
  obtain ⟨s2, h2, -, m2⟩ := fail_mid W m1 e (by omega)
  obtain ⟨s3, h3, -, m3⟩ := tell_mid W m2 nt (by simp; omega)
  exact ⟨s3, by simp only [h1, h2, h3, bind_ok], by simpa using m3⟩

/-- Flush to CLOSED, then stage a notice. -/
theorem flush_tell_mid (W : World B S)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {fx : List TcpSpec.Effect} (mid : Mid W s a t [] fx)
    (rcvBound : t.rcvNext + 2 ^ 32 < 2 ^ 63) (nt : types.Notice B)
    (room : fx.length + 1 ≤ 24) :
    ∃ s', (do
        let s1 ← rules.Tcp.flush W.asRef W.asMut W.clone W.services s .Closed
        rules.Tcp.tell W.asRef W.asMut W.clone W.services s1 nt) = ok s' ∧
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
  unfold rules.Tcp.receive_reset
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
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    (scale : t.receiveScale ≤ 14) (room : fx.length + (TcpSpec.challenge t).2.length ≤ 24) :
    ∃ s', rules.Tcp.challenge W.asRef W.asMut W.clone W.services s = ok s' ∧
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
  unfold rules.Tcp.challenge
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
  intro s a n t fx p mid hin room4 holds notSent clip room
  have r := mid.body.tcb
  have pos := hin.1.positions
  have hAck : (segment W.view p).ack =
      if p.flags.val.testBit 4 = true then some (seq p.ack) else none := by
    by_cases h : p.flags.val.testBit 4 = true <;> simp [TcpSpec.Segment.ack, segment, flags, h]
  unfold rules.Tcp.receive_accepted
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
    obtain ⟨o, ho, hov⟩ := reset_reply_spec W p clip.2.2
    rw [← hov] at room ⊢
    cases o with
    | none => exact ⟨s, by simp only [ho, bind_ok], by simpa using mid⟩
    | some g =>
      obtain ⟨s1, h1, -, m1⟩ := emit_mid W mid g (by simp at room; omega)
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
    obtain ⟨s', h', m'⟩ := hCA s a n t fx p ack mid hin room4 holds notSent clip
      (by rw [hv]; exact room)
    rw [← hv]
    exact ⟨s', by simp only [hack, bind_ok]; exact h', m'⟩

#print axioms syn_awaited_of
#print axioms return_to_listen_mid
#print axioms flush_fail_tell_mid
#print axioms flush_tell_mid
#print axioms challenge_room
#print axioms receive_reset_of
#print axioms una_below
#print axioms receive_accepted_of

end TcpEngineRefines
