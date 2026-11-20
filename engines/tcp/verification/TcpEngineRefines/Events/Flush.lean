import TcpEngineRefines.Events.TimeWait
import TcpEngineRefines.Receive.Reset
import TcpEngineRefines.Send.Ring
import TcpEngineRefines.Board.Clear

/-! # Ending an incarnation (`flush`, RFC 9293 sections 3.5.3, 3.10.5, 3.10.8)

`flush_mid`: the translated `flush(State::Closed)` is the spec's
`TcpSpec.flush t` in the middle of an event. Every queue of the
incarnation goes (the unsent and retained text, the retransmission queue,
the scoreboard, the receive window's text, the deferred segments, the
retained SYN), every timer row is cleared, and the negotiated options are
off. The receive and send sequence variables stay: the window restarts at
RCV.NXT, which counts a FIN the window's own cursor does not.

Every caller passes `State::Closed`. The event has released nothing yet
(`releasing = 0`): `flush` runs inside a core, before `hold_acks`.

Premises: the receive bound (RCV.NXT below `2^63` as a receive position,
the bound fork B and `rcv_lift_rpos_spec` use) and `RECV < 2^32`, which
`TcpConnection::new` checks (`src/lib.rs`, the storage check). Together they give
the window room to restart at RCV.NXT (`Shape.room`).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- `clear_deferred`'s loop changes only the deferred slots. -/
theorem clear_deferred_loop_spec
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (i : Usize) :
    ∃ d, rules.TcpConnection.clear_deferred_loop s i = ok { s with deferred := d } := by
  generalize hn : DEFER.val - i.val = n
  induction n generalizing s i with
  | zero =>
    unfold rules.TcpConnection.clear_deferred_loop
    have hi : ¬ i < DEFER := by scalar_tac
    simp only [hi, ↓reduceIte]
    exact ⟨s.deferred, rfl⟩
  | succ n ih =>
    unfold rules.TcpConnection.clear_deferred_loop
    have hi : i < DEFER := by scalar_tac
    simp only [hi, ↓reduceIte]
    have hlen : i.val < s.deferred.length := by
      have := s.deferred.property; scalar_tac
    obtain ⟨⟨o, back⟩, hm, -⟩ := TableProofs.ok_of_spec
      (Array.index_mut_usize_spec s.deferred i hlen)
    obtain ⟨i1, hi1, hi1v⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
      (by scalar_tac))
    simp only [hm, hi1, bind_ok]
    obtain ⟨d, hd⟩ := ih { s with deferred := back (core.option.Option.take o).2 } i1
      (by scalar_tac)
    exact ⟨d, hd⟩

/-- `clear_deferred` empties the deferred segments and changes nothing
else. -/
theorem clear_deferred_spec (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) :
    ∃ d, rules.TcpConnection.clear_deferred W.asRef W.asMut W.clone W.services s =
      ok { s with deferred := d, deferred_len := 0#usize } := by
  obtain ⟨d, hd⟩ := clear_deferred_loop_spec s 0#usize
  exact ⟨d, by unfold rules.TcpConnection.clear_deferred; rw [hd, bind_ok]⟩

/-- With nothing released, no deferred slot is being released: the
released slots are full, so a positive count would release something. -/
theorem Mid.releasing_zero {W : World B S}
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {fx : List TcpSpec.Effect} (mid : Mid W s a t [] fx) :
    s.releasing.val = 0 := by
  rcases mid.releasing with h | h
  · exact h
  · obtain ⟨h, full⟩ := h
    have hl := taken_length s.deferred s.releasing
      (by rw [h]; exact mid.body.deferredLen) (by rw [h]; exact full)
    have hr := mid.released
    unfold releasedFx at hr
    have := congrArg List.length hr
    simp only [List.length_nil, List.length_map, hl] at this
    omega

/-- RFC 9293 sections 3.5.3, 3.10.5 and 3.10.8: `flush(State::Closed)` is
the spec's `flush`. -/
theorem flush_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {fx : List TcpSpec.Effect} (mid : Mid W s a t [] fx)
    (rcvBound : t.rcvNext + 2 ^ 32 < 2 ^ 63) :
    ∃ s', rules.TcpConnection.flush W.asRef W.asMut W.clone W.services s .Closed = ok s' ∧
      Mid W s' a (TcpSpec.flush t) [] fx := by
  have recv := mid.frame.recv
  have idle := mid.releasing_zero
  have b := mid.body
  have r := b.tcb
  obtain ⟨x, hx⟩ : ∃ x : control.Tcb, x =
    { s.tcb with
      state := .Closed
      peer_fin := false
      end_sent := false
      close_queued := false
      snd_up := none
      rcv_up := none
      held_fin := none
      fin_seq := none
      user_deadline := none } := ⟨_, rfl⟩
  obtain ⟨tt1, h1, i1, r1⟩ := set_deadline_spec x (by rw [hx]; exact r.table)
    control.APPLICATION (by rw [application_val]; omega) none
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
  obtain ⟨tt8, h8, i8, r8⟩ := set_deadline_spec { x with timers := tt7 } i7
    control.KEEP (by rw [keep_val]; omega) none
  have rows : ∀ n, n < 8 → TimersProofs.specDeadline tt8 n = none := by
    intro n hn
    simp only [r8, r7, r6, r5, r4, r3, r2, r1, application_val, retransmit_val, time_wait_val,
      pending_val, probe_val, override_val, ack_due_val, keep_val, Option.map_none]
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 by omega) with
      h | h | h | h | h | h | h | h <;> subst h <;> rfl
  -- The send side: no retained text, an empty queue, no records.
  obtain ⟨base, text, view, sv, -, -, -, -⟩ := b.send
  obtain ⟨rg, hrg, rv, rgg⟩ := ranges_reset_spec W s.ranges base text view 0#u64
  obtain ⟨q, hq, qv, -⟩ := sent_clear_spec s.sent sv.head (0#u64).val []
  -- The scoreboard: no bit set.
  have bd := b.board
  obtain ⟨pb, hpb, pw, pc, pclear⟩ := board_clear_spec s.peer bd.words bd.count
  -- The receive window restarts at RCV.NXT.
  have hrn := r.rcvNext
  unfold rpos at hrn
  have w := b.window
  obtain ⟨wn, hwn, sh', re', rd', nx', hd'⟩ := reset_refines s.window w.shape w.runs
    s.tcb.rcv_next (by scalar_tac)
  let y : control.Tcb :=
    { x with
      timers := tt8
      scaling := false
      timestamps_active := false
      sack_peer := false
      sack_reported := false
      ecn_active := false
      batch_pending := false
      send_scale := 0#u8
      receive_scale := 0#u8
      unacked_bytes := 0#u64
      unacked_segments := 0#u64
      timing := none
      ts_recent := none
      echo_ce := false
      cwr_pending := false
      ecn_blocked_until := none
      sack_history_len := 0#usize
      keep_probes := 0#u64 }
  obtain ⟨d, hd⟩ := clear_deferred_spec W
    { s with
      tcb := y
      unsent := 0#u64
      sent := q
      ranges := rg
      window := wn
      peer := pb
      retained_syn := none }
  refine ⟨{ s with
      tcb := y
      unsent := 0#u64
      sent := q
      ranges := rg
      window := wn
      peer := pb
      retained_syn := none
      deferred := d
      deferred_len := 0#usize }, ?_, ?_⟩
  · unfold rules.TcpConnection.flush
    rw [← hx]
    have hwx : receive.Window.reset s.window x.rcv_next = ok wn := by
      rw [show x.rcv_next = s.tcb.rcv_next by rw [hx]]; exact hwn
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, hrg, hq, hpb, hwx, bind_ok]
    exact hd
  subst hx
  have now : s.tcb.now.val = t.now := r.now
  have row_none : ∀ k : Usize, k.val < 8 →
      storedRow (TimersProofs.specDeadline tt8 k.val) none := by
    intro k hk; unfold storedRow; rw [rows k.val hk]; rfl
  have r' : TcbRel y (TcpSpec.flush t) :=
    { r with
      state := rfl
      scaling := rfl
      timestampsActive := rfl
      sackPeer := rfl
      sackReported := rfl
      ecnActive := rfl
      batchPending := rfl
      peerFin := rfl
      endSent := rfl
      closeQueued := rfl
      sendScale := rfl
      receiveScale := rfl
      sndUp := by intro p; simp [TcpSpec.flush]
      rcvUp := by intro p; simp [TcpSpec.flush]
      heldFin := by intro p; simp [TcpSpec.flush]
      finSeq := by intro p; simp [TcpSpec.flush]
      userDeadline := rfl
      table := i8
      pending := row_none control.PENDING (by rw [pending_val]; omega)
      application := row_none control.APPLICATION (by rw [application_val]; omega)
      timeWait := row_none control.TIME_WAIT (by rw [time_wait_val]; omega)
      retransmit := row_none control.RETRANSMIT (by rw [retransmit_val]; omega)
      ackDue := row_none control.ACK_DUE (by rw [ack_due_val]; omega)
      probe := row_none control.PROBE (by rw [probe_val]; omega)
      override := row_none control.OVERRIDE (by rw [override_val]; omega)
      keep := row_none control.KEEP (by rw [keep_val]; omega)
      unackedBytes := rfl
      unackedSegments := rfl
      timing := rfl
      rtt := r.rtt.leave
      tsRecent := rfl
      echoCe := rfl
      cwrPending := rfl
      ecnBlocked := rfl
      sackHistoryLen := by rw [show (0#usize).val = 0 from rfl]; omega
      sackHistory := by rw [show (0#usize).val = 0 from rfl]; simp [TcpSpec.flush]
      keepProbes := rfl }
  have o := mid.outlets
  have f := mid.frame
  exact
    { body :=
        { tcb := r'
          window := ⟨sh', re', by rw [nx']; simp [TcpSpec.flush]; omega,
            by rw [rd']; rfl, by rw [hd']; exact List.Perm.refl _⟩
          send := ⟨0, [], rv, by simpa [liveStamps, TcpSpec.flush] using qv, rfl, rfl,
            by simp [TcpSpec.flush],
            ⟨fun h => by simp [TcpSpec.flush, TcpSpec.holdsSequence] at h, trivial,
              fun h => by simp [TcpSpec.flush] at h, fun _ => rfl⟩⟩
          gather := by rw [rgg]; exact b.gather
          board := board_clear_view pw pc pclear bd.span bd.una
            (by simp [TcpSpec.currentBoard, TcpSpec.flush])
          deferredLen := by simp
          deferredFull := by simp
          deferred := by simp [taken, TcpSpec.flush]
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

/-- RFC 9293 section 3.4.3: after losing sequence-space memory the
connection ends its incarnation and stays quiet for one MSL (two minutes,
section 3.4.2); the user is told the connection was reset. -/
theorem recover_core (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (c : TcpSpec.Choice) (mid : Mid W s a t [] [])
    (rcvBound : t.rcvNext + 2 ^ 32 < 2 ^ 63) :
    ∃ s', rules.TcpConnection.command_core W.asRef W.asMut W.clone W.services s .Recover =
        ok ((TcpSpec.stepCore t c .recover).2.2, s') ∧
      Mid W s' a (TcpSpec.stepCore t c .recover).1 (TcpSpec.releasedBy t c .recover)
        (TcpSpec.stepCore t c .recover).2.1 := by
  obtain ⟨s1, h1, m1⟩ := flush_mid W mid rcvBound
  obtain ⟨u, hu, huv⟩ := later_spec s.tcb.now 120000#u64
  have r1 := m1.body.tcb
  have now : s.tcb.now.val = t.now := mid.body.tcb.now
  have r' : TcbRel { s1.tcb with quiet_until := some u }
      { TcpSpec.flush t with quietUntil := some (t.now + TcpSpec.seconds 120) } :=
    { r1 with quietUntil := by simp [stored, huv, now, TcpSpec.seconds] }
  have k : Keeps (TcpSpec.flush t)
      { TcpSpec.flush t with quietUntil := some (t.now + TcpSpec.seconds 120) } := by
    constructor <;> rfl
  obtain ⟨s2, h2, -, m2⟩ := push_fx_mid W (mid_tcb m1 r' k (SendShape.keep k rfl))
    (.Notice .Reset) (by simp) (by intro p h; cases h)
  refine ⟨s2, ?_, ?_⟩
  · simp only [rules.TcpConnection.command_core, rules.TcpConnection.recover, h1, hu, bind_ok, rules.TcpConnection.tell, h2,
      TcpSpec.stepCore]
  · simp only [TcpSpec.stepCore, TcpSpec.releasedBy]
    exact m2

#print axioms clear_deferred_spec
#print axioms flush_mid
#print axioms recover_core

end TcpEngineRefines
