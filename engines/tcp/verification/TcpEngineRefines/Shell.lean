import TcpEngineRefines.Wake

/-! # The shell: the clock part of a step (`time_spec`)

Step 7 of the TCP completion plan, its first statement (Astra TCP-S2):
the translated `TcpConnection::time` (lib.rs) is the machine's clock part,
`TcpSpec.Clock engineReserve c POLLS`, at the machine's `target` (decision
1: never behind the clock, never past `horizon - 1`, the Rust
`control::LAST`).

Each turn of the Rust loop reads `next_deadline` (`next_deadline_spec`):

- no deadline, or the earliest past the target: the clock moves to the
  target (`Clock.rest`; every deadline is past it, `next_least`);
- the earliest at or before the target with no room for the engine's own
  work (`work_room_spec`): the loop stops and the clock stays
  (`Clock.stall`);
- with room: one poll at the target (`Clock.service`), then the next turn;
- after `POLLS` polls: the loop stops (`Clock.out`).

The poll is an event, and its proof is the trunk's `poll_event` wrapper
over the `poll` core (steps 5 and 7). `time_spec` takes it as the
hypothesis `PollEvent W`, stated as the wrapper's conclusion: from `Rel`,
the machine's between-parts invariant (`TcpSpec.Mid`), E10 (`TcpSpec.EStamp`,
which the machine's `Inv` carries and every part of a step keeps) and room for the
engine's own work, `poll_event` at a target inside the domain returns and
is related to the spec's `poll` at that target. `refines_of_cores`
discharges it from the cores.

The flag. The Rust loop carries `did` and sets it at each poll; `Clock`'s
flag says whether a poll ran. The loop returns `did || flag`.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-! ## The spec's earliest deadline -/

/-- Every deadline a poll services is at or after `nextDeadline`. -/
theorem next_least (t : TcpSpec.Tcb) {d : TcpSpec.Tick} (h : TcpSpec.nextDeadline t = some d) :
    ∀ x ∈ TcpSpec.deadlines t, d ≤ x := by
  intro x hx
  have up : Up (TcpSpec.nextDeadline t) x := by
    unfold TcpSpec.nextDeadline
    exact (up_foldl _ none x).mpr (Or.inr ⟨x, hx, Nat.le_refl _⟩)
  obtain ⟨m, hm, le⟩ := up
  rw [h] at hm
  cases hm
  exact le

/-- With no `nextDeadline`, there is no deadline. -/
theorem next_none (t : TcpSpec.Tcb) (h : TcpSpec.nextDeadline t = none) :
    ∀ x ∈ TcpSpec.deadlines t, False := by
  intro x hx
  have up : Up (TcpSpec.nextDeadline t) x := by
    unfold TcpSpec.nextDeadline
    exact (up_foldl _ none x).mpr (Or.inr ⟨x, hx, Nat.le_refl _⟩)
  obtain ⟨m, hm, -⟩ := up
  rw [h] at hm
  cases hm

/-! ## Moving the clock -/

/-- RFC 9293 section 3.10.8: `Tcb::advance` is `TcpSpec.advance`, and the
moved engine is related to the moved machine while the target is inside
the domain. -/
theorem advance_rel (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (a : TcpSpec.Shell)
    (rel : Rel W s a) (target : U64) (inside : target.val < TcpSpec.horizon) :
    ∃ t', control.Tcb.advance s.tcb target = ok t' ∧
      Rel W { s with tcb := t' }
        { a with engine := { a.engine with tcb := TcpSpec.advance a.engine.tcb target.val } } := by
  obtain ⟨m, hm, hmv⟩ := TableProofs.ok_of_spec (max64_spec s.tcb.now target)
  have now := rel.body.tcb.now
  have clock : @LT.lt Nat instLTNat a.engine.tcb.now TcpSpec.horizon := rel.body.clock
  have hnow : m.val = max a.engine.tcb.now target.val := by rw [hmv, now]
  have hclock : max a.engine.tcb.now target.val < TcpSpec.horizon := Nat.max_lt.mpr ⟨clock, inside⟩
  have b := rel.body
  have w := b.window
  have q := b.board
  refine ⟨{ s.tcb with now := m }, by unfold control.Tcb.advance; simp only [hm, bind_ok], ?_⟩
  exact
    { body :=
        { tcb := { b.tcb with now := hnow }
          window := ⟨w.shape, w.runs, w.next, w.ready, w.held⟩
          send := by
            obtain ⟨base, text, rv, sv, hu, hu2, htext, c⟩ := b.send
            exact ⟨base, text, rv, sv, hu, hu2, htext, ⟨c.cursor, c.packed, c.fin, c.quiet⟩⟩
          gather := b.gather
          board := ⟨q.words, q.span, q.una, q.marked, q.clear, q.count⟩
          deferredLen := b.deferredLen
          deferredFull := b.deferredFull
          deferred := b.deferred
          deferredExact := b.deferredExact
          retained := b.retained
          retainedExact := b.retainedExact
          retainedFormed := b.retainedFormed
          options := b.options
          sentCapacity := b.sentCapacity
          recvFits := b.recvFits
          sackFits := b.sackFits
          clock := hclock }
      outlets := ⟨rel.outlets.ip, rel.outlets.user⟩
      frame := ⟨rel.frame.pair, rel.frame.ipCapacity, rel.frame.userCapacity,
        rel.frame.batchReserve, rel.frame.choice, rel.frame.serves,
        rel.frame.recv, rel.frame.deferFits⟩
      idle := rel.idle
      owed := rel.owed
      stale := rel.stale
      positions := have p := rel.positions
        ⟨p.base, p.rcvHigh, p.window, p.scale, p.sendCapacity, p.sendEnd, p.sendWindow,
          p.peerWindow⟩
      -- `Engine.Spent` does not read the clock.
      cached := ⟨rel.cached.spent⟩ }

/-! ## The loop -/

/-- The poll event, as the trunk's `poll_event` wrapper states it: from the
relation, the between-parts invariant, a clear batch, E10 (`EStamp`, which
`Rel.stale` after the poll needs: `stale` alone is not inductive) and room for the
engine's own work, `poll_event` at a target from the clock to inside the
domain returns, related to the spec's `poll` at that target. -/
def PollEvent (W : World B S) (SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize) :
    Prop :=
  ∀ (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (a : TcpSpec.Shell)
    (target : U64) (P : TcpSpec.SocketPair) (L : UInt64),
    Rel W s a → TcpSpec.Mid P L a.choice a.engine → a.engine.tcb.Clear → TcpSpec.EStamp a.engine →
    a.choice.reopenTimeWait = false → a.engine.WorkRoom TcpSpec.engineReserve →
    a.engine.tcb.now ≤ target.val → target.val < TcpSpec.horizon →
    ∃ s', TcpConnection.poll_event W.asRef W.asMut W.clone W.services s target = ok s' ∧
      Rel W s' { a with
                 engine := TcpSpec.enqueue a.engine (TcpSpec.step a.engine.tcb a.choice target.val .poll) }

theorem polls_val : POLLS.val = TcpSpec.engineReserve.polls := by
  unfold POLLS; rfl

/-- The translated time loop, `n` turns left, is the machine's `Clock` with
`n` polls, and keeps the relation. -/
theorem time_loop_spec (W : World B S) (poll : PollEvent W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (P : TcpSpec.SocketPair) (L : UInt64) (target : U64) (inside : target.val < TcpSpec.horizon) :
    ∀ (n : Nat) (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
      (a : TcpSpec.Shell) (did : Bool) (polls : Usize),
      polls.val + n = POLLS.val → Rel W s a → TcpSpec.Mid P L a.choice a.engine →
      a.engine.tcb.Clear → TcpSpec.EStamp a.engine → a.choice.reopenTimeWait = false →
      a.engine.tcb.now ≤ target.val →
      ∃ flag s' e', TcpConnection.time_loop W.asRef W.asMut W.clone W.services s target did polls =
          ok (did || flag, s') ∧
        TcpSpec.Clock TcpSpec.engineReserve a.choice n a.engine target.val flag e' ∧
        Rel W s' { a with engine := e' } := by
  intro n
  induction n with
  | zero =>
    intro s a did polls hp rel _ _ _ _ _
    refine ⟨false, s, a.engine, ?_, .out, rel⟩
    unfold TcpConnection.time_loop
    have : ¬ polls < POLLS := by
      have : polls.val = POLLS.val := by omega
      scalar_tac
    simp only [this, ↓reduceIte, Bool.or_false]
  | succ n ih =>
    intro s a did polls hp rel mid clear st off le
    have lt : polls < POLLS := by
      have : polls.val < POLLS.val := by omega
      scalar_tac
    have pv : POLLS.val = 4 := polls_val
    obtain ⟨p1, hp1, hp1v⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := polls) (y := 1#usize)
      (by scalar_tac))
    obtain ⟨r, hr, hrv⟩ := next_deadline_spec W s a rel
    have now := rel.body.tcb.now
    have big : TcpSpec.horizon < far := by unfold TcpSpec.horizon far; decide
    -- The clock moves to the target: every deadline is past it.
    have rest : (∀ d ∈ TcpSpec.deadlines a.engine.tcb, target.val < d) →
        ∃ t', control.Tcb.advance s.tcb target = ok t' ∧
          Rel W { s with tcb := t' }
            { a with engine := { a.engine with tcb := TcpSpec.advance a.engine.tcb target.val } } :=
      fun _ => advance_rel W s a rel target inside
    unfold TcpConnection.time_loop
    simp only [lt, ↓reduceIte, hp1, hr, bind_ok]
    cases hn : TcpSpec.nextDeadline a.engine.tcb with
    | none =>
      rw [hn] at hrv
      cases r with
      | some _ => cases hrv
      | none =>
        obtain ⟨t', ht, rel'⟩ := rest (fun d hd => (next_none _ hn d hd).elim)
        refine ⟨false, _, _, by simp only [ht, bind_ok, Bool.or_false], .rest ?_, rel'⟩
        exact fun d hd => (next_none _ hn d hd).elim
    | some d =>
      rw [hn] at hrv
      cases r with
      | none => cases hrv
      | some x =>
        simp only [Option.map_some, Option.some.injEq] at hrv
        have hx : x.val = @min Nat instMinNat d far := hrv
        by_cases due : d ≤ target.val
        · have due' : @LE.le Nat instLENat d target.val := due
          have xle : x ≤ target := by show x.val ≤ target.val; rw [hx]; omega
          simp only [xle, ↓reduceIte]
          obtain ⟨b, hb, hbiff⟩ := work_room_spec W s a rel
          simp only [hb, bind_ok]
          by_cases room : a.engine.WorkRoom TcpSpec.engineReserve
          · have bt : b = true := hbiff.mpr room
            simp only [bt, ↓reduceIte]
            obtain ⟨s1, hs1, rel1⟩ := poll s a target P L rel mid clear st off room le inside
            simp only [hs1, bind_ok]
            obtain ⟨mid1, clear1⟩ := mid.own off clear target.val .poll (Or.inl rfl) room st
            have le1 : (TcpSpec.enqueue a.engine
                (TcpSpec.step a.engine.tcb a.choice target.val .poll)).tcb.now ≤ target.val := by
              rw [TcpSpec.enqueue_step_now]
              exact Nat.max_le.mpr ⟨le, Nat.le_refl _⟩
            obtain ⟨flag, s', e', hl, clock, rel'⟩ :=
              ih s1 { a with
                      engine := TcpSpec.enqueue a.engine (TcpSpec.step a.engine.tcb a.choice target.val .poll) } true p1
                (by rw [hp1v]; scalar_tac) rel1 mid1 clear1 (st.queue mid1.fits) off le1
            refine ⟨true, s', e', ?_, .service hn due room clock, rel'⟩
            rw [hl]
            simp
          · have bf : b = false := by cases b <;> simp_all
            simp only [bf, Bool.false_eq_true, ↓reduceIte]
            exact ⟨false, s, a.engine, by simp, .stall hn due room, rel⟩
        · have due' : ¬ @LE.le Nat instLENat d target.val := due
          have xgt : ¬ x ≤ target := by show ¬ x.val ≤ target.val; rw [hx]; omega
          simp only [xgt, ↓reduceIte]
          have clear : ∀ y ∈ TcpSpec.deadlines a.engine.tcb, target.val < y := by
            intro y hy
            have least : @LE.le Nat instLENat d y := next_least _ hn y hy
            show @LT.lt Nat instLTNat target.val y
            omega
          obtain ⟨t', ht, rel'⟩ := rest clear
          exact ⟨false, _, _, by simp only [ht, bind_ok, Bool.or_false], .rest clear, rel'⟩

theorem last_spec : control.LAST ⦃ l => l.val = TcpSpec.horizon - 1 ⦄ := by
  unfold control.LAST
  obtain ⟨h, eh, hv⟩ := TableProofs.ok_of_spec horizon_spec
  simp only [eh, bind_ok]
  have : 1 ≤ h.val := by rw [hv]; unfold TcpSpec.horizon; decide
  step*

/-- The translated `time` is the machine's clock part: `Clock` with
`POLLS` polls at the machine's `target`, from any related state the
between-parts invariant and E10 hold in with a clear batch. -/
theorem time_spec (W : World B S) (poll : PollEvent W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (P : TcpSpec.SocketPair) (L : UInt64)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (a : TcpSpec.Shell)
    (rel : Rel W s a) (mid : TcpSpec.Mid P L a.choice a.engine) (clear : a.engine.tcb.Clear)
    (st : TcpSpec.EStamp a.engine)
    (off : a.choice.reopenTimeWait = false) (now : U64) :
    ∃ flag s' e', TcpConnection.time W.asRef W.asMut W.clone W.services s now = ok (flag, s') ∧
      TcpSpec.Clock TcpSpec.engineReserve a.choice TcpSpec.engineReserve.polls a.engine
        (TcpSpec.target a.engine.tcb.now now.val) flag e' ∧
      Rel W s' { a with engine := e' } := by
  have hn := rel.body.tcb.now
  have clock : @LT.lt Nat instLTNat a.engine.tcb.now TcpSpec.horizon := rel.body.clock
  obtain ⟨m, hm, hmv⟩ := TableProofs.ok_of_spec (max64_spec s.tcb.now now)
  obtain ⟨l, hl, hlv⟩ := TableProofs.ok_of_spec last_spec
  obtain ⟨g, hg, hgv⟩ := TableProofs.ok_of_spec (min64_spec m l)
  have gt : g.val = TcpSpec.target a.engine.tcb.now now.val := by
    rw [hgv, hmv, hlv, hn]; rfl
  have inside : g.val < TcpSpec.horizon := by
    rw [gt]; exact TcpSpec.target_lt_horizon _ _
  have le : a.engine.tcb.now ≤ g.val := by
    rw [gt]; exact TcpSpec.le_target _ clock
  obtain ⟨flag, s', e', hloop, hc, rel'⟩ :=
    time_loop_spec W poll P L g inside TcpSpec.engineReserve.polls s a false 0#usize
      (by rw [polls_val]; rfl) rel mid clear st off le
  refine ⟨flag, s', e', ?_, by rw [← gt]; exact hc, rel'⟩
  unfold TcpConnection.time
  simp only [hm, hl, hg, bind_ok, hloop, Bool.false_or]

#print axioms advance_rel
#print axioms time_loop_spec
#print axioms time_spec

end TcpEngineRefines
