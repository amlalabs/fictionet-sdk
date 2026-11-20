import TcpEngineRefines.Events

/-! # The shell: the settle part of a step (`settle_spec`)

Step 7 of the TCP completion plan. The translated `settle` (lib.rs) is the
machine's `TcpSpec.Settle`: it ends a pending batch (RFC 9293 section
3.10.7.4), sends while the engine's count would send and its own work has
room, unless the quiet time holds (RFC 9293 section 3.4.3), delivers while
something is deliverable and its own work has room (sections 3.10.3 and
3.10.7.4), then records whether it stopped for room with work left
(`owed`).

The two loops are the spec's inductive `Sends` and `Delivers`, proved by
induction on them: each constructor is one turn of the Rust loop. The spec
relations exist from every state (`sends_exists`, `delivers_exists`), so the
loops end. The events and reads come from `Events` (Events.lean).

`finish_step_spec` is the end of a step: the settle runs exactly when a
poll ran, an input was taken, or a settle is owed with room for it.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- A new `owed` on both sides keeps the relation. -/
theorem Rel.with_owed {W : World B S}
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    (rel : Rel W s a) (o : Bool) : Rel W { s with owed := o } { a with owed := o } :=
  have b := rel.body
  have w := b.window
  have q := b.board
  { body :=
      { tcb := b.tcb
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
        clock := b.clock }
    outlets := ⟨rel.outlets.ip, rel.outlets.user⟩
    frame := ⟨rel.frame.pair, rel.frame.ipCapacity, rel.frame.userCapacity,
      rel.frame.batchReserve, rel.frame.choice, rel.frame.serves,
        rel.frame.recv, rel.frame.deferFits⟩
    idle := rel.idle
    owed := rfl
    stale := rel.stale
    positions := rel.positions
    cached := ⟨rel.cached.spent⟩ }

/-- The engine after the settle's first part: the pending batch ended. -/
noncomputable def ended (a : TcpSpec.Shell) : TcpSpec.Engine :=
  if a.engine.tcb.batchPending = true then
    TcpSpec.enqueue a.engine (TcpSpec.step a.engine.tcb a.choice a.engine.tcb.now .finishBatch)
  else a.engine

/-- RFC 9293 sections 3.10.3 and 3.10.7.4: `deliverable` is the spec's
`Deliverable`. -/
theorem deliverable_spec (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (a : TcpSpec.Shell)
    (rel : Rel W s a) :
    ∃ b, TcpConnection.deliverable W.asRef W.asMut W.clone W.services s = ok b ∧
      (b = true ↔ TcpSpec.Deliverable a.engine.tcb) := by
  have r := rel.body.tcb
  have hready : a.engine.tcb.ready.length = s.window.ready.val := by
    rw [← rel.body.window.ready, readyList, List.length_map, List.length_range]
  unfold TcpConnection.deliverable receive.Window.impl.ready
  simp only [bind_ok]
  refine ⟨_, rfl, ?_⟩
  unfold TcpSpec.Deliverable
  have hl := r.deliveryLimit
  have nil : a.engine.tcb.ready = [] ↔ s.window.ready.val = 0 := by
    rw [← List.length_eq_zero_iff, hready]
  have pos : (0#u64 < s.window.ready) ↔ ¬ s.window.ready.val = 0 := by
    show (0 : Nat) < s.window.ready.val ↔ _
    omega
  have zero : s.window.ready = 0#u64 ↔ s.window.ready.val = 0 := by
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact UScalar.eq_of_val_eq h
  have lim : (0#u64 < s.tcb.delivery_limit) ↔ 0 < a.engine.tcb.deliveryLimit.toNat := by
    show (0 : Nat) < s.tcb.delivery_limit.val ↔ _
    rw [hl]
  have pf := r.peerFin
  have es := r.endSent
  simp only [gt_iff_lt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, pos, zero, lim, pf,
    es, ne_eq, nil]
  cases a.engine.tcb.peerFin <;> cases a.engine.tcb.endSent <;> simp

/-! ## The send loop -/

/-- The send loop, not running, returns the engine as it is. -/
theorem settle_loop0_false (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) :
    TcpConnection.settle_loop0 W.asRef W.asMut W.clone W.services s false = ok s := by
  unfold TcpConnection.settle_loop0
  simp

/-- `dispatch` moves neither the clock nor the quiet deadline. -/
theorem dispatch_quiet (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (n : Nat) :
    (TcpSpec.dispatch t c n).1.quietUntil = t.quietUntil ∧ (TcpSpec.dispatch t c n).1.now = t.now := by
  unfold TcpSpec.dispatch TcpSpec.sendFin
  dsimp only
  split_ifs <;> exact ⟨rfl, rfl⟩

/-- `finalize` moves neither the clock nor the quiet deadline. -/
theorem finalize_quiet (before after : TcpSpec.Tcb) (c : TcpSpec.Choice) (refresh : Bool)
    (effects : List TcpSpec.Effect) :
    (TcpSpec.finalize before c refresh after effects).1.quietUntil = after.quietUntil ∧
      (TcpSpec.finalize before c refresh after effects).1.now = after.now := by
  unfold TcpSpec.finalize TcpSpec.finishEffects
  dsimp only
  apply TcpSpec.foldl_keeps (fun acc : TcpSpec.Tcb × List TcpSpec.Effect =>
    acc.1.quietUntil = after.quietUntil ∧ acc.1.now = after.now)
  · intro acc effect kept
    cases effect <;> exact kept
  · exact ⟨rfl, rfl⟩

/-- RFC 9293 section 3.4.3: a dispatch out of quiet time leaves the quiet
time over, so the next turn of the send loop is out of it too. With no saved
TIME-WAIT TCB `enqueue` keeps the step's TCB. -/
theorem dispatch_keeps_loud {e : TcpSpec.Engine} (c : TcpSpec.Choice) (n m : Nat)
    (clear : e.previousTimeWait = none)
    (loud : TcpSpec.quietBlocked e.tcb (.dispatch n) = false) :
    TcpSpec.quietBlocked (TcpSpec.enqueue e (TcpSpec.step e.tcb c e.tcb.now (.dispatch n))).tcb
      (.dispatch m) = false := by
  rw [TcpSpec.enqueue_tcb_clear _ _ clear]
  have core : TcpSpec.stepCore e.tcb c (.dispatch n) = TcpSpec.quiet (TcpSpec.dispatch e.tcb c n) :=
    rfl
  have adv : TcpSpec.advance e.tcb e.tcb.now = e.tcb := by simp [TcpSpec.advance]
  simp only [TcpSpec.step, adv, loud, Bool.false_eq_true, ↓reduceIte, core, TcpSpec.quiet]
  obtain ⟨fq, fn⟩ := finalize_quiet e.tcb (TcpSpec.dispatch e.tcb c n).1 c false
    (TcpSpec.dispatch e.tcb c n).2
  obtain ⟨dq, dn⟩ := dispatch_quiet e.tcb c n
  have loud' : e.tcb.quietUntil.any (fun d => decide (e.tcb.now < d)) = false := loud
  show (TcpSpec.finalize _ _ _ _ _).1.quietUntil.any
    (fun d => decide ((TcpSpec.finalize _ _ _ _ _).1.now < d)) = false
  rw [fq, fn, dq, dn]
  exact loud'

/-- The send loop, running, is the spec's `Sends` with the engine's count
(RFC 9293 section 3.8.6.2.1): each turn with room for the engine's own work
reads the count, dispatches it when it would send, and runs again only if
SND.NXT grew. -/
theorem sends_loop_spec (W : World B S) (ev : Events W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (P : TcpSpec.SocketPair) (L : UInt64) (c : TcpSpec.Choice) {e e' : TcpSpec.Engine}
    (sends : TcpSpec.Sends TcpSpec.engineReserve c e e') :
    ∀ (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (a : TcpSpec.Shell),
      a.engine = e → a.choice = c → Rel W s a → TcpSpec.Mid P L c e → e.tcb.Clear →
      TcpSpec.EStamp e → c.reopenTimeWait = false →
      e.tcb.quietUntil.any (fun d => decide (e.tcb.now < d)) = false →
      ∃ s', TcpConnection.settle_loop0 W.asRef W.asMut W.clone W.services s true = ok s' ∧
        Rel W s' { a with engine := e' } := by
  induction sends with
  | @stop e idle =>
    intro s a he hc rel mid clear st off _
    subst he hc
    obtain ⟨b, hb, hbiff⟩ := work_room_spec W s a rel
    refine ⟨s, ?_, rel⟩
    unfold TcpConnection.settle_loop0
    simp only [↓reduceIte, hb, bind_ok]
    by_cases room : a.engine.WorkRoom TcpSpec.engineReserve
    · have bt : b = true := hbiff.mpr room
      obtain ⟨count, hcount, hcv⟩ := ev.count s a P L rel mid clear
      obtain ⟨w, hw, hwiff⟩ := ev.would s a count P L rel mid clear st room hcv
      have wf : w = false := by
        cases w
        · rfl
        · exact absurd ⟨room, hwiff.mp rfl⟩ idle
      simp only [bt, ↓reduceIte, hcount, bind_ok, uncurry]
      simp only [hw, bind_ok, uncurry, wf, Bool.false_eq_true, ↓reduceIte]
      exact settle_loop0_false W s
    · have bf : b = false := by cases b <;> simp_all
      simp only [bf, Bool.false_eq_true, ↓reduceIte]
      exact settle_loop0_false W s
  | @grew e e₂ room would grew more ih =>
    intro s a he hc rel mid clear st off loud
    subst he hc
    obtain ⟨b, hb, hbiff⟩ := work_room_spec W s a rel
    have bt : b = true := hbiff.mpr room
    obtain ⟨count, hcount, hcv⟩ := ev.count s a P L rel mid clear
    obtain ⟨w, hw, hwiff⟩ := ev.would s a count P L rel mid clear st room hcv
    have wt : w = true := hwiff.mpr would
    obtain ⟨s3, hs3, rel3⟩ := ev.dispatch s a count P L rel mid clear st off room hcv would loud
    rw [hcv] at rel3
    obtain ⟨mid3, clear3⟩ := mid.own off clear a.engine.tcb.now
      (.dispatch (TcpSpec.ownCount a.engine.tcb a.choice)) (Or.inr (Or.inl ⟨_, rfl⟩)) room st
    have st3 := st.queue mid3.fits
    have up : s3.tcb.snd_next > s.tcb.snd_next := by
      have h3 := rel3.body.tcb.sndNext
      have h0 := rel.body.tcb.sndNext
      unfold spos at h3 h0
      show s.tcb.snd_next.val < s3.tcb.snd_next.val
      have : (s.tcb.snd_next.val : Int) < (s3.tcb.snd_next.val : Int) := by
        rw [h3, h0]; exact grew
      exact_mod_cast this
    obtain ⟨s', hs', rel'⟩ := ih s3 ⟨TcpSpec.enqueue a.engine (TcpSpec.step a.engine.tcb a.choice
      a.engine.tcb.now (.dispatch (TcpSpec.ownCount a.engine.tcb a.choice))), a.choice, a.owed,
      a.trace⟩ rfl rfl rel3 mid3 clear3 st3 off
      (dispatch_keeps_loud a.choice _ 0 mid.clear loud)
    refine ⟨s', ?_, rel'⟩
    unfold TcpConnection.settle_loop0
    simp only [↓reduceIte, hb, bind_ok, bt, hcount, uncurry]
    simp only [hw, bind_ok, uncurry, wt, ↓reduceIte, hs3, up, decide_true]
    exact hs'
  | @flat e room would flat =>
    intro s a he hc rel mid clear st off loud
    subst he hc
    obtain ⟨b, hb, hbiff⟩ := work_room_spec W s a rel
    have bt : b = true := hbiff.mpr room
    obtain ⟨count, hcount, hcv⟩ := ev.count s a P L rel mid clear
    obtain ⟨w, hw, hwiff⟩ := ev.would s a count P L rel mid clear st room hcv
    have wt : w = true := hwiff.mpr would
    obtain ⟨s3, hs3, rel3⟩ := ev.dispatch s a count P L rel mid clear st off room hcv would loud
    rw [hcv] at rel3
    have down : ¬ s3.tcb.snd_next > s.tcb.snd_next := by
      have h3 := rel3.body.tcb.sndNext
      have h0 := rel.body.tcb.sndNext
      unfold spos at h3 h0
      show ¬ s.tcb.snd_next.val < s3.tcb.snd_next.val
      intro lt
      have : (s.tcb.snd_next.val : Int) < (s3.tcb.snd_next.val : Int) := by exact_mod_cast lt
      rw [h3, h0] at this
      exact flat this
    refine ⟨s3, ?_, rel3⟩
    unfold TcpConnection.settle_loop0
    simp only [↓reduceIte, hb, bind_ok, bt, hcount, uncurry]
    simp only [hw, bind_ok, uncurry, wt, ↓reduceIte, hs3, down, decide_false]
    exact settle_loop0_false W s3

/-! ## The delivery loop -/

/-- The delivery loop, running, is the spec's `Delivers`. -/
theorem delivers_loop_spec (W : World B S)
    (ev : Events W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (P : TcpSpec.SocketPair) (L : UInt64) (c : TcpSpec.Choice) {e e' : TcpSpec.Engine}
    (delivers : TcpSpec.Delivers TcpSpec.engineReserve c e e') :
    ∀ (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (a : TcpSpec.Shell),
      a.engine = e → a.choice = c → Rel W s a → TcpSpec.Mid P L c e → e.tcb.Clear →
      TcpSpec.EStamp e → c.reopenTimeWait = false →
      ∃ s', TcpConnection.settle_loop1 W.asRef W.asMut W.clone W.services s true = ok s' ∧
        Rel W s' { a with engine := e' } := by
  induction delivers with
  | @stop e idle =>
    intro s a he hc rel _ _ _ _
    subst he hc
    obtain ⟨b, hb, hbiff⟩ := deliverable_spec W s a rel
    obtain ⟨r, hr, hriff⟩ := work_room_spec W s a rel
    have no : (b && r) = false := by
      cases b <;> cases r <;> simp_all
    refine ⟨s, ?_, rel⟩
    unfold TcpConnection.settle_loop1
    simp only [↓reduceIte, hb, hr, bind_ok, no, Bool.false_eq_true]
    unfold TcpConnection.settle_loop1
    simp
  | @deliver e e₂ ready room more ih =>
    intro s a he hc rel mid clear st off
    subst he hc
    obtain ⟨b, hb, hbiff⟩ := deliverable_spec W s a rel
    obtain ⟨r, hr, hriff⟩ := work_room_spec W s a rel
    have yes : (b && r) = true := by
      rw [Bool.and_eq_true]; exact ⟨hbiff.mpr ready, hriff.mpr room⟩
    obtain ⟨s3, hs3, rel3⟩ := ev.deliver s a P L rel mid clear st off room ready
    obtain ⟨mid3, clear3⟩ := mid.own off clear a.engine.tcb.now .deliver (Or.inr (Or.inr rfl)) room st
    obtain ⟨s', hs', rel'⟩ := ih s3 ⟨TcpSpec.enqueue a.engine (TcpSpec.step a.engine.tcb a.choice
      a.engine.tcb.now .deliver), a.choice, a.owed, a.trace⟩ rfl rfl rel3 mid3 clear3
      (st.queue mid3.fits) off
    refine ⟨s', ?_, rel'⟩
    unfold TcpConnection.settle_loop1
    simp only [↓reduceIte, hb, hr, bind_ok, yes, hs3]
    exact hs'

/-! ## The settle -/

/-- The translated `settle` is the machine's `Settle`, from the relation,
the between-parts invariant and E10. -/
theorem settle_spec (W : World B S) (ev : Events W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (P : TcpSpec.SocketPair) (L : UInt64)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (a : TcpSpec.Shell)
    (rel : Rel W s a) (mid : TcpSpec.Mid P L a.choice a.engine) (st : TcpSpec.EStamp a.engine)
    (off : a.choice.reopenTimeWait = false) :
    ∃ s' a', TcpConnection.settle W.asRef W.asMut W.clone W.services s = ok s' ∧
      TcpSpec.Settle TcpSpec.engineReserve a a' ∧ Rel W s' a' := by
  -- The batch.
  have first : ∃ s1, (if s.tcb.batch_pending then
        TcpConnection.finish_batch_event W.asRef W.asMut W.clone W.services s else ok s) = ok s1 ∧
      Rel W s1 { a with engine := ended a } := by
    have bp := rel.body.tcb.batchPending
    unfold ended
    cases hb : a.engine.tcb.batchPending
    · rw [hb] at bp
      simp only [bp, Bool.false_eq_true, ↓reduceIte]
      exact ⟨s, rfl, rel⟩
    · rw [hb] at bp
      simp only [bp, ↓reduceIte]
      exact ev.finishBatch s a P L rel mid st off hb
  obtain ⟨s1, hs1, rel1⟩ := first
  generalize he1 : ended a = e₁ at rel1
  have inv1 : (TcpSpec.Mid P L a.choice e₁ ∧ e₁.tcb.Clear) ∧ TcpSpec.EStamp e₁ := by
    rw [← he1]
    unfold ended
    split
    · have m := mid.endBatch off
      exact ⟨m, st.queue m.1.fits⟩
    · rename_i b
      exact ⟨⟨mid, mid.batched.clear (by simpa using b)⟩, st⟩
  -- The quiet time.
  have hq : stored s1.tcb.quiet_until e₁.tcb.quietUntil := rel1.body.tcb.quietUntil
  have hnow : s1.tcb.now.val = e₁.tcb.now := rel1.body.tcb.now
  have clock : @LT.lt Nat instLTNat e₁.tcb.now TcpSpec.horizon := rel1.body.clock
  have big : TcpSpec.horizon < far := by unfold TcpSpec.horizon far; decide
  unfold stored at hq
  have hqn : s1.tcb.quiet_until = none →
      e₁.tcb.quietUntil.any (fun d => decide (e₁.tcb.now < d)) = false := by
    intro h
    rw [h] at hq
    cases hs : e₁.tcb.quietUntil with
    | none => rfl
    | some _ => rw [hs] at hq; cases hq
  have hqs : ∀ d, s1.tcb.quiet_until = some d →
      e₁.tcb.quietUntil.any (fun d => decide (e₁.tcb.now < d)) = decide (s1.tcb.now < d) := by
    intro d h
    rw [h] at hq
    cases hs : e₁.tcb.quietUntil with
    | none => rw [hs] at hq; cases hq
    | some d' =>
      rw [hs] at hq
      simp only [Option.map_some, Option.some.injEq] at hq
      simp only [Option.any_some]
      apply decide_eq_decide.mpr
      show _ ↔ s1.tcb.now.val < d.val
      rw [hnow, hq]
      constructor
      · intro h; exact Nat.lt_min.mpr ⟨h, Nat.lt_trans clock big⟩
      · intro h; exact Nat.lt_of_lt_of_le h (Nat.min_le_left _ _)
  have same : ∀ o, s1.tcb.quiet_until = o →
      ({ s1 with tcb := { s1.tcb with quiet_until := o } } :
        TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) = s1 := by
    intro o h
    subst h
    rfl
  -- The send loop.
  have second : ∃ e₂ s2, (if e₁.tcb.quietUntil.any (fun d => decide (e₁.tcb.now < d)) then
        e₂ = e₁ else TcpSpec.Sends TcpSpec.engineReserve a.choice e₁ e₂) ∧
      TcpConnection.settle_loop0 W.asRef W.asMut W.clone W.services s1
        (!e₁.tcb.quietUntil.any (fun d => decide (e₁.tcb.now < d))) = ok s2 ∧
      Rel W s2 { a with engine := e₂ } := by
    cases hq' : e₁.tcb.quietUntil.any (fun d => decide (e₁.tcb.now < d))
    · obtain ⟨e₂, sends⟩ := TcpSpec.sends_exists TcpSpec.engineReserve a.choice e₁
      obtain ⟨s2, hs2, rel2⟩ := sends_loop_spec W ev P L a.choice sends s1
        { a with engine := e₁ } rfl rfl rel1 inv1.1.1 inv1.1.2 inv1.2 off hq'
      exact ⟨e₂, s2, by simpa using sends, by simpa using hs2, rel2⟩
    · exact ⟨e₁, s1, by simp, by simpa using settle_loop0_false W s1, rel1⟩
  obtain ⟨e₂, s2, sends, hs2, rel2⟩ := second
  have inv2 : (TcpSpec.Mid P L a.choice e₂ ∧ e₂.tcb.Clear) ∧ TcpSpec.EStamp e₂ := by
    split at sends
    · rw [sends]; exact inv1
    · exact sends.mid off inv1.1.1 inv1.1.2 inv1.2
  -- The delivery loop.
  obtain ⟨e₃, delivers⟩ := TcpSpec.delivers_exists_below TcpSpec.engineReserve a.choice off _ e₂
    inv2.1.1.clear rfl
  obtain ⟨s3, hs3, rel3⟩ := delivers_loop_spec W ev P L a.choice delivers s2
    { a with engine := e₂ } rfl rfl rel2 inv2.1.1 inv2.1.2 inv2.2 off
  have mid3 := (delivers.mid off inv2.1.1 inv2.1.2 inv2.2).1.1
  -- What is left.
  have r3 : Rel W s3 { a with engine := e₃ } := by simpa using rel3
  have hf := ev.finReady s3 { a with engine := e₃ } P L r3 mid3
  obtain ⟨d, hd, hdiff⟩ := deliverable_spec W s3 { a with engine := e₃ } r3
  obtain ⟨w, hw, hwiff⟩ := work_room_spec W s3 { a with engine := e₃ } r3
  have hu : decide (s3.unsent > 0#u64) = decide (e₃.tcb.unsent ≠ []) := by
    obtain ⟨-, -, -, -, hlen, -⟩ := r3.body.send
    have : s3.unsent.val ≠ 0 ↔ e₃.tcb.unsent ≠ [] := by
      rw [ne_eq, ne_eq, ← List.length_eq_zero_iff, ← hlen]
    apply decide_eq_decide.mpr
    rw [← this]
    show (0 : Nat) < s3.unsent.val ↔ _
    omega
  let o := (!w) && ((decide (s3.unsent > 0#u64) || TcpSpec.finReady e₃.tcb) || d)
  have key : ∀ (X : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (q : Bool),
      X = s1 → q = (!e₁.tcb.quietUntil.any (fun d => decide (e₁.tcb.now < d))) →
      TcpConnection.settle_loop0 W.asRef W.asMut W.clone W.services X q = ok s2 := by
    intro X q hX hq'
    rw [hX, hq']
    exact hs2
  refine ⟨{ s3 with owed := o }, { a with engine := e₃, owed := o }, ?_, ?_, ?_⟩
  · unfold TcpConnection.settle
    simp only [hs1, bind_ok]
    split
    · rename_i h
      simp only [bind_ok, uncurry]
      rw [key]
      · simp only [bind_ok, hs3, hf, hd, hw]
        cases w <;> rfl
      · rw [← h]
      · rw [hqn h]; simp
    · rename_i d0 h
      simp only [bind_ok, uncurry]
      rw [key]
      · simp only [bind_ok, hs3, hf, hd, hw]
        cases w <;> rfl
      · rfl
      · rw [hqs d0 h]; simp
  · unfold TcpSpec.Settle
    refine ⟨e₂, e₃, ?_, delivers, rfl, rfl, rfl, ?_⟩
    · show (if (ended a).tcb.quietUntil.any (fun d => decide ((ended a).tcb.now < d)) then
          e₂ = ended a else TcpSpec.Sends TcpSpec.engineReserve a.choice (ended a) e₂)
      rw [he1]; exact sends
    · show o = true ↔ _
      rw [← hwiff, ← hdiff]
      simp only [o, hu, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.or_eq_true,
        decide_eq_true_eq]
      cases w <;> simp [or_assoc]
  · exact Rel.with_owed (a := { a with engine := e₃ }) r3 o

/-! ## The end of a step -/

/-- The translated `finish_step`: the settle runs, and the step answers
that it did something, exactly when a poll ran or an input was taken
(`did`), or a settle is owed with room for it. Otherwise nothing changes. -/
theorem finish_step_spec (W : World B S)
    (ev : Events W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (P : TcpSpec.SocketPair) (L : UInt64)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (a : TcpSpec.Shell)
    (rel : Rel W s a) (mid : TcpSpec.Mid P L a.choice a.engine) (st : TcpSpec.EStamp a.engine)
    (off : a.choice.reopenTimeWait = false) (did : Bool) :
    ∃ r s' a', TcpConnection.finish_step W.asRef W.asMut W.clone W.services s did = ok (r, s') ∧
      Rel W s' a' ∧
      ((did = true ∨ (a.owed = true ∧ a.engine.WorkRoom TcpSpec.engineReserve)) →
        r = true ∧ TcpSpec.Settle TcpSpec.engineReserve a a') ∧
      (¬ (did = true ∨ (a.owed = true ∧ a.engine.WorkRoom TcpSpec.engineReserve)) →
        r = false ∧ a' = a ∧ s' = s) := by
  obtain ⟨b, hb, hbiff⟩ := work_room_spec W s a rel
  have ho := rel.owed
  by_cases ran : did = true ∨ (a.owed = true ∧ a.engine.WorkRoom TcpSpec.engineReserve)
  · obtain ⟨s', a', hs', settle, rel'⟩ := settle_spec W ev P L s a rel mid st off
    have go : (did || (s.owed && b)) = true := by
      rw [ho]
      rcases ran with h | ⟨h1, h2⟩
      · simp [h]
      · simp [h1, hbiff.mpr h2]
    refine ⟨true, s', a', ?_, rel', fun _ => ⟨rfl, settle⟩, fun no => absurd ran no⟩
    unfold TcpConnection.finish_step
    simp only [hb, bind_ok, hs']
    revert go; cases did <;> cases s.owed <;> cases b <;> simp
  · have stop : (did || (s.owed && b)) = false := by
      rw [ho]
      simp only [not_or, not_and] at ran
      cases hd : did
      · cases ho' : a.owed
        · simp
        · have : ¬ a.engine.WorkRoom TcpSpec.engineReserve := ran.2 ho'
          have bf : b = false := by cases b <;> simp_all
          simp [bf]
      · exact absurd hd ran.1
    refine ⟨false, s, a, ?_, rel, fun h => absurd h ran, fun _ => ⟨rfl, rfl, rfl⟩⟩
    unfold TcpConnection.finish_step
    simp only [hb, bind_ok]
    revert stop; cases did <;> cases s.owed <;> cases b <;> simp

#print axioms deliverable_spec
#print axioms sends_loop_spec
#print axioms delivers_loop_spec
#print axioms settle_spec
#print axioms finish_step_spec

end TcpEngineRefines
