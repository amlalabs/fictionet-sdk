import TcpEngineRefines.Settle
import TcpEngineRefines.Reads

/-! # The shell: a whole step (`below_spec`, `above_spec`)

Step 7 of the TCP completion plan. The translated `SM::step` of each side
(lib.rs) reads the room for its first input, brings the clock to the
caller's time (`time_spec`), takes inputs while the source gives them and
the room after each holds (`step_loop`), then ends the step
(`finish_step_spec`): a settle when a poll ran, an input was taken or a
settle is owed with room, and the answer `now`; otherwise the wake. That is
the machine's `StepWith` (TcpSpec/Shell.lean) with the inputs the source
gave, in order.

`below_loop_spec` and `above_loop_spec` are the loops, by well-founded
induction on the outlet's rank: each input taken is a give of the outlet,
which lowers its measure. `below_spec` and `above_spec` are the two
`Machines.StepRefines` fields of `Machines.Refines`, over `Events`.

The answer. A step that settled answers `now`, which is `did = true`. A
step that did not answers the wake of the state it ends in, and that wake
is not `now`: the step's spec form says it did nothing, so by the machine's
`Progress` (`shell_progress`) the state is the one a neighbor saw before and
its wake had not come (`worksBelow`, `quietBelow`).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- What a step's inputs do to the engine, as `StepWith` states it: none
leaves it; the first is taken, then each later one with room before it. -/
def InputsTaken {X : Type} (T : TcpSpec.Engine → X → TcpSpec.Engine → Prop) (e : TcpSpec.Engine) :
    List X → TcpSpec.Engine → Prop
  | [], e' => e' = e
  | x :: rest, e' => ∃ m, T e x m ∧ TcpSpec.Takes TcpSpec.engineReserve T m rest e'

/-- Inputs taken with room before the first are `Takes`. -/
theorem InputsTaken.takes {X : Type} {T : TcpSpec.Engine → X → TcpSpec.Engine → Prop}
    {e e' : TcpSpec.Engine} {xs : List X}
    (room : xs ≠ [] → ¬ e.Spent ∧ e.Room TcpSpec.engineReserve) (h : InputsTaken T e xs e') :
    TcpSpec.Takes TcpSpec.engineReserve T e xs e' := by
  cases xs with
  | nil =>
    have h' : e' = e := h
    rw [h']
    exact .nil
  | cons x rest =>
    obtain ⟨m, t, more⟩ := h
    exact .cons (room (by simp)) t more

/-- The room for input from below, read inside a step (`room_below_spec`). -/
theorem room_below_read (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (a : TcpSpec.Shell)
    (rel : Rel W s a) :
    ∃ r, TcpConnection.room_below W.asRef W.asMut W.clone W.services s = ok r ∧
      (r = true ↔ ¬ a.engine.Spent ∧ a.engine.Room TcpSpec.engineReserve) :=
  room_below_spec W a (s := s) (a := (a, ⟨[], [], [], []⟩)) rel

/-- The room for commands, read inside a step (`room_above_spec`). -/
theorem room_above_read (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (a : TcpSpec.Shell)
    (rel : Rel W s a) :
    ∃ r, TcpConnection.room_above W.asRef W.asMut W.clone W.services s = ok r ∧
      (r = true ↔ ¬ a.engine.Spent ∧ a.engine.tcb.batchPending = false ∧
        a.engine.Room TcpSpec.engineReserve) :=
  room_above_spec W a (s := s) (a := (a, ⟨[], [], [], []⟩)) rel

/-- The relation does not read the ghost trace. -/
theorem Rel.with_trace {W : World B S}
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    (rel : Rel W s a) (tr : Machines.Trace TcpSpec.Below TcpSpec.Effect TcpSpec.Command
      TcpSpec.IpOutput) : Rel W s { a with trace := tr } :=
  { body := rel.body
    outlets := ⟨rel.outlets.ip, rel.outlets.user⟩
    frame := ⟨rel.frame.pair, rel.frame.ipCapacity, rel.frame.userCapacity,
      rel.frame.batchReserve, rel.frame.choice, rel.frame.serves,
        rel.frame.recv, rel.frame.deferFits⟩
    idle := rel.idle
    owed := rel.owed
    stale := rel.stale
    positions := rel.positions
    cached := ⟨rel.cached.spent⟩ }

/-! ## The input loops -/

/-- The loop of inputs from below: while it runs, each input the source
gives is the spec's `TakeBelow`, and it runs again with the room after it.
It ends when the source gives none or the room is gone. -/
theorem below_loop_spec (W : World B S)
    (ev : Events W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (P : TcpSpec.SocketPair) (L : UInt64) (c : TcpSpec.Choice) (off : c.reopenTimeWait = false)
    {I Bo : Type} (src : Source I (stack.Up (types.Below B)))
    (O : Machines.Outlet Bo (types.Below B)) (Rs : I → Bo → Prop)
    (hs : Machines.SourceRefines src O Rs) :
    ∀ (b : Bo) (i : I) (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
      (a : TcpSpec.Shell) (going did : Bool),
      a.choice = c → Rel W s a → TcpSpec.Mid P L c a.engine → TcpSpec.EStamp a.engine →
      (going = true → a.engine.Free TcpSpec.engineReserve.ip TcpSpec.engineReserve.user) →
      (going = true → a.engine.tcb.Within 1) → (going = true → a.engine.tcb.WordsWithin 1) →
      Rs i b →
      ∃ s' i' did' xs b' e',
        TcpConnection.Insts.Fictionet_coreSMUpBelow.step_loop W.asRef W.asMut W.clone W.services src s i
          going did = ok (s', i', did') ∧
        Machines.Gives O.give b xs b' ∧ Rs i' b' ∧ Rel W s' { a with engine := e' } ∧
        (did' = true ↔ did = true ∨ xs ≠ []) ∧ (going = false → xs = []) ∧
        InputsTaken (TcpSpec.TakeBelow W.source c) a.engine (xs.map (below W.view)) e' ∧
        (going = true → O.holds b → xs ≠ []) := by
  intro b
  induction ((InvImage.wf O.measure O.rank.wf).apply b) with
  | intro b _ ih =>
  intro i s a going did hc rel mid st free near words rs
  subst hc
  cases going with
  | false =>
    refine ⟨s, i, did, [], b, a.engine, ?_, .nil b, rs, rel, by simp, fun _ => rfl, rfl,
      fun h => by cases h⟩
    unfold TcpConnection.Insts.Fictionet_coreSMUpBelow.step_loop
    simp
  | true =>
    obtain ⟨o, i1, b1, hnext, give, rs1⟩ := hs.next i b rs
    cases o with
    | none =>
      have nh := O.none_same give
      refine ⟨s, i1, did, [], b1, a.engine, ?_, .none give (.nil b1), rs1, rel, (by simp),
        (fun h => by cases h), rfl, fun _ h => absurd h nh.1⟩
      unfold TcpConnection.Insts.Fictionet_coreSMUpBelow.step_loop
      simp only [↓reduceIte, hnext, bind_ok, uncurry]
      unfold TcpConnection.Insts.Fictionet_coreSMUpBelow.step_loop
      simp
    | some x =>
      have fr := free rfl
      obtain ⟨s1, e1, hs1, take, rel1⟩ := ev.below s a x P L rel (near rfl) mid st off fr
      have mid1 := take.mid off mid ((near rfl).mono (by norm_num)) ((words rfl).mono (by norm_num))
        fr st
      have st1 := take.stamp off mid fr st
      obtain ⟨g, hg, hgiff⟩ := room_below_read W s1 { a with engine := e1 } rel1
      obtain ⟨s', i', did', xs, b', e', hl, gives, rs', rel', hdid, hgo, taken, -⟩ :=
        ih b1 (O.some_lt give) i1 s1 { a with engine := e1 } g true rfl rel1 mid1 st1
          (fun h => (hgiff.mp h).2.free)
          (fun h => (TcpSpec.Engine.within_of_live (hgiff.mp h).1).mono (by omega))
          (fun h => (TcpSpec.Engine.wordsWithin_of_live (hgiff.mp h).1 mid1.carried).mono (by omega))
          rs1
      refine ⟨s', i', did', x :: xs, b', e', ?_, .some give gives, rs', rel', ?_, by simp, ?_,
        fun _ _ => by simp⟩
      · unfold TcpConnection.Insts.Fictionet_coreSMUpBelow.step_loop
        simp only [↓reduceIte, hnext, bind_ok, uncurry, hs1, hg]
        exact hl
      · have : did' = true := hdid.mpr (Or.inl rfl)
        simp [this]
      · refine ⟨e1, take, InputsTaken.takes (fun ne => ?_) taken⟩
        cases g with
        | false => exact absurd (by rw [hgo rfl]; rfl) ne
        | true => exact hgiff.mp rfl

/-- The loop of commands: while it runs, each command the source gives is
the spec's `TakeAbove`, and it runs again with the room after it. Commands
leave the batch clear, so the room for the next is the machine's. -/
theorem above_loop_spec (W : World B S)
    (ev : Events W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (P : TcpSpec.SocketPair) (L : UInt64) (c : TcpSpec.Choice) (off : c.reopenTimeWait = false)
    {I Bo : Type} (src : Source I (stack.Down (types.Command B)))
    (O : Machines.Outlet Bo (types.Command B)) (Rs : I → Bo → Prop)
    (hs : Machines.SourceRefines src O Rs) :
    ∀ (b : Bo) (i : I) (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
      (a : TcpSpec.Shell) (going did : Bool),
      a.choice = c → Rel W s a → TcpSpec.Mid P L c a.engine → a.engine.tcb.Clear →
      TcpSpec.EStamp a.engine →
      (going = true → a.engine.Free TcpSpec.engineReserve.ip TcpSpec.engineReserve.user) →
      (going = true → a.engine.tcb.Within 1) → (going = true → a.engine.tcb.WordsWithin 1) →
      Rs i b →
      ∃ s' i' did' xs b' e',
        TcpConnection.Insts.Fictionet_coreSMDownCommand.step_loop W.asRef W.asMut W.clone W.services src s
          i going did = ok (s', i', did') ∧
        Machines.Gives O.give b xs b' ∧ Rs i' b' ∧ Rel W s' { a with engine := e' } ∧
        (did' = true ↔ did = true ∨ xs ≠ []) ∧ (going = false → xs = []) ∧
        InputsTaken (TcpSpec.TakeAbove W.source c) a.engine (xs.map (command W.view)) e' ∧
        (going = true → O.holds b → xs ≠ []) := by
  intro b
  induction ((InvImage.wf O.measure O.rank.wf).apply b) with
  | intro b _ ih =>
  intro i s a going did hc rel mid clear st free near words rs
  subst hc
  cases going with
  | false =>
    refine ⟨s, i, did, [], b, a.engine, ?_, .nil b, rs, rel, by simp, fun _ => rfl, rfl,
      fun h => by cases h⟩
    unfold TcpConnection.Insts.Fictionet_coreSMDownCommand.step_loop
    simp
  | true =>
    obtain ⟨o, i1, b1, hnext, give, rs1⟩ := hs.next i b rs
    cases o with
    | none =>
      have nh := O.none_same give
      refine ⟨s, i1, did, [], b1, a.engine, ?_, .none give (.nil b1), rs1, rel, (by simp),
        (fun h => by cases h), rfl, fun _ h => absurd h nh.1⟩
      unfold TcpConnection.Insts.Fictionet_coreSMDownCommand.step_loop
      simp only [↓reduceIte, hnext, bind_ok, uncurry]
      unfold TcpConnection.Insts.Fictionet_coreSMDownCommand.step_loop
      simp
    | some x =>
      have fr := free rfl
      obtain ⟨s1, e1, hs1, take, rel1⟩ := ev.command x s a P L rel (near rfl) mid clear st off fr
      obtain ⟨mid1, clear1⟩ := take.mid off mid clear ((near rfl).mono (by norm_num))
        ((words rfl).mono (by norm_num)) fr st
      have st1 := take.stamp mid fr st
      obtain ⟨g, hg, hgiff⟩ := room_above_read W s1 { a with engine := e1 } rel1
      obtain ⟨s', i', did', xs, b', e', hl, gives, rs', rel', hdid, hgo, taken, -⟩ :=
        ih b1 (O.some_lt give) i1 s1 { a with engine := e1 } g true rfl rel1 mid1 clear1 st1
          (fun h => (hgiff.mp h).2.2.free)
          (fun h => (TcpSpec.Engine.within_of_live (hgiff.mp h).1).mono (by omega))
          (fun h => (TcpSpec.Engine.wordsWithin_of_live (hgiff.mp h).1 mid1.carried).mono (by omega))
          rs1
      refine ⟨s', i', did', x :: xs, b', e', ?_, .some give gives, rs', rel', ?_, by simp, ?_,
        fun _ _ => by simp⟩
      · unfold TcpConnection.Insts.Fictionet_coreSMDownCommand.step_loop
        simp only [↓reduceIte, hnext, bind_ok, uncurry, hs1, hg]
        exact hl
      · have : did' = true := hdid.mpr (Or.inl rfl)
        simp [this]
      · refine ⟨e1, take, InputsTaken.takes (fun ne => ?_) taken⟩
        cases g with
        | false => exact absurd (by rw [hgo rfl]; rfl) ne
        | true => exact ⟨(hgiff.mp rfl).1, (hgiff.mp rfl).2.2⟩

/-! ## A whole step -/

/-- A step whose spec form says it did nothing answers a wake that is not
`now`: by `Progress`, the wake of the state it ends in is the wake before,
which had not come. -/
theorem quiet_wake {start s s' : TcpSpec.Shell} {src : TcpSpec.IssSource} {now : U64}
    {ys : List TcpSpec.Below} (inv : (TcpSpec.shell src TcpSpec.engineReserve start).Inv s)
    (step : (TcpSpec.shell src TcpSpec.engineReserve start).takeBelow s now ys false s') :
    TcpSpec.wake TcpSpec.engineReserve s' ≠ some now := by
  have prog := TcpSpec.shell_progress src TcpSpec.engineReserve start (by decide)
  have same := (prog.quietBelow step).2.wake
  intro h
  have due : Machines.Due ((TcpSpec.shell src TcpSpec.engineReserve start).wake s) now := by
    show Machines.Due (TcpSpec.wake TcpSpec.engineReserve s) now
    have : TcpSpec.wake TcpSpec.engineReserve s = TcpSpec.wake TcpSpec.engineReserve s' := same
    rw [this, h]
    show now ≤ now
    exact Nat.le_refl _
  cases prog.worksBelow inv due step

/-- The same for a step from above. -/
theorem quiet_wake_above {start s s' : TcpSpec.Shell} {src : TcpSpec.IssSource} {now : U64}
    {ws : List TcpSpec.Command} (inv : (TcpSpec.shell src TcpSpec.engineReserve start).Inv s)
    (step : (TcpSpec.shell src TcpSpec.engineReserve start).takeAbove s now ws false s') :
    TcpSpec.wake TcpSpec.engineReserve s' ≠ some now := by
  have prog := TcpSpec.shell_progress src TcpSpec.engineReserve start (by decide)
  have same := (prog.quietAbove step).2.wake
  intro h
  have due : Machines.Due ((TcpSpec.shell src TcpSpec.engineReserve start).wake s) now := by
    show Machines.Due (TcpSpec.wake TcpSpec.engineReserve s) now
    have : TcpSpec.wake TcpSpec.engineReserve s = TcpSpec.wake TcpSpec.engineReserve s' := same
    rw [this, h]
    show now ≤ now
    exact Nat.le_refl _
  cases prog.worksAbove inv due step

/-- The translated wake read inside a step (`wake_spec`). -/
theorem wake_read (W : World B S) (start : TcpSpec.Shell)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (a : TcpSpec.Shell)
    (rel : Rel W s a) :
    TcpConnection.wake_at W.asRef W.asMut W.clone W.services s = ok (TcpSpec.wake TcpSpec.engineReserve a) :=
  wake_spec W start s (a, ⟨[], [], [], []⟩) rel

/-- The translated step from below refines the machine's (`StepRefines`):
from any related state the machine's invariant holds in, and any source
that meets its outlet, the step returns, takes the inputs the source gave
in order, and is the machine's step on them; with room and an input held it
takes one; an answer other than `now` is the machine's wake. -/
theorem below_spec (W : World B S)
    (ev : Events W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (start : TcpSpec.Shell) :
    Machines.StepRefines
      (TcpConnection.Insts.Fictionet_coreSMUpBelow SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER
        W.asRef W.asMut W.clone W.services)
      (machine W start).takeBelow (machine W start).roomBelow (machine W start).wake
      (machine W start).Inv (RelOver W) := by
  intro I Bo src O Rs hs now s a i b rel inv rs
  have rel : Rel W s a.1 := rel
  obtain ⟨mid, clear, off⟩ := TcpSpec.inv_mid inv.1
  have st := TcpSpec.inv_stamp inv.1
  obtain ⟨g, hg, hgiff⟩ := room_below_read W s a.1 rel
  obtain ⟨flag, s1, e₁, htime, clock, rel1⟩ := time_spec W ev.poll _ _ s a.1 rel mid clear st off now
  obtain ⟨mid1, clear1⟩ := clock.mid off mid clear st
  have st1 := clock.stamp off mid clear st
  have free1 : g = true → e₁.Free TcpSpec.engineReserve.ip TcpSpec.engineReserve.user :=
    fun h => TcpSpec.clock_keeps_room mid.clear off (hgiff.mp h).2 clock
  have near1 : g = true → e₁.tcb.Within 1 :=
    fun h => (clock.positions mid.wf off mid.clear rel.positions).2 (hgiff.mp h).1
  have words1 : g = true → e₁.tcb.WordsWithin 1 := fun h => clock.words off mid clear st
    ((TcpSpec.Engine.wordsWithin_of_live (hgiff.mp h).1 mid.carried).mono (by norm_num))
  obtain ⟨s2, i', did1, xs, b', e₂, hloop, gives, rs', rel2, hdid, hgo, taken, holds⟩ :=
    below_loop_spec W ev _ _ a.1.choice off src O Rs hs b i s1 { a.1 with engine := e₁ } g flag rfl
      rel1 mid1 st1 free1 near1 words1 rs
  have going : xs ≠ [] → g = true := by
    intro ne
    cases g with
    | false => exact absurd (hgo rfl) ne
    | true => rfl
  have inv2 : TcpSpec.Mid start.engine.pair start.engine.tcb.deliveryLimit a.1.choice e₂ ∧
      TcpSpec.EStamp e₂ := by
    cases xs with
    | nil =>
      have h : e₂ = e₁ := taken
      rw [h]
      exact ⟨mid1, st1⟩
    | cons x rest =>
      obtain ⟨m, take, more⟩ := taken
      have fr := free1 (going (by simp))
      have nr := (near1 (going (by simp))).mono (show 1 ≤ 2 by norm_num)
      have wr := (words1 (going (by simp))).mono (show 1 ≤ 2 by norm_num)
      exact more.midBelow off (take.mid off mid1 nr wr fr st1) (take.stamp off mid1 fr st1)
  obtain ⟨r, s3, a3, hfin, rel3, yes, no⟩ :=
    finish_step_spec W ev _ _ s2 { a.1 with engine := e₂ } rel2 inv2.1 inv2.2 off did1
  have ranIff : (did1 = true ∨ (a.1.owed = true ∧ e₂.WorkRoom TcpSpec.engineReserve)) ↔
      (flag = true ∨ xs.map (below W.view) ≠ [] ∨
        (a.1.owed = true ∧ e₂.WorkRoom TcpSpec.engineReserve)) := by
    rw [hdid]
    simp only [ne_eq, List.map_eq_nil_iff, or_assoc]
  have step : TcpSpec.StepWith TcpSpec.engineReserve
      (fun s => ¬ s.engine.Spent ∧ s.engine.Room TcpSpec.engineReserve)
      (TcpSpec.TakeBelow W.source a.1.choice) a.1 now (xs.map (below W.view)) r a3 := by
    refine ⟨flag, e₁, e₂, clock, ?_, fun ran => yes (ranIff.mpr ran), fun ran => ?_⟩
    · cases xs with
      | nil => exact taken
      | cons x rest => exact ⟨hgiff.mp (going (by simp)), taken⟩
    · obtain ⟨h1, h2, -⟩ := no (fun h => ran (ranIff.mp h))
      exact ⟨h1, h2⟩
  let a' : TcpSpec.Shell × Machines.Trace (types.Below B) (types.Notice B) (types.Command B)
      (types.IpOutput B) :=
    ({ a3 with trace := { a.1.trace with below := a.1.trace.below ++ xs.map (below W.view) } },
      { a.2 with below := a.2.below ++ xs })
  have shellStep : (TcpSpec.shell W.source TcpSpec.engineReserve start).takeBelow a.1 now
      (xs.map (below W.view)) r a'.1 := ⟨a3, step, rfl⟩
  have rel' : RelOver W s3 a' := Rel.with_trace rel3 _
  have roomHolds : (machine W start).roomBelow a → O.holds b → xs ≠ [] :=
    fun room h => holds (hgiff.mpr room) h
  cases r with
  | true =>
    refine ⟨some now, s3, i', xs, a', b', ?_, gives, rs', ⟨by simpa using shellStep, rfl⟩, rel',
      roomHolds, fun ne => absurd rfl ne⟩
    show TcpConnection.Insts.Fictionet_coreSMUpBelow.step W.asRef W.asMut W.clone W.services src s now i = _
    unfold TcpConnection.Insts.Fictionet_coreSMUpBelow.step
    simp only [hg, htime, bind_ok, uncurry, hloop, hfin, ↓reduceIte]
  | false =>
    have hw := wake_read W start s3 a3 rel3
    have quiet := quiet_wake inv.1 shellStep
    have flag' : decide (TcpSpec.wake TcpSpec.engineReserve a3 = some now) = false :=
      decide_eq_false quiet
    refine ⟨TcpSpec.wake TcpSpec.engineReserve a3, s3, i', xs, a', b', ?_, gives, rs',
      ⟨by rw [flag']; exact shellStep, rfl⟩, rel', roomHolds, fun _ => rfl⟩
    show TcpConnection.Insts.Fictionet_coreSMUpBelow.step W.asRef W.asMut W.clone W.services src s now i = _
    unfold TcpConnection.Insts.Fictionet_coreSMUpBelow.step
    simp only [hg, htime, bind_ok, uncurry, hloop, hfin, Bool.false_eq_true, ↓reduceIte, hw]

/-- The translated step from above refines the machine's (`StepRefines`),
as `below_spec`; a command is taken only with no batch pending. -/
theorem above_spec (W : World B S)
    (ev : Events W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (start : TcpSpec.Shell) :
    Machines.StepRefines
      (TcpConnection.Insts.Fictionet_coreSMDownCommand SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER
        W.asRef W.asMut W.clone W.services)
      (machine W start).takeAbove (machine W start).roomAbove (machine W start).wake
      (machine W start).Inv (RelOver W) := by
  intro I Bo src O Rs hs now s a i b rel inv rs
  have rel : Rel W s a.1 := rel
  obtain ⟨mid, clear, off⟩ := TcpSpec.inv_mid inv.1
  have st := TcpSpec.inv_stamp inv.1
  obtain ⟨g, hg, hgiff⟩ := room_above_read W s a.1 rel
  obtain ⟨flag, s1, e₁, htime, clock, rel1⟩ := time_spec W ev.poll _ _ s a.1 rel mid clear st off now
  obtain ⟨mid1, clear1⟩ := clock.mid off mid clear st
  have st1 := clock.stamp off mid clear st
  have free1 : g = true → e₁.Free TcpSpec.engineReserve.ip TcpSpec.engineReserve.user :=
    fun h => TcpSpec.clock_keeps_room mid.clear off (hgiff.mp h).2.2 clock
  have near1 : g = true → e₁.tcb.Within 1 :=
    fun h => (clock.positions mid.wf off mid.clear rel.positions).2 (hgiff.mp h).1
  have words1 : g = true → e₁.tcb.WordsWithin 1 := fun h => clock.words off mid clear st
    ((TcpSpec.Engine.wordsWithin_of_live (hgiff.mp h).1 mid.carried).mono (by norm_num))
  obtain ⟨s2, i', did1, ws, b', e₂, hloop, gives, rs', rel2, hdid, hgo, taken, holds⟩ :=
    above_loop_spec W ev _ _ a.1.choice off src O Rs hs b i s1 { a.1 with engine := e₁ } g flag rfl
      rel1 mid1 clear1 st1 free1 near1 words1 rs
  have going : ws ≠ [] → g = true := by
    intro ne
    cases g with
    | false => exact absurd (hgo rfl) ne
    | true => rfl
  have inv2 : TcpSpec.Mid start.engine.pair start.engine.tcb.deliveryLimit a.1.choice e₂ ∧
      TcpSpec.EStamp e₂ := by
    cases ws with
    | nil =>
      have h : e₂ = e₁ := taken
      rw [h]
      exact ⟨mid1, st1⟩
    | cons x rest =>
      obtain ⟨m, take, more⟩ := taken
      have fr := free1 (going (by simp))
      have nr := (near1 (going (by simp))).mono (show 1 ≤ 2 by norm_num)
      have wr := (words1 (going (by simp))).mono (show 1 ≤ 2 by norm_num)
      obtain ⟨mm, mc⟩ := take.mid off mid1 clear1 nr wr fr st1
      have k := more.midAbove off mm mc (take.stamp mid1 fr st1)
      exact ⟨k.1.1, k.2⟩
  obtain ⟨r, s3, a3, hfin, rel3, yes, no⟩ :=
    finish_step_spec W ev _ _ s2 { a.1 with engine := e₂ } rel2 inv2.1 inv2.2 off did1
  have ranIff : (did1 = true ∨ (a.1.owed = true ∧ e₂.WorkRoom TcpSpec.engineReserve)) ↔
      (flag = true ∨ ws.map (command W.view) ≠ [] ∨
        (a.1.owed = true ∧ e₂.WorkRoom TcpSpec.engineReserve)) := by
    rw [hdid]
    simp only [ne_eq, List.map_eq_nil_iff, or_assoc]
  have step : TcpSpec.StepWith TcpSpec.engineReserve
      (fun s => ¬ s.engine.Spent ∧ s.engine.tcb.batchPending = false ∧
        s.engine.Room TcpSpec.engineReserve)
      (TcpSpec.TakeAbove W.source a.1.choice) a.1 now (ws.map (command W.view)) r a3 := by
    refine ⟨flag, e₁, e₂, clock, ?_, fun ran => yes (ranIff.mpr ran), fun ran => ?_⟩
    · cases ws with
      | nil => exact taken
      | cons x rest => exact ⟨hgiff.mp (going (by simp)), taken⟩
    · obtain ⟨h1, h2, -⟩ := no (fun h => ran (ranIff.mp h))
      exact ⟨h1, h2⟩
  let a' : TcpSpec.Shell × Machines.Trace (types.Below B) (types.Notice B) (types.Command B)
      (types.IpOutput B) :=
    ({ a3 with trace := { a.1.trace with above := a.1.trace.above ++ ws.map (command W.view) } },
      { a.2 with above := a.2.above ++ ws })
  have shellStep : (TcpSpec.shell W.source TcpSpec.engineReserve start).takeAbove a.1 now
      (ws.map (command W.view)) r a'.1 := ⟨a3, step, rfl⟩
  have rel' : RelOver W s3 a' := Rel.with_trace rel3 _
  have roomHolds : (machine W start).roomAbove a → O.holds b → ws ≠ [] :=
    fun room h => holds (hgiff.mpr room) h
  cases r with
  | true =>
    refine ⟨some now, s3, i', ws, a', b', ?_, gives, rs', ⟨by simpa using shellStep, rfl⟩, rel',
      roomHolds, fun ne => absurd rfl ne⟩
    show TcpConnection.Insts.Fictionet_coreSMDownCommand.step W.asRef W.asMut W.clone W.services src s now i = _
    unfold TcpConnection.Insts.Fictionet_coreSMDownCommand.step
    simp only [hg, htime, bind_ok, uncurry, hloop, hfin, ↓reduceIte]
  | false =>
    have hw := wake_read W start s3 a3 rel3
    have quiet := quiet_wake_above inv.1 shellStep
    have flag' : decide (TcpSpec.wake TcpSpec.engineReserve a3 = some now) = false :=
      decide_eq_false quiet
    refine ⟨TcpSpec.wake TcpSpec.engineReserve a3, s3, i', ws, a', b', ?_, gives, rs',
      ⟨by rw [flag']; exact shellStep, rfl⟩, rel', roomHolds, fun _ => rfl⟩
    show TcpConnection.Insts.Fictionet_coreSMDownCommand.step W.asRef W.asMut W.clone W.services src s now i = _
    unfold TcpConnection.Insts.Fictionet_coreSMDownCommand.step
    simp only [hg, htime, bind_ok, uncurry, hloop, hfin, Bool.false_eq_true, ↓reduceIte, hw]

#print axioms below_loop_spec
#print axioms above_loop_spec
#print axioms below_spec
#print axioms above_spec

end TcpEngineRefines
