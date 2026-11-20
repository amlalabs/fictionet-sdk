import Commands
import TcpEngineRefines.Refine

/-! # The host's steps, over the connection engine's refinement

The host steps each connection through the translated `TcpConnection`'s two steps and
reads it through its outputs, rooms, holds and wake. So every theorem here
that moves a connection is stated over one hypothesis, `ConnRefines`: the
connection engine refines the TCP machine (`TcpEngineRefines.layer`,
`TcpEngineRefines.machine`, `TcpEngineRefines.RelOver`) for every world and
start. That is the conclusion of `TcpEngineRefines.refines_of_events`, so it
is discharged by `exact` once `Events W` is proved for every world. Until
then nothing stated over `ConnRefines` is counted.

The world of a connection (`rowWorld`) is the host's: its buffers and
option octets come from the host's `World`, its pair is the row's key and
its ISS source is the host's (RFC 9293 section 3.4.1, `IssSource.at`).
-/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_engine_tcp

namespace TcpHostProofs

/-! ## The one input the host offers a connection -/

/-- The natural numbers under `<`. -/
def natRank : Machines.Rank Nat := ⟨(· < ·), Nat.lt_wfRel.wf, Nat.lt_trans⟩

/-- `One`, the source the host steps a connection with, as an outlet: a pull
gives what it holds and leaves it empty. -/
def oneOut (T : Type) : Machines.Outlet (Option T) T where
  K := Nat
  rank := natRank
  measure o := if o.isSome then 1 else 0
  give o x o' := x = o ∧ o' = none
  holds o := o ≠ none
  some_lt := by
    rintro o _ x ⟨e, rfl⟩
    subst e
    show (if (none : Option T).isSome then 1 else 0) < (if (some x).isSome then 1 else 0)
    simp
  some_holds := by
    rintro o _ x ⟨e, -⟩
    subst e
    simp
  none_same := by
    rintro o _ ⟨e, rfl⟩
    subst e
    simp

/-- The translated `One` meets `oneOut`. -/
theorem one_refines (T : Type) :
    Machines.SourceRefines (endpoints.One.Insts.Fictionet_coreSource T) (oneOut T)
      (fun s b => s = b) := by
  refine ⟨?_, Machines.ready_default rfl rfl⟩
  intro s b e
  subst e
  exact ⟨s, none, none, EndpointsProofs.one_next_spec s, ⟨rfl, rfl⟩, rfl⟩

/-- What pulls from `One` give: nothing, or its one item, after which it is
empty. -/
theorem one_gives {T : Type} {o o' : Option T} {xs : List T}
    (g : Machines.Gives (oneOut T).give o xs o') :
    (xs = [] ∧ o' = o) ∨ (∃ x, o = some x ∧ xs = [x] ∧ o' = none) := by
  induction g with
  | nil b => exact Or.inl ⟨rfl, rfl⟩
  | @some b b₁ b₂ x xs first rest ih =>
    obtain ⟨e, rfl⟩ := first
    right
    refine ⟨x, e.symm, ?_, ?_⟩
    · rcases ih with ⟨rfl, -⟩ | ⟨y, hy, -, -⟩
      · rfl
      · cases hy
    · rcases ih with ⟨-, rfl⟩ | ⟨y, hy, -, -⟩
      · rfl
      · cases hy
  | @none b b₁ b₂ xs first rest ih =>
    obtain ⟨e, rfl⟩ := first
    subst e
    rcases ih with ⟨rfl, rfl⟩ | ⟨y, hy, -, -⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · cases hy

/-! ## The hypothesis -/

/-- The connection engine refines the TCP machine, for every world and every
start. `TcpEngineRefines.refines_of_events W ev start` is this for one world,
given its events. -/
def ConnRefines (B S : Type) (SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize) :
    Prop :=
  ∀ (W : TcpEngineRefines.World B S) (start : TcpSpec.Shell),
    Machines.Refines (TcpEngineRefines.layer W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
      (TcpEngineRefines.machine W start) (TcpEngineRefines.RelOver W)

/-- `ConnRefines` from the connection engine's events, for every world. -/
theorem conn_of_events {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}
    (ev : ∀ W : TcpEngineRefines.World B S,
      TcpEngineRefines.Events W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) :
    ConnRefines B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER :=
  fun W start => TcpEngineRefines.refines_of_events W (ev W) start

/-! ## One connection, stepped as the host steps it -/

variable {B Wt : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- A connection stepped from below with the host's `One`: the step returns,
takes the input or nothing, is the machine's `takeBelow` on what it took,
and keeps the relation. With room, it takes the input. -/
theorem engine_below_spec
    (conn : ConnRefines B (host.Keyed Wt) SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (W : TcpEngineRefines.World B (host.Keyed Wt)) (start : TcpSpec.Shell)
    (e : TcpConnection B (host.Keyed Wt) SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (a : TcpSpec.Shell × Machines.Trace (types.Below B) (types.Notice B) (types.Command B)
      (types.IpOutput B))
    (rel : TcpEngineRefines.RelOver W e a) (inv : (TcpEngineRefines.machine W start).Inv a)
    (now : Time) (input : Option (types.Below B)) :
    ∃ w e' left xs a',
      TcpConnection.Insts.Fictionet_coreSMUpBelow.step W.asRef W.asMut W.clone W.services
        (endpoints.One.Insts.Fictionet_coreSource (stack.Up (types.Below B))) e now input =
        ok (w, e', left) ∧
      ((xs = [] ∧ left = input) ∨ (∃ x, input = some x ∧ xs = [x] ∧ left = none)) ∧
      (TcpEngineRefines.machine W start).takeBelow a now xs (decide (w = some now)) a' ∧
      TcpEngineRefines.RelOver W e' a' ∧
      ((TcpEngineRefines.machine W start).roomBelow a → input ≠ none → xs ≠ []) ∧
      (w ≠ some now → w = (TcpEngineRefines.machine W start).wake a') := by
  obtain ⟨w, e', left, xs, a', left', call, gives, same, take, rel', room, wake⟩ :=
    (conn W start).below _ (oneOut _) (fun s b => s = b) (one_refines _) now e a input input
      rel inv rfl
  subst same
  exact ⟨w, e', left, xs, a', call, one_gives gives, take, rel', room, wake⟩

/-- A connection stepped from above with the host's `One`: as
`engine_below_spec`, for a call. -/
theorem engine_above_spec
    (conn : ConnRefines B (host.Keyed Wt) SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (W : TcpEngineRefines.World B (host.Keyed Wt)) (start : TcpSpec.Shell)
    (e : TcpConnection B (host.Keyed Wt) SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (a : TcpSpec.Shell × Machines.Trace (types.Below B) (types.Notice B) (types.Command B)
      (types.IpOutput B))
    (rel : TcpEngineRefines.RelOver W e a) (inv : (TcpEngineRefines.machine W start).Inv a)
    (now : Time) (call : types.Command B) :
    ∃ w e' left xs a',
      TcpConnection.Insts.Fictionet_coreSMDownCommand.step W.asRef W.asMut W.clone W.services
        (endpoints.One.Insts.Fictionet_coreSource (stack.Down (types.Command B))) e now
        (some call) = ok (w, e', left) ∧
      ((xs = [] ∧ left = some call) ∨ (xs = [call] ∧ left = none)) ∧
      (TcpEngineRefines.machine W start).takeAbove a now xs (decide (w = some now)) a' ∧
      TcpEngineRefines.RelOver W e' a' ∧
      ((TcpEngineRefines.machine W start).roomAbove a → xs = [call]) ∧
      (w ≠ some now → w = (TcpEngineRefines.machine W start).wake a') := by
  obtain ⟨w, e', left, xs, a', left', step, gives, same, take, rel', room, wake⟩ :=
    (conn W start).above _ (oneOut _) (fun s b => s = b) (one_refines _) now e a (some call)
      (some call) rel inv rfl
  subst same
  have took : (xs = [] ∧ left = some call) ∨ (xs = [call] ∧ left = none) := by
    rcases one_gives gives with h | ⟨x, hx, h, h'⟩
    · exact Or.inl h
    · cases hx
      exact Or.inr ⟨h, h'⟩
  refine ⟨w, e', left, xs, a', step, took, take, rel', ?_, wake⟩
  intro r
  rcases took with ⟨rfl, -⟩ | ⟨h, -⟩
  · exact absurd rfl (room r (by simp [oneOut]))
  · exact h

/-- What `after` and `pull_request` read of a connection is the machine's:
whether it holds a request for IP or a notice, its wake, and its next
request, which is a pull the machine's downward outlet allows. -/
theorem engine_reads
    (conn : ConnRefines B (host.Keyed Wt) SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (W : TcpEngineRefines.World B (host.Keyed Wt)) (start : TcpSpec.Shell)
    (e : TcpConnection B (host.Keyed Wt) SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (a : TcpSpec.Shell × Machines.Trace (types.Below B) (types.Notice B) (types.Command B)
      (types.IpOutput B))
    (rel : TcpEngineRefines.RelOver W e a) :
    (∃ sends, TcpConnection.Insts.Fictionet_coreHoldsDownIpOutput.holds W.asRef W.asMut W.clone W.services e =
        ok sends ∧ (sends = true ↔ (TcpEngineRefines.machine W start).down.holds a)) ∧
    (∃ tells, TcpConnection.Insts.Fictionet_coreHoldsUpNotice.holds W.asRef W.asMut W.clone W.services e =
        ok tells ∧ (tells = true ↔ (TcpEngineRefines.machine W start).up.holds a)) ∧
    TcpConnection.Insts.Fictionet_coreWake.wake W.asRef W.asMut W.clone W.services e =
      ok ((TcpEngineRefines.machine W start).wake a) ∧
    (∃ o e' a', TcpConnection.Insts.Fictionet_coreSourceDownIpOutput.next W.asRef W.asMut W.clone W.services e =
        ok (o, e') ∧ (TcpEngineRefines.machine W start).down.give a o a' ∧
        TcpEngineRefines.RelOver W e' a') ∧
    (∃ o e' a', TcpConnection.Insts.Fictionet_coreSourceUpNotice.next W.asRef W.asMut W.clone W.services e =
        ok (o, e') ∧ (TcpEngineRefines.machine W start).up.give a o a' ∧
        TcpEngineRefines.RelOver W e' a') :=
  ⟨(conn W start).holdsDown e a rel, (conn W start).holdsUp e a rel, (conn W start).wake e a rel,
    (conn W start).down.next e a rel, (conn W start).up.next e a rel⟩

/-! ## The host's reads and slots, which move no connection -/

section Slots

variable {P : Type} {N M H : Usize} {E : Env B Wt} {source : TcpSpec.IssSource}
variable (ip : endpoints.Ip P) (asRef : core.convert.AsRef B (Slice U8))
  (asMut : core.convert.AsMut B (Slice U8)) (clone : core.clone.Clone B) (world : host.World Wt B)

/-- The answer to the last command is pulled once: the pull gives it and
empties the slot, and nothing else changes. -/
theorem answer_next_spec (view : B → Slice U8)
    (s : State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (h : HostView)
    (rel : Rel ip E source view s h) :
    host.Tcp.Insts.Fictionet_coreSourceAnswer.next s = ok (s.answer, { s with answer := none }) ∧
      s.answer.map answerOf = h.answer ∧
      Rel ip E source view { s with answer := none } { h with answer := none } := by
  refine ⟨rfl, rel.answer, ?_⟩
  have r := rel.slots view s h none s.pending
  simpa only [Option.map_none, rel.pending] using r

/-- Advice waits for IP ahead of everything else: the pull gives it and
empties its slot. -/
theorem advise_next_spec (view : B → Slice U8)
    (s : State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (h : HostView)
    (rel : Rel ip E source view s h) (a : endpoints.Advice) (pending : s.pending = some a) :
    host.Tcp.Insts.Fictionet_coreSourceIpOutput.next ip asRef asMut clone world s =
        ok (some (.Advise a), { s with pending := none }) ∧
      h.pending = some (adviceOf a) ∧
      Rel ip E source view { s with pending := none } { h with pending := none } := by
  refine ⟨?_, ?_, ?_⟩
  · simp [host.Tcp.Insts.Fictionet_coreSourceIpOutput.next, host.Tcp.hand, pending,
      core.option.Option.take]
  · rw [← rel.pending, pending]
    rfl
  · have r := rel.slots view s h s.answer none
    simpa only [Option.map_none, rel.answer] using r

/-- The host's wake is the earliest wake it has read from its connections. -/
theorem wake_spec (s : State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) :
    host.Tcp.Insts.Fictionet_coreWake.wake s = ok s.earliest := rfl

/-- Before its earliest wake the host services nothing. -/
theorem service_quiet (s : State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (now : Time) (quiet : ¬ Machines.Due s.earliest now) :
    host.Tcp.service ip asRef asMut clone world s now = ok (false, s) := by
  have due : host.due s.earliest now = ok false := by
    cases e : s.earliest with
    | none => rfl
    | some t =>
      rw [e] at quiet
      simp only [Machines.Due] at quiet
      simp [host.due, quiet]
  simp only [host.Tcp.service, due, bind_ok, Bool.false_eq_true, ↓reduceIte]

/-- The host's clock after a step at `now`: it moves forward, never back. -/
def later (s : State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (now : Time) : Time :=
  if s.now < now then now else s.now

/-- The host after its clock moved to `later s now`. -/
def advanced (s : State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (now : Time) : State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER :=
  if s.now < now then { s with now } else s

/-- Each step first moves the host's clock to the larger of its own and the
caller's time, changing nothing else. -/
theorem advance_spec (s : State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (now : Time) :
    host.Tcp.advance ip asRef asMut clone world s now = ok (later s now, advanced s now) ∧
      advanced s now = { s with now := later s now } := by
  unfold host.Tcp.advance later advanced
  by_cases lt : s.now < now
  · simp [lt]
  · simp [lt]

/-- With no row holding a call and no unbind waiting, `retry` does nothing. -/
theorem retry_idle (s : State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (now : Time) (holding : s.holding = 0#usize) (unbinding : s.unbinding = none) :
    host.Tcp.retry ip asRef asMut clone world s now = ok (false, s) := by
  have idle : ∀ (t : State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER),
      t.holding = 0#usize →
      host.Tcp.retry_loop ip asRef asMut clone world t now false 0#usize =
        ok (t.ip, t.config, t.settings, t.listeners, t.connections, t.index, t.isn_key,
          t.port_key, t.next_ephemeral, t.answer, t.report, t.report_turn, t.pending,
          t.holding, t.unbinding, t.located, t.sending, t.earliest, t.quiet_until, t.now,
          t.drops, false) := by
    intro t none
    rw [host.Tcp.retry_loop]
    simp [none]
  have loop := idle { s with unbinding := none } holding
  cases s
  simp_all [host.Tcp.retry, core.option.Option.take]

/-- A command step while an answer or advice waits, with no call held, no
unbind waiting and before the earliest wake: the step moves the host's clock
and does nothing else; it does not ask its source (UDP's
`user_step_busy`). -/
theorem command_step_busy {I : Type} (src : Source I (host.Command B))
    (s : State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (now : Time) (i : I) (quiet : ¬ Machines.Due s.earliest (later s now))
    (holding : s.holding = 0#usize) (unbinding : s.unbinding = none)
    (busy : s.answer ≠ none ∨ s.pending ≠ none) :
    host.Tcp.Insts.Fictionet_coreSMCommand.step ip asRef asMut clone world src s now i =
      ok (s.earliest, advanced s now, i) := by
  obtain ⟨adv, same⟩ := advance_spec ip asRef asMut clone world s now
  rw [same] at adv ⊢
  have earliest : s.earliest = ({ s with now := later s now } :
      State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER).earliest := rfl
  rw [earliest]
  generalize ht : ({ s with now := later s now } :
    State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) = t at adv ⊢
  have fields : t.answer = s.answer ∧ t.pending = s.pending ∧ t.holding = s.holding ∧
      t.unbinding = s.unbinding ∧ t.earliest = s.earliest := by
    subst ht; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨fa, fp, fh, fu, fe⟩ := fields
  have sq := service_quiet ip asRef asMut clone world t (later s now) (by rw [fe]; exact quiet)
  have rt := retry_idle ip asRef asMut clone world t (later s now) (by rw [fh]; exact holding)
    (by rw [fu]; exact unbinding)
  simp [host.Tcp.Insts.Fictionet_coreSMCommand.step, adv, sq, rt]
  intro ha hp _
  rw [fa] at ha
  rw [fp] at hp
  rcases busy with b | b <;> contradiction

/-- A command step with room, no call held, no unbind waiting and before
the earliest wake: the step moves the host's clock, takes the source's next
command, if any, and carries it out at that clock. -/
theorem command_step_take {I : Type} (src : Source I (host.Command B))
    (s : State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (now : Time) (i i' : I) (o : Option (host.Command B)) (pulled : src.next i = ok (o, i'))
    (quiet : ¬ Machines.Due s.earliest (later s now)) (holding : s.holding = 0#usize)
    (unbinding : s.unbinding = none) (answer : s.answer = none) (pending : s.pending = none) :
    host.Tcp.Insts.Fictionet_coreSMCommand.step ip asRef asMut clone world src s now i =
      match o with
      | none => ok (s.earliest, advanced s now, i')
      | some c => host.Tcp.command ip asRef asMut clone world (advanced s now) (later s now) c
          >>= fun s' => ok (some (later s now), s', i') := by
  obtain ⟨adv, same⟩ := advance_spec ip asRef asMut clone world s now
  rw [same] at adv ⊢
  have earliest : s.earliest = ({ s with now := later s now } :
      State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER).earliest := rfl
  rw [earliest]
  generalize ht : ({ s with now := later s now } :
    State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) = t at adv ⊢
  have fields : t.answer = s.answer ∧ t.pending = s.pending ∧ t.holding = s.holding ∧
      t.unbinding = s.unbinding ∧ t.earliest = s.earliest := by
    subst ht; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨fa, fp, fh, fu, fe⟩ := fields
  have sq := service_quiet ip asRef asMut clone world t (later s now) (by rw [fe]; exact quiet)
  have rt := retry_idle ip asRef asMut clone world t (later s now) (by rw [fh]; exact holding)
    (by rw [fu]; exact unbinding)
  cases o <;> simp [host.Tcp.Insts.Fictionet_coreSMCommand.step, adv, sq, rt, pulled, fa, fp,
    fu, answer, pending, unbinding]
  rfl

end Slots

/-! ## Collecting a row

`collect` empties the row's table slot and removes its pair from the index.
The index, the key agreement and the distinct keys of `ConnRel` hold after
it for the map without the pair. A row that still holds its listener's backlog
slot (`counted`) gives it back through `release` (T0 03:41 (A)). -/

section Collect

variable {P : Type} {N M H : Usize}
variable (ip : endpoints.Ip P) (asRef : core.convert.AsRef B (Slice U8))
  (asMut : core.convert.AsMut B (Slice U8)) (clone : core.clone.Clone B) (world : host.World Wt B)

/-- A row whose key is `p` is the only row `m` maps `p` to. -/
theorem key_row_unique (s : State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (h : TcpSpec.Host) (m : Map) (conn : ConnRel s h m) (slot r : Usize) (p : host.SocketPair)
    (key : keyAt s slot = some p) (other : keyAt s r = some p) : r = slot := by
  have a := (conn.keys p slot).mpr key
  have b := (conn.keys p r).mpr other
  rw [a] at b
  exact (Option.some.inj b).symm

theorem collect_index (s : State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (h : TcpSpec.Host) (m : Map) (conn : ConnRel s h m) (slot : Usize) (p : host.SocketPair)
    (row : host.Row (TcpConnection B (host.Keyed Wt) SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (types.Command B))
    (held : s.connections.rows.val[slot.val]? = some (some (p, row))) :
    ∃ t idx m',
      host.Tcp.collect ip asRef asMut clone world s slot =
        (match row.origin with
          | none => ok { s with connections := t, index := idx }
          | some b => if row.counted then host.Tcp.release ip asRef asMut clone world
              { s with connections := t, index := idx } b
            else ok { s with connections := t, index := idx }) ∧
      t.rows.val = s.connections.rows.val.set slot.val none ∧
      HashedRel H idx m' ∧
      (∀ q, m'.row q = if q = p then none else m.row q) ∧
      (∀ q r, m'.row q = some r ↔ keyAt { s with connections := t, index := idx } r = some q) ∧
      TableProofs.Distinct t.rows.val := by
  obtain ⟨t, removed, rows⟩ := TableProofs.remove_spec s.connections slot
  rw [held] at removed
  obtain ⟨idx, m', call, hrel, _, mrow, _⟩ := hashed_remove conn.shape s.index m conn.index p
  have key : keyAt s slot = some p := by simp [keyAt, held, TableProofs.keyOf]
  refine ⟨t, idx, m', ?_, rows, hrel, mrow, ?_, ?_⟩
  · cases origin : row.origin <;> cases counted : row.counted <;>
      simp [host.Tcp.collect, removed, call, origin, counted]
  · intro q r
    rw [mrow]
    have newKey : keyAt { s with connections := t, index := idx } r =
        if r.val = slot.val then none else keyAt s r := by
      simp only [keyAt, rows, List.getElem?_set]
      by_cases e : slot.val = r.val
      · simp [e, TableProofs.keyOf]
      · simp [e, Ne.symm e]
    rw [newKey]
    by_cases hq : q = p
    · subst hq
      simp only [↓reduceIte, reduceCtorEq, false_iff]
      split
      · simp
      · intro other
        exact ‹¬ r.val = slot.val› (congrArg (·.val) (key_row_unique s h m conn slot r q key other))
    · simp only [hq, ↓reduceIte]
      split
      · rename_i same
        have eq : r = slot := UScalar.eq_of_val_eq same
        subst eq
        simp only [reduceCtorEq, iff_false]
        intro found
        exact hq (Option.some.inj (((conn.keys q r).mp found).symm.trans key))
      · exact conn.keys q r
  · exact rows ▸ TableProofs.distinct_remove _ conn.distinct _

/-- Writing a row's value back (what `after` does through `get_mut`)
keeps every key. -/
theorem keyAt_put (s : State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (t : table.Table host.SocketPair
      (host.Row (TcpConnection B (host.Keyed Wt) SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (types.Command B)) M)
    (slot : Usize) (x : Option (host.Row
      (TcpConnection B (host.Keyed Wt) SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (types.Command B)))
    (rows : t.rows.val = s.connections.rows.val.modify slot.val (TableProofs.putValue x))
    (r : Usize) : keyAt { s with connections := t } r = keyAt s r := by
  simp only [keyAt, rows, List.getElem?_modify]
  split
  · cases e : s.connections.rows.val[r.val]? with
    | none => rfl
    | some o => simp [TableProofs.keyOf_putValue]
  · simp

/-- Writing a row's value back keeps the index, the key agreement and the
distinct keys of `ConnRel`, for the same map. -/
theorem conn_put (s : State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (h : TcpSpec.Host) (m : Map) (conn : ConnRel s h m)
    (t : table.Table host.SocketPair
      (host.Row (TcpConnection B (host.Keyed Wt) SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (types.Command B)) M)
    (slot : Usize) (x : Option (host.Row
      (TcpConnection B (host.Keyed Wt) SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (types.Command B)))
    (rows : t.rows.val = s.connections.rows.val.modify slot.val (TableProofs.putValue x)) :
    HashedRel H s.index m ∧
      (∀ q r, m.row q = some r ↔ keyAt { s with connections := t } r = some q) ∧
      TableProofs.Distinct t.rows.val := by
  refine ⟨conn.index, fun q r => ?_, ?_⟩
  · rw [keyAt_put s t slot x rows r]
    exact conn.keys q r
  · rw [rows]
    exact TableProofs.distinct_modify _ conn.distinct _ _

end Collect

/-! ## The host step theorems, as statements

Each statement below is what one host operation that moves a connection
must meet: from `Rel`, the translated call returns, `Rel` holds after it,
and the host engine spec took a run of its steps (`TcpSpec.HostEngineRun`),
since one connection machine step is several `TcpSpec.HostStep`s (its
polls, the input, its settle). They are proved from `ConnRefines` and the
spec run lemma (H1) once `Rel`'s row field agrees with `after` (ledger
03:40). Nothing here is assumed by any theorem in this file. -/

section Statements

variable {P : Type} {N M H : Usize}

/-- `below` on a live row, at the host's clock: the row's step from below
with the input, its timers serviced first (`serve`), then `after`. -/
def BelowRuns (ip : endpoints.Ip P) (E : Env B Wt) (source : TcpSpec.IssSource) : Prop :=
  ∀ (s : State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (h : HostView)
    (r : Usize) (p : host.SocketPair) (row : host.Row _ _) (now : Time)
    (input : types.Below B),
    Rel ip E source E.view s h → keyAt s r = some p → rowAt s r = some row → row.retired = false →
    now.val = h.engine.host.now →
    ∃ taken s' h', host.Tcp.below ip E.asRef E.asMut E.clone E.world s r now input =
        ok (taken, s') ∧
      Rel ip E source E.view s' h' ∧ TcpSpec.HostEngineRun source h.engine h'.engine

/-- `above` on a live row, at the host's clock: the row's step from above
with the call, its timers serviced first (`serve`), then `after`; a call the
row did not take comes back. -/
def AboveRuns (ip : endpoints.Ip P) (E : Env B Wt) (source : TcpSpec.IssSource) : Prop :=
  ∀ (s : State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (h : HostView)
    (r : Usize) (p : host.SocketPair) (row : host.Row _ _) (now : Time) (call : types.Command B),
    Rel ip E source E.view s h → keyAt s r = some p → rowAt s r = some row → row.retired = false →
    now.val = h.engine.host.now →
    ∃ back s' h', host.Tcp.above ip E.asRef E.asMut E.clone E.world s r now call =
        ok (back, s') ∧
      Rel ip E source E.view s' h' ∧ TcpSpec.HostEngineRun source h.engine h'.engine

/-- One pull of what goes to IP: the pending advice, or the head of one
live connection's queue (`HostStep.drainIp`), or the head of one pending
queue (`HostStep.drainIpPending`: the closed-port reset, or what a retired
row still holds), or nothing. -/
def NextRuns (ip : endpoints.Ip P) (E : Env B Wt) (source : TcpSpec.IssSource) : Prop :=
  ∀ (s : State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (h : HostView),
    Rel ip E source E.view s h →
    ∃ o s' h', host.Tcp.Insts.Fictionet_coreSourceIpOutput.next ip E.asRef E.asMut E.clone
        E.world s = ok (o, s') ∧ Rel ip E source E.view s' h' ∧
      match o with
      | none => h'.engine = h.engine
      | some out =>
        (∃ a, outputOf E.view out = .advise a ∧ h.pending = some a ∧ h'.engine = h.engine) ∨
        (∃ c ∈ h.engine.host.connections, ∃ x, c.engine.ipQueue.head? = some x ∧
          outputOf E.view out = .send ⟨x, c.engine.tcb.diffserv, c.engine.tcb.receiverLimit⟩ ∧
          h'.engine = { h.engine with
            host := (h.engine.host.mapConnection c.name
              (fun e => { e with ipQueue := e.ipQueue.drop 1 })) }) ∨
        (∃ i q x, h.engine.host.ipPending[i]? = some q ∧ q.queue.head? = some x ∧
          outputOf E.view out = .send ⟨x, q.diffserv, q.receiverLimit⟩ ∧
          h'.engine = { h.engine with host := { h.engine.host with
            ipPending := TcpSpec.dropPendingIpAt h.engine.host.ipPending i } })

end Statements

#print axioms one_refines
#print axioms one_gives
#print axioms conn_of_events
#print axioms engine_below_spec
#print axioms engine_above_spec
#print axioms engine_reads
#print axioms answer_next_spec
#print axioms advise_next_spec
#print axioms wake_spec
#print axioms service_quiet
#print axioms advance_spec
#print axioms retry_idle
#print axioms command_step_busy
#print axioms command_step_take
#print axioms key_row_unique
#print axioms collect_index
#print axioms keyAt_put
#print axioms conn_put

end TcpHostProofs
