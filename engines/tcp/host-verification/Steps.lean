import Commands
import TcpEngineRefines.Refine

/-! # The host's steps, over the connection engine's refinement

The host steps each connection through the translated `Tcp`'s two steps and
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

/-! ## The world a connection runs in -/

/-- What the host's environment gives its connections: the buffer type's
views and the host world's buffers and option octets, with the laws the
connection proofs use (`TcpEngineRefines.World` without its pair and ISS
source, which each row supplies). `Good` is what the world keeps true of
its own state. -/
structure Env (B Wt : Type) where
  asRef : core.convert.AsRef B (Slice U8)
  asMut : core.convert.AsMut B (Slice U8)
  clone : core.clone.Clone B
  world : host.World Wt B
  view : B → Slice U8
  viewed : OctetsProofs.BufferView asRef view
  cloned : ∀ b, ∃ b', clone.clone b = ok b' ∧ view b' = view b
  Writable : B → Prop
  writeView : ∀ b, Writable b → ∃ back : Slice U8 → B,
    asMut.as_mut b = ok (view b, back) ∧
    ∀ x : Slice U8, x.val.length = (view b).val.length → view (back x) = x ∧ Writable (back x)
  Good : Wt → Prop
  buffer : ∀ (w : Wt) (len : Usize), Good w → ∃ b w', world.buffer w len = ok (b, w') ∧
    (view b).val.length = len.val ∧ Writable b ∧ Good w'
  optionOctets : Option (List Nat) → Nat
  options : ∀ (w : Wt) r, Good w → ∃ n, world.option_octets w r = ok n ∧
    n.val = optionOctets (r.map TcpEngineRefines.route)

/-- RFC 9293 section 3.4.1: the services a row was opened with draw the ISS
of `source` for its pair: the four-microsecond clock plus the keyed offset. -/
theorem keyed_iss {B Wt : Type} (world : host.World Wt B) (source : TcpSpec.IssSource)
    (pair : TcpSpec.SocketPair) (st : host.Keyed Wt)
    (offset : st.offset.val = source.keyed source.key pair.key) (now : U64) :
    host.Keyed.Insts.Fictionet_engine_tcpTypesServices.iss world st now =
        ok (core.num.U32.wrapping_add (UScalar.cast .U32 (core.num.U64.wrapping_mul now 250#u64))
          st.offset, st) ∧
      TcpEngineRefines.seq (core.num.U32.wrapping_add
          (UScalar.cast .U32 (core.num.U64.wrapping_mul now 250#u64)) st.offset) =
        TcpSpec.wireSeq ((source.forPair pair).at now.val) := by
  obtain ⟨iss, call, val⟩ := iss_spec world st now
  have same : iss = core.num.U32.wrapping_add
      (UScalar.cast .U32 (core.num.U64.wrapping_mul now 250#u64)) st.offset := by
    have := call.symm
    simp only [host.Keyed.Insts.Fictionet_engine_tcpTypesServices.iss, lift, bind_ok,
      ok.injEq, Prod.mk.injEq] at this
    exact this.1
  subst same
  refine ⟨call, ?_⟩
  unfold TcpEngineRefines.seq TcpSpec.wireSeq TcpSpec.IssSource.at TcpSpec.IssSource.forPair
    TcpSpec.modulus SerialArithmetic.modulus SerialArithmetic.tcpBits
  rw [val, ← offset]
  congr 1

/-- The world of the connection on `pair`: the host's environment, the
pair, and the host's ISS source. Its services values are the ones whose
offset is the source's keyed function of the pair, over a good world. -/
def rowWorld {B Wt : Type} (E : Env B Wt) (source : TcpSpec.IssSource)
    (pair : TcpSpec.SocketPair) : TcpEngineRefines.World B (host.Keyed Wt) where
  asRef := E.asRef
  asMut := E.asMut
  clone := E.clone
  services := host.Keyed.Insts.Fictionet_engine_tcpTypesServices E.world
  view := E.view
  viewed := E.viewed
  cloned := E.cloned
  Writable := E.Writable
  writeView := E.writeView
  pair := pair
  source := source
  Serves st := E.Good st.world ∧ st.offset.val = source.keyed source.key pair.key
  iss st now serves := by
    obtain ⟨call, eq⟩ := keyed_iss E.world source pair st serves.2 now
    exact ⟨_, st, call, eq, serves⟩
  buffer st len serves := by
    obtain ⟨b, w', call, len', writable, good⟩ := E.buffer st.world len serves.1
    exact ⟨b, { st with world := w' }, by
      simp only [host.Keyed.Insts.Fictionet_engine_tcpTypesServices.buffer, call, bind_ok]; rfl,
      len', writable, good, serves.2⟩
  optionOctets := E.optionOctets
  options st r serves := by
    obtain ⟨n, call, eq⟩ := E.options st.world r serves.1
    exact ⟨n, by simp only [host.Keyed.Insts.Fictionet_engine_tcpTypesServices.option_octets,
      call], eq⟩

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
    (e : Tcp B (host.Keyed Wt) SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (a : TcpSpec.Shell × Machines.Trace (types.Below B) (types.Notice B) (types.Command B)
      (types.IpOutput B))
    (rel : TcpEngineRefines.RelOver W e a) (inv : (TcpEngineRefines.machine W start).Inv a)
    (now : Time) (input : Option (types.Below B)) :
    ∃ w e' left xs a',
      Tcp.Insts.Fictionet_coreSMUpBelow.step W.asRef W.asMut W.clone W.services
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
    (e : Tcp B (host.Keyed Wt) SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (a : TcpSpec.Shell × Machines.Trace (types.Below B) (types.Notice B) (types.Command B)
      (types.IpOutput B))
    (rel : TcpEngineRefines.RelOver W e a) (inv : (TcpEngineRefines.machine W start).Inv a)
    (now : Time) (call : types.Command B) :
    ∃ w e' left xs a',
      Tcp.Insts.Fictionet_coreSMDownCommand.step W.asRef W.asMut W.clone W.services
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
    (e : Tcp B (host.Keyed Wt) SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (a : TcpSpec.Shell × Machines.Trace (types.Below B) (types.Notice B) (types.Command B)
      (types.IpOutput B))
    (rel : TcpEngineRefines.RelOver W e a) :
    (∃ sends, Tcp.Insts.Fictionet_coreHoldsDownIpOutput.holds W.asRef W.asMut W.clone W.services e =
        ok sends ∧ (sends = true ↔ (TcpEngineRefines.machine W start).down.holds a)) ∧
    (∃ tells, Tcp.Insts.Fictionet_coreHoldsUpNotice.holds W.asRef W.asMut W.clone W.services e =
        ok tells ∧ (tells = true ↔ (TcpEngineRefines.machine W start).up.holds a)) ∧
    Tcp.Insts.Fictionet_coreWake.wake W.asRef W.asMut W.clone W.services e =
      ok ((TcpEngineRefines.machine W start).wake a) ∧
    (∃ o e' a', Tcp.Insts.Fictionet_coreSourceDownIpOutput.next W.asRef W.asMut W.clone W.services e =
        ok (o, e') ∧ (TcpEngineRefines.machine W start).down.give a o a' ∧
        TcpEngineRefines.RelOver W e' a') ∧
    (∃ o e' a', Tcp.Insts.Fictionet_coreSourceUpNotice.next W.asRef W.asMut W.clone W.services e =
        ok (o, e') ∧ (TcpEngineRefines.machine W start).up.give a o a' ∧
        TcpEngineRefines.RelOver W e' a') :=
  ⟨(conn W start).holdsDown e a rel, (conn W start).holdsUp e a rel, (conn W start).wake e a rel,
    (conn W start).down.next e a rel, (conn W start).up.next e a rel⟩

/-! ## The host's reads and slots, which move no connection -/

section Slots

variable {P : Type} {N M H : Usize}
variable (ip : endpoints.Ip P) (asRef : core.convert.AsRef B (Slice U8))
  (asMut : core.convert.AsMut B (Slice U8)) (clone : core.clone.Clone B) (world : host.World Wt B)

/-- The answer to the last command is pulled once: the pull gives it and
empties the slot, and nothing else changes. -/
theorem answer_next_spec (view : B → Slice U8)
    (s : State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (h : HostView)
    (rel : Rel view s h) :
    host.TcpHost.Insts.Fictionet_coreSourceAnswer.next s = ok (s.answer, { s with answer := none }) ∧
      s.answer.map answerOf = h.answer ∧
      Rel view { s with answer := none } { h with answer := none } := by
  refine ⟨rfl, rel.answer, ?_⟩
  have r := rel.slots view s h none s.pending
  simpa only [Option.map_none, rel.pending] using r

/-- Advice waits for IP ahead of everything else: the pull gives it and
empties its slot. -/
theorem advise_next_spec (view : B → Slice U8)
    (s : State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (h : HostView)
    (rel : Rel view s h) (a : endpoints.Advice) (pending : s.pending = some a) :
    host.TcpHost.Insts.Fictionet_coreSourceIpOutput.next ip asRef asMut clone world s =
        ok (some (.Advise a), { s with pending := none }) ∧
      h.pending = some (adviceOf a) ∧
      Rel view { s with pending := none } { h with pending := none } := by
  refine ⟨?_, ?_, ?_⟩
  · simp [host.TcpHost.Insts.Fictionet_coreSourceIpOutput.next, pending, core.option.Option.take]
  · rw [← rel.pending, pending]
    rfl
  · have r := rel.slots view s h s.answer none
    simpa only [Option.map_none, rel.answer] using r

/-- The host's wake is the earliest wake it has read from its connections. -/
theorem wake_spec (s : State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) :
    host.TcpHost.Insts.Fictionet_coreWake.wake s = ok s.earliest := rfl

/-- Before its earliest wake the host services nothing. -/
theorem service_quiet (s : State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (now : Time) (quiet : ¬ Machines.Due s.earliest now) :
    host.TcpHost.service ip asRef asMut clone world s now = ok (false, s) := by
  have due : host.due s.earliest now = ok false := by
    cases e : s.earliest with
    | none => rfl
    | some t =>
      rw [e] at quiet
      simp only [Machines.Due] at quiet
      simp [host.due, quiet]
  simp only [host.TcpHost.service, due, bind_ok, Bool.false_eq_true, ↓reduceIte]

/-- With no call held, `retry` does nothing. -/
theorem retry_none (s : State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (now : Time) (idle : s.held = none) :
    host.TcpHost.retry ip asRef asMut clone world s now = ok (false, s) := by
  cases s; simp_all [host.TcpHost.retry, core.option.Option.take]

/-- A command step while an answer or advice waits, with no call held and
before the earliest wake: the step returns at once, does not ask its
source, and changes nothing (UDP's `user_step_busy`). -/
theorem command_step_busy {I : Type} (src : Source I (host.Command B))
    (s : State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (now : Time) (i : I) (quiet : ¬ Machines.Due s.earliest now) (held : s.held = none)
    (busy : s.answer ≠ none ∨ s.pending ≠ none) :
    host.TcpHost.Insts.Fictionet_coreSMCommand.step ip asRef asMut clone world src s now i =
      ok (s.earliest, s, i) := by
  have keep : ({ s with held := none } : State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS
      IPQ USERQ DEFER) = s := by cases s; simp_all
  simp [host.TcpHost.Insts.Fictionet_coreSMCommand.step,
    service_quiet ip asRef asMut clone world s now quiet, host.TcpHost.retry, held,
    core.option.Option.take, keep, core.option.Option.is_some]
  intro ha hp
  rcases busy with h | h <;> contradiction

/-- A command step with room, no call held and before the earliest wake:
the step takes the source's next command, if any, and carries it out. -/
theorem command_step_take {I : Type} (src : Source I (host.Command B))
    (s : State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (now : Time) (i i' : I) (o : Option (host.Command B)) (pulled : src.next i = ok (o, i'))
    (quiet : ¬ Machines.Due s.earliest now) (held : s.held = none)
    (answer : s.answer = none) (pending : s.pending = none) :
    host.TcpHost.Insts.Fictionet_coreSMCommand.step ip asRef asMut clone world src s now i =
      match o with
      | none => ok (s.earliest, s, i')
      | some c => host.TcpHost.command ip asRef asMut clone world s now c >>=
          fun s' => ok (some now, s', i') := by
  cases o <;> simp [host.TcpHost.Insts.Fictionet_coreSMCommand.step,
    service_quiet ip asRef asMut clone world s now quiet, host.TcpHost.retry, held,
    core.option.Option.take, core.option.Option.is_some, answer, pending, pulled]
  all_goals cases s
  all_goals simp_all
  rfl

end Slots

#print axioms one_refines
#print axioms one_gives
#print axioms keyed_iss
#print axioms conn_of_events
#print axioms engine_below_spec
#print axioms engine_above_spec
#print axioms engine_reads
#print axioms answer_next_spec
#print axioms advise_next_spec
#print axioms wake_spec
#print axioms service_quiet
#print axioms retry_none
#print axioms command_step_busy
#print axioms command_step_take

end TcpHostProofs
