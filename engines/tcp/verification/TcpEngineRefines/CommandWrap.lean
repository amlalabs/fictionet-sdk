import TcpEngineRefines.Finalize
import TcpEngineRefines.Events.Open
import TcpEngineRefines.Events.Flush

/-! # The command wrapper and the first public step theorems

Fable audit D3, stage 1 of D4. A command runs `before`, its core, then
`finalize` (lib.rs `command_event`). `command_event_plain` turns a core
that meets the contract `CommandCore` into the command's public step
theorem `CommandEventAt`, for a command whose spec core releases no
deferred segment and emits no segment (a spec fact, `PlainCommand`, proved
per command by computation).

- `passive_open_event`: OPEN with no remote socket (RFC 9293 section
  3.10.1).
- `recover_event`: recovery after losing sequence-space memory (RFC 9293
  section 3.4.3).

Both rest on `TimersSpec`, fork D's `timers_spec`, until it lands.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- The spec's core of command `x` releases nothing and emits no segment,
at every TCB, choice and ISS. -/
def PlainCommand (W : World B S) (x : types.Command B) : Prop :=
  ∀ (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (iss : Int),
    TcpSpec.guardedRelease t c ((command W.view x).event iss) = [] ∧
      TcpSpec.Plain (TcpSpec.guardedCore t c ((command W.view x).event iss)).2.1

/-- A command whose core meets the contract and whose spec core releases
nothing and emits no segment has its public step theorem. -/
theorem command_event_plain (W : World B S)
    (timers : TimersSpec W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (x : types.Command B) (spec : PlainCommand W x)
    (core : CommandCore W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER x) :
    CommandEventAt W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER x := by
  intro s a P L rel near inv clear stamp off free opened counts issBelow
  obtain ⟨b, hb, base, text, -, -, before⟩ := before_spec W s a.engine.tcb rel.body
  obtain ⟨mid, quiet⟩ := rel.mid
  have ready := TcpSpec.Ready.of_mid inv stamp rel.positions rel.body.clock opened counts
    issBelow
  obtain ⟨iss, fresh, cycle, s1, fx, hcore, split, mid1⟩ := core s a a.engine.tcb mid quiet ready
  obtain ⟨none, plainAll⟩ := spec a.engine.tcb a.choice iss
  have plain : TcpSpec.Plain fx := by
    rw [split, none, List.nil_append] at plainAll
    exact plainAll
  have take : TcpSpec.TakeAbove W.source a.choice a.engine (command W.view x)
      (TcpSpec.enqueue a.engine
        (TcpSpec.step a.engine.tcb a.choice a.engine.tcb.now ((command W.view x).event iss))) :=
    ⟨iss, fresh, rfl⟩
  have after := (take.mid off inv clear free).1
  have stamped := take.stamp off inv clear free stamp
  obtain ⟨s', hfin, rel'⟩ := finalize_plain_spec W timers ((command W.view x).event iss) rel inv
    near cycle after stamped before none split mid1 plain
  refine ⟨s', _, ?_, take, rel'⟩
  unfold Tcp.command_event
  simp only [hb, bind_ok, hcore, uncurry]
  exact hfin

/-! ## `.passiveOpen` -/

theorem passive_open_plain (W : World B S) : PlainCommand W (B := B) .PassiveOpen := by
  intro t c iss
  refine ⟨rfl, ?_⟩
  intro e he p hp
  subst hp
  simp only [command, TcpSpec.Command.event, TcpSpec.guardedCore, TcpSpec.quietBlocked,
    Bool.false_eq_true, ↓reduceIte, TcpSpec.stepCore] at he
  split at he <;> simp_all

/-- The core of `.passiveOpen` meets the contract. -/
theorem passive_open_contract (W : World B S) :
    CommandCore W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER .PassiveOpen := by
  intro s a t mid _ _
  refine ⟨0, trivial, trivial, ?_⟩
  obtain ⟨s', h, m⟩ := passive_open_core W a.choice mid
  exact ⟨s', (TcpSpec.stepCore t a.choice .passiveOpen).2.1, h,
    by simp [command, TcpSpec.Command.event, TcpSpec.guardedCore, TcpSpec.guardedRelease,
      TcpSpec.quietBlocked, TcpSpec.releasedBy], m⟩

/-- RFC 9293 section 3.10.1: the translated passive OPEN is the machine's
step for it. -/
theorem passive_open_event (W : World B S)
    (timers : TimersSpec W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) :
    CommandEventAt W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER .PassiveOpen :=
  command_event_plain W timers _ (passive_open_plain W) (passive_open_contract W)

/-! ## `.recover` -/

theorem recover_plain (W : World B S) : PlainCommand W (B := B) .Recover := by
  intro t c iss
  refine ⟨rfl, ?_⟩
  intro e he p hp
  subst hp
  simp only [command, TcpSpec.Command.event, TcpSpec.guardedCore, TcpSpec.quietBlocked,
    Bool.false_eq_true, ↓reduceIte, TcpSpec.stepCore] at he
  simp_all

/-- The core of `.recover` meets the contract: `Ready.positions` gives the
receive bound `flush` reads. -/
theorem recover_contract (W : World B S) :
    CommandCore W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER .Recover := by
  intro s a t mid _ ready
  refine ⟨0, trivial, trivial, ?_⟩
  obtain ⟨s', h, m⟩ := recover_core W a.choice mid ready.positions.rcvHigh
  exact ⟨s', (TcpSpec.stepCore t a.choice .recover).2.1, h,
    by simp [command, TcpSpec.Command.event, TcpSpec.guardedCore, TcpSpec.guardedRelease,
      TcpSpec.quietBlocked, TcpSpec.releasedBy], m⟩

/-- RFC 9293 section 3.4.3: the translated recovery is the machine's step
for it. -/
theorem recover_event (W : World B S)
    (timers : TimersSpec W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) :
    CommandEventAt W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER .Recover :=
  command_event_plain W timers _ (recover_plain W) (recover_contract W)

#print axioms command_event_plain
#print axioms passive_open_event
#print axioms recover_event

end TcpEngineRefines
