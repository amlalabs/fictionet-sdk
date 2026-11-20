import TcpEngineRefines.Events.Keeps

/-! # Opening (RFC 9293 section 3.10.1)

The event cores of OPEN, against `TcpSpec.stepCore`, in the shape of
`finish_batch_core`: from the relation in the middle of an event with
nothing released and nothing staged (`Rel.mid`), the translated
`command_core` gives the relation with the spec's TCB after the event,
its effects staged, nothing released, and the spec's refresh flag.

- `passive_open_core`: `.passiveOpen`. CLOSED becomes LISTEN, passive,
  and the user is told "ok"; any other state answers "connection already
  exists".
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- RFC 9293 section 3.10.1, OPEN with no remote socket. -/
theorem passive_open_core (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (c : TcpSpec.Choice) (mid : Mid W s a t [] []) :
    ∃ s', rules.TcpConnection.command_core W.asRef W.asMut W.clone W.services s .PassiveOpen =
        ok ((TcpSpec.stepCore t c .passiveOpen).2.2, s') ∧
      Mid W s' a (TcpSpec.stepCore t c .passiveOpen).1 (TcpSpec.releasedBy t c .passiveOpen)
        (TcpSpec.stepCore t c .passiveOpen).2.1 := by
  have r := mid.body.tcb
  have hst : types.State.Insts.CoreCmpPartialEqState.eq s.tcb.state .Closed =
      ok (decide (t.state = .closed)) := state_is r.state
  by_cases h : t.state = .closed
  · have r' : TcbRel { s.tcb with state := .Listen, passive := true }
        { t with state := .listen, passive := true } :=
      { r with state := rfl, passive := rfl, rtt := r.rtt.leave }
    have k : Keeps t { t with state := .listen, passive := true } := by
      constructor <;> rfl
    obtain ⟨s', hp, -, m⟩ := push_fx_mid W (mid_tcb mid r' k (SendShape.keep k (by simp [TcpSpec.holdsSequence, h]))) (.Notice .Ok) (by simp) (by intro p h; cases h)
    refine ⟨s', ?_, ?_⟩
    · simp only [rules.TcpConnection.command_core, rules.TcpConnection.passive_open, hst, h,
        decide_true, bind_ok, ↓reduceIte, rules.TcpConnection.tell, hp, TcpSpec.stepCore]
    · simp only [TcpSpec.stepCore, h, ↓reduceIte, TcpSpec.releasedBy]
      exact m
  · obtain ⟨s', hp, -, m⟩ := push_fx_mid W mid (.Notice (.Error .Exists)) (by simp) (by intro p h; cases h)
    refine ⟨s', ?_, ?_⟩
    · simp only [rules.TcpConnection.command_core, rules.TcpConnection.passive_open, hst, h,
        decide_false, bind_ok, Bool.false_eq_true, ↓reduceIte, rules.TcpConnection.fail, rules.TcpConnection.tell,
        hp, TcpSpec.stepCore]
    · simp only [TcpSpec.stepCore, h, ↓reduceIte, TcpSpec.releasedBy]
      exact m

#print axioms passive_open_core

end TcpEngineRefines
