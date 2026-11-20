import TcpEngineRefines.Events.Abort

/-! # An illegal option length (RFC 9293 section 3.1, MUST-7)

`illegal_options_core`: IP reports a segment whose option lengths are
illegal, Mid -> Mid against `TcpSpec.stepCore`. MUST-7 lets the engine
drop the segment or, in a synchronized state, reset the connection
(`Choice.illegalOptionReset`). The engine's choice never takes the reset
(`choice` leaves `illegalOptionReset` at `false`), so the event changes
nothing and says nothing on both sides. Were the choice taken, the spec's
arm is `abort` (`abort_core`).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- RFC 9293 section 3.1 (MUST-7): an illegal option length drops the
segment. `hc` is the step's choice (`Frame.choice`). -/
theorem illegal_options_core (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (c : TcpSpec.Choice) (hc : choice s.choice = c) (mid : Mid W s a t [] []) :
    ∃ s', rules.TcpConnection.below_core W.asRef W.asMut W.clone W.services s .IllegalOptions =
        ok ((TcpSpec.stepCore t c .illegalOptions).2.2, s') ∧
      Mid W s' a (TcpSpec.stepCore t c .illegalOptions).1
        (TcpSpec.releasedBy t c .illegalOptions) (TcpSpec.stepCore t c .illegalOptions).2.1 := by
  have hr : c.illegalOptionReset = false := by rw [← hc]; rfl
  refine ⟨s, ?_, ?_⟩
  · simp only [rules.TcpConnection.below_core, TcpSpec.stepCore, hr, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]
  · simp only [TcpSpec.stepCore, TcpSpec.releasedBy, hr, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]
    exact mid

#print axioms illegal_options_core

end TcpEngineRefines
