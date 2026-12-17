import TcpLayer.Effect.Conn.SendShut
import TcpLayer.Lemmas.Flight.SentTrace

/-! # A sent segment opens no send side

`Conn::sent` keeps the row's FIN or marks it sent, and leaves its state or goes on to the state
after our FIN. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem sent_shut {row next : conn.Conn B E} {built : output.Built} {now : U64}
    (step : next.incarnation.state = row.incarnation.state ∨
      (row.incarnation.state = .SynReceived ∧ next.incarnation.state = .FinWait1) ∨
      (row.incarnation.state = .Established ∧ next.incarnation.state = .FinWait1) ∨
      (row.incarnation.state = .CloseWait ∧ next.incarnation.state = .LastAck))
    (run : output.Conn.sent iR iM eR eM row built now = ok next) :
    SendShut row → SendShut next := by
  intro over
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, fin⟩ :=
    (TcpLayerFlight.sent_flight_trace iR iM eR eM run).writes
  show sendShut next.incarnation.state next.incarnation.send.fin
  have kept : row.incarnation.send.fin ≠ .None → next.incarnation.send.fin ≠ .None := by
    intro queued
    rw [fin]
    split
    · exact queued
    · nofun
  rcases over with closed | ⟨past, queued⟩
  · rcases step with same | ⟨state, _⟩ | ⟨state, _⟩ | ⟨state, _⟩
    · exact .inl (same.trans closed)
    all_goals rw [closed] at state; cases state
  · refine .inr ⟨?_, kept queued⟩
    rcases step with same | ⟨_, state⟩ | ⟨_, state⟩ | ⟨_, state⟩ <;> rw [‹next.incarnation.state = _›]
    · exact past
    all_goals nofun

#print axioms sent_shut

end TcpEffect
