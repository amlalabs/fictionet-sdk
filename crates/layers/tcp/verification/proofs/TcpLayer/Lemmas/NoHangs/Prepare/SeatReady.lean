import TcpLayer.Lemmas.NoHangs.Measure

/-! # What seating the ISS needs of a row

`SeatReady row`: SYN-RECEIVED has SND.UNA at the ISS, and if the row's first SYN is still to go (ISN due, SYN-SENT
or SYN-RECEIVED, SND.MAX = ISS), nothing is sent (SND.UNA = SND.NXT = ISS),
no path repair is pending, and no FIN is sent. `plan_row` seating the ISS
then does not raise
`rowSilent` (`Plan/Seat.lean`); `tick` keeps it (`Tick/*.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerNoHangs

/-- What seating the ISS needs of a row whose first SYN is still to go, and SND.UNA in SYN-RECEIVED. -/
structure SeatReady {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop where
  unsent : row.incarnation.isn = .Due →
    (row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived) →
    row.incarnation.send.max = row.incarnation.send.iss →
      row.incarnation.send.una = row.incarnation.send.iss ∧
      row.incarnation.send.next = row.incarnation.send.iss ∧
      row.flight.retry_end = 0#u64 ∧
      (∀ at', row.incarnation.send.fin ≠ .Sent at')
  received : row.incarnation.state = .SynReceived → row.incarnation.send.una = row.incarnation.send.iss

/-- `SeatReady` reads the ISN state, the state, the send variables and the
path repair; a cancelled repair keeps it too. -/
theorem SeatReady.of_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn} (h : SeatReady row)
    (hisn : row'.incarnation.isn = row.incarnation.isn)
    (hstate : row'.incarnation.state = row.incarnation.state)
    (hsend : row'.incarnation.send = row.incarnation.send)
    (hflight : row'.flight.retry_end = 0#u64 ∨ row'.flight = row.flight) : SeatReady row' := by
  refine ⟨fun hi hs hm => ?_, fun syn => by rw [hsend]; exact h.received (hstate ▸ syn)⟩
  rw [hisn] at hi; rw [hstate] at hs; rw [hsend] at hm
  obtain ⟨hu, hn, hrep, hfin⟩ := h.unsent hi hs hm
  refine ⟨by rw [hsend]; exact hu, by rw [hsend]; exact hn, ?_, by rw [hsend]; exact hfin⟩
  rcases hflight with hz | hf
  · exact hz
  · rw [hf]; exact hrep

theorem SeatReady.of_seated {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (h : row.incarnation.isn = .Seated) (una : row.incarnation.send.una = row.incarnation.send.iss) :
    SeatReady row :=
  ⟨fun due => (nomatch h.symm.trans due), fun _ => una⟩

/-- A row not in SYN-SENT or SYN-RECEIVED is `SeatReady`. -/
theorem SeatReady.of_state {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (h : row.incarnation.state ≠ .SynSent ∧ row.incarnation.state ≠ .SynReceived) :
    SeatReady row :=
  ⟨fun _ opening => (opening.elim h.1 h.2).elim, fun syn => absurd syn h.2⟩

end TcpLayerNoHangs
