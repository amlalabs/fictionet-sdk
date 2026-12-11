import TcpLayer.Lemmas.NoHangs.Measure

/-! # What seating the ISS needs of a row

`SeatReady row`: if the row's first SYN is still to go (ISN due, SYN-SENT
or SYN-RECEIVED, SND.MAX = ISS), nothing is sent (SND.UNA = SND.NXT = ISS),
no path repair is pending, no FIN is sent, and a lost resend cursor lies at
least a flight below the ISS. `plan_row` seating the ISS then does not raise
`rowSilent` (`Plan/Seat.lean`); `tick` keeps it (`Tick/*.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerNoHangs

/-- What seating the ISS needs of a row whose first SYN is still to go. -/
def SeatReady {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.incarnation.isn = .Due →
  (row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived) →
  row.incarnation.send.max = row.incarnation.send.iss →
    row.incarnation.send.una = row.incarnation.send.iss ∧
    row.incarnation.send.next = row.incarnation.send.iss ∧
    row.flight.retry_end = 0#u64 ∧
    (∀ at', row.incarnation.send.fin ≠ .Sent at') ∧
    (row.incarnation.resend = .Lost →
      row.incarnation.send_cold.rxt.val + FLIGHT ≤ row.incarnation.send.iss.val)

/-- `SeatReady` reads the ISN state, the state, the send variables, the path
repair and the resend cursor; a cancelled repair keeps it too. -/
theorem SeatReady.of_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn} (h : SeatReady row)
    (hisn : row'.incarnation.isn = row.incarnation.isn)
    (hstate : row'.incarnation.state = row.incarnation.state)
    (hsend : row'.incarnation.send = row.incarnation.send)
    (hflight : row'.flight.retry_end = 0#u64 ∨ row'.flight = row.flight)
    (hres : row'.incarnation.resend = row.incarnation.resend)
    (hrxt : row'.incarnation.send_cold.rxt = row.incarnation.send_cold.rxt) : SeatReady row' := by
  intro hi hs hm
  rw [hisn] at hi; rw [hstate] at hs; rw [hsend] at hm
  obtain ⟨hu, hn, hrep, hfin, hlost⟩ := h hi hs hm
  refine ⟨by rw [hsend]; exact hu, by rw [hsend]; exact hn, ?_, by rw [hsend]; exact hfin,
    fun hl => ?_⟩
  · rcases hflight with hz | hf
    · exact hz
    · rw [hf]; exact hrep
  · rw [hsend, hrxt]; rw [hres] at hl; exact hlost hl

theorem SeatReady.of_seated {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (h : row.incarnation.isn = .Seated) : SeatReady row := by
  intro hd; rw [h] at hd; cases hd

/-- A row not in SYN-SENT or SYN-RECEIVED is `SeatReady`. -/
theorem SeatReady.of_state {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (h : row.incarnation.state ≠ .SynSent ∧ row.incarnation.state ≠ .SynReceived) :
    SeatReady row := by
  intro _ hs; rcases hs with hs | hs
  · exact absurd hs h.1
  · exact absurd hs h.2

end TcpLayerNoHangs
