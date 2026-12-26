import StackProofs.Top.Accept.DialNow

/-! # R2 stops the SYN of a dial no sooner than three minutes after the dial

"R2 for a SYN segment MUST be set large enough to provide retransmission of the segment for at least 3 minutes (MUST-23)"
(RFC 9293 3.8.3). The three minutes count from a segment on the record of the dial (`TcpTop.r2_of_syn`), which is no older
than the dial (`DialsTimed`). The millisecond over them is for the clock of TCP, which rounds down. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program}
  {r : Records} {d : Dial} {clock : Int}

theorem stopped_late (stood : Stood codeOffsets s n state m g r) (dialled : d ∈ g.dials)
    (stopped : ConnectionNow codeOffsets s r d.nm fun c log =>
      (sndState c.agreed (proj (entries log))).synAcked = false ∧ ∃ y, (sndState c.agreed (proj (entries log))).iss = some y ∧
        StoppedByR2 c.agreed (entries log) y (msOf clock)) :
    d.now + 180000000 ≤ clock := by
  obtain ⟨cs, c, log, named, reads, now, -, young, y, first, -, -, -, ⟨r2, limit, hit⟩, -⟩ := stopped
  obtain ⟨e, inside, starts, late⟩ := TcpTop.r2_of_syn young (.inl first) limit hit
  obtain ⟨x, there, is⟩ := stood.dial_entry dialled named reads now inside
    (fun _ _ same => by subst same; exact starts) (fun _ _ _ same => by subst same; exact starts)
  have := (stood.timed d dialled).2 x there e is starts
  unfold msOf at this late
  omega

#print axioms stopped_late

end StackAccept
