import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.TcpAtRest

/-! # A dial that heard only the answer to its SYN and is over waited out its time

It is over by TCP's own clock, a millisecond over three minutes after a segment on its record
(`TcpTop.AnsweredOnly.waited`), and the segment is no older than the dial (`DialsTimed`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program} {r : Records}
  {clock : Int} {d : Dial} {window : Nat}

theorem answered_over (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock)) (dialled : d ∈ g.dials)
    (outside : Outside s r d)
    (answered : g.answered d.handle = some window) (single : (g.got.drop d.got).length = 1)
    (over : Over codeOffsets s r d.nm) : EndedAlone s r g clock d := by
  rcases stood.answers d dialled outside _ answered single with passed | alone
  · exact .inr (passed clock rest.clock)
  have with_ := stood.with_
  have rel := tcpRel_of_reached with_.reached with_.records with_.holds
  obtain ⟨_, _, _, named, reads, now, -, ended⟩ := over
  rw [tcpHost_code, codeOffsets_cookie] at reads
  obtain ⟨x, there, e, is, starts, late⟩ := alone.waited rel named (with_.notLeft d dialled)
    (TcpTop.NameClosed.of_reading rel reads now ended)
  have first := stood.timed d dialled x there e is starts
  have passed := late.trans (stood.tcp_clock.trans rest.clock)
  unfold msOf at first passed
  exact .inr (.inl (by omega))

end StackAccept
