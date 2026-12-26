import StackProofs.Top.Accept.DialNow
import TcpLayer.Top.Wake.StoppedLate

/-! # R2 stops a segment of a dial no sooner than three minutes after the dial

"R2 for a SYN segment MUST be set large enough to provide retransmission of the segment for at least 3 minutes (MUST-23)"
(RFC 9293 3.8.3). The three minutes count from a segment on the record of the dial (`TcpTop.stopped_late`), which is no older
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
      ∃ y, StoppedByR2 c.agreed (entries log) y (msOf clock)) :
    d.now + 180000000 ≤ clock := by
  obtain ⟨cs, c, log, named, reads, now, -, y, stopped⟩ := stopped
  have calls : ∀ e ∈ entries log, ∀ t r2, e ≠ .user t (.setR2 r2) := by
    rintro _ inside t r2 rfl
    obtain ⟨x, there, is⟩ := stood.dial_entry dialled named reads now inside (by simp) (by simp)
    exact stood.with_.notLeft d dialled x there (is ▸ .inr (.inr (.inr ⟨r2, rfl⟩)))
  obtain ⟨member, rfl⟩ := TcpTop.open_now reads named now
  obtain ⟨e, inside, starts, late⟩ :=
    TcpTop.stopped_late reads named member calls stopped
  obtain ⟨x, there, is⟩ := stood.dial_entry dialled named reads now inside
    (fun _ _ same => by subst same; exact starts) (fun _ _ _ same => by subst same; exact starts)
  have := (stood.timed d dialled).2 x there e is starts
  unfold msOf at this late
  omega

#print axioms stopped_late

end StackAccept
