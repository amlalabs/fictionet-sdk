import StackProofs.Acceptance.Late
import StackProofs.Top.Accept.TcpAtRest
import TcpLayer.Top.Wake.InTime

/-! # At rest, a segment due again after an expiry was put off

The arm `TcpLate.expired`, in a stack that stood between two calls and rests at `t`. The retransmission timer expired, no
segment answered it (RFC 9293 3.10.8), and R2 did not stop the segment that waits (`StoppedByR2`). TCP's wake is then
at once (`TcpTop.wake_by_expired`), which a stack at rest does not have, unless the layer below put the connection off
(`TcpTop.PutOff`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program}
  {r : Records} {t : Nat} {nm : fictionet_interface_streams.tcp.TcpName}

theorem late_expired_put_off (stood : Stood codeOffsets s n state m g r) (rest : AtRest state t)
    (late : ConnectionNow codeOffsets s r nm fun c log =>
      TcpProtoSpec.ended (proj (entries log)) = false ∧ ¬ RetransmittedOnExpiry c.agreed (entries log) ∧
        ∃ y, earliestRtoPosition c.agreed (entries log) = some y ∧ ¬ StoppedByR2 c.agreed (entries log) y t) :
    TcpTop.PutOff p.tcp.fictionet_layer_tcpmemoryMemoryInst (tcpAtMtu state.sockets.tcp.host m.base.mtu)
      (tcpNameId nm) := by
  obtain ⟨cs, c, log, named, reads, now_, took, live, unanswered, y, waits, may⟩ := late
  obtain ⟨named, reads, now_⟩ := reads_at_model stood.with_.holds stood.with_.records named reads now_
  obtain ⟨w, run, past⟩ := rest.tcp_wake stood.with_.reached stood.with_.table.ready
  have clock := stood.tcp.inTime.host_clock stood.with_.program stood.with_.reached stood.with_.holds stood.with_.records
  rcases TcpTop.wake_by_expired stood.with_.reached.tcp.1 run reads named now_ live unanswered waits
    (option := codeOffsets.option) (fun _ _ => rfl) (fun syn others came => (took syn others came).2)
    (clock.trans rest.clock) with zero | put | stopped
  · have some_ : 0 < U64.max := by scalar_tac
    omega
  · exact put
  · exact absurd stopped may

end StackAccept
