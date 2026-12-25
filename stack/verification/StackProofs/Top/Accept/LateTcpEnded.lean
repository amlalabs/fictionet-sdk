import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.TcpAtRest
import TcpLayer.Top.Calls.NothingLateEnd
import TcpLayer.Top.Wake.ByClock
import TcpLayer.Top.Wake.InTime

/-! # At rest, no connection should be over by TIME-WAIT or by the last ACK

Two of the three arms of `ShouldEnd`, in a stack that stood between two calls:

* TIME-WAIT over at `t` (RFC 9293 3.6.1): not while the stack rests at `t`
  (`time_wait_not_over_at_rest`, from TCP's `wake_by_time_wait` and `log_by_clock`);
* not the first to close, its FIN acknowledged and the peer's here: no connection that has not ended is
  so (`not_last_ack_waits`, from TCP's `last_ack_ends`).

Not a clause of the whole-stack statement, and not the arm `Late.ended`: the third arm of `ShouldEnd`, the
user timeout, is not here. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program}
  {r : Records} {t : Nat} {nm : fictionet_interface_streams.tcp.TcpName}

/-- At rest at `t`, TIME-WAIT of no connection is over two milliseconds before `t`. -/
theorem time_wait_not_over_at_rest (stood : Stood codeOffsets s n state m g r) (rest : AtRest state t)
    (late : ConnectionNow codeOffsets s r nm fun c log =>
      TcpProtoSpec.ended (proj (entries log)) = false ∧ timeWait c.agreed (proj (entries log)) = true ∧
        twAnchor c.agreed (proj (entries log)) + 2 * mslMs + 2 ≤ t) : False := by
  obtain ⟨cs, c, log, named, reads, now_, -, live, waits, over⟩ := late
  obtain ⟨named, reads, now_⟩ := reads_at_model stood.with_.holds stood.with_.records named reads now_
  obtain ⟨w, run, past⟩ := rest.tcp_wake stood.with_.reached stood.with_.table.ready
  have bound := TcpTop.wake_by_time_wait stood.with_.reached.tcp.1 run reads named now_ live waits
  have anchor : twAnchor c.agreed (proj (entries log)) ≤ state.sockets.tcp.host.clock.val :=
    (TcpTop.log_by_clock stood.with_.reached.tcp.1 reads named now_).2.2.2
  have early := stood.tcp_clock_early
  have msl : mslMs = 120000 := rfl
  omega

/-- No connection that has not ended was not the first to close, has its FIN acknowledged and has the
peer's. -/
theorem not_last_ack_waits (stood : Stood codeOffsets s n state m g r) :
    ¬ ConnectionNow codeOffsets s r nm fun c log =>
      TcpProtoSpec.ended (proj (entries log)) = false ∧ activeClose c.agreed (proj (entries log)) = false ∧
        ourFinAcked c.agreed (proj (entries log)) = true ∧ (peerFinSeq c.agreed (proj (entries log))).isSome := by
  rintro ⟨cs, c, log, named, reads, now_, -, live, passive, acked, peer⟩
  obtain ⟨named, reads, now_⟩ := reads_at_model stood.with_.holds stood.with_.records named reads now_
  have none := TcpTop.last_ack_ends stood.with_.reached.tcp.1 reads named now_ live passive peer
  rw [none] at acked
  cases acked

end StackAccept
