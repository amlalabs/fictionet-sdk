import TcpLayer.Top.Wake.RowWakes
import StackProofs.Acceptance.Late
import StackProofs.Top.Accept.EcnHeldOfHold
import StackProofs.Top.Accept.TcpAtRest
import TcpLayer.Top.Wake.InTime
import TcpLayer.Top.Wake.TimeoutShort

/-! # At rest, a segment whose retransmission timer ran out was put off

The arm `TcpLate.again`, in a stack that stood between two calls and rests at `t`. The timeout of the segment that waits was over
two milliseconds before `t`, counted from every entry of the record that starts its timer (RFC 6298 5). TCP's wake is no later
than the timeout after one of them (`TcpTop.wake_by_resend`), which is a time (`TcpTop.timeout_by_clock`). So the layer below put
the connection off (`TcpTop.PutOff`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program}
  {r : Records} {t : Nat} {nm : fictionet_interface_streams.tcp.TcpName}

theorem late_again_put_off (stood : Stood codeOffsets s n state m g r) (rest : AtRest state t)
    (late : ConnectionNow codeOffsets s r nm fun c log =>
      TcpProtoSpec.ended (proj (entries log)) = false ∧
        ∃ y, earliestRtoPosition c.agreed (entries log) = some y ∧
          ∀ (k : Nat) e, (entries log)[k]? = some e → startsTimer c.agreed ((entries log).take k) y e →
            (e.time : Rat) + wholeRto tcpEndpointConfig.rto c.agreed ((entries log).take (reactionEnd (entries log) k)) + 2 ≤
              t) :
    TcpTop.PutOff p.tcp.fictionet_layer_tcpmemoryMemoryInst (tcpAtMtu state.sockets.tcp.host m.base.mtu)
      (tcpNameId nm) := by
  refine not_due_at_rest stood rest late fun {w _ _ _} run named reads now_ took ⟨live, y, waits, over⟩ => ?_
  refine (TcpTop.wake_by_resend stood.with_.reached.tcp.1 (TcpTop.row_wakes stood.with_.reached.tcp.1 run) reads named now_ live waits (option := codeOffsets.option)
    (fun _ _ => rfl) fun syn others came => (took syn others came).2).imp_left fun ⟨k, e, at_, starts, _, by_⟩ => ?_
  have due := over k e at_ <| by
    cases e with
    | received x more =>
      rcases starts with new | echo | ⟨ack, taken, zero, idle⟩
      · exact .inl new
      · exact .inr (.inl echo)
      · exact .inr (.inr ⟨ack, taken, idle, by simpa [proj, Entry.event?, List.filterMap_append] using zero⟩)
    | timerExpired => trivial
    | sent => exact starts.2
    | _ => exact starts
  rw [wholeRto_eq] at due
  have soon := by_.trans
    (TcpTop.timeout_by_clock stood.with_.reached.tcp.1 reads named now_ (List.mem_of_getElem? at_) _)
  have soon : w.val ≤ state.sockets.tcp.host.clock.val + 60000 := by exact_mod_cast soon
  have clock := stood.tcp_clock
  have early := stood.clock_early
  exact ⟨by exact_mod_cast (by linarith : (w.val : Rat) ≤ t), by omega⟩

end StackAccept
