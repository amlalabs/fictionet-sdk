import TcpLayer.Top.Wake.RowWakes
import StackProofs.Top.Accept.LastMoved
import StackProofs.Top.Accept.TcpAtRest
import TcpLayer.Top.Wake.ByClock
import TcpLayer.Top.Wake.InTime
import TcpLayer.Top.Wake.KeepAliveShort

/-! # At rest, an ACK or a first keep-alive that is late was put off

Two arms of `TcpLate`, in a stack that stood between two calls and rests at `t`: the layer below put the connection off
(`TcpTop.PutOff`) when

* an ACK is owed for half a second at `t` (RFC 9293 3.8.6.3, MUST-40): `late_ack_put_off`, from TCP's
  `wake_by_late_ack`;
* the first keep-alive was due two milliseconds before `t` (RFC 9293 3.8.4): `late_keep_alive_put_off`, from TCP's
  `wake_by_keep_alive`.

A deadline a bounded wait after TCP's clock is a time (`log_by_clock`, `Stood.clock_early`,
`keep_alive_interval_short`), so a wake of never does not excuse either. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program}
  {r : Records} {t : Nat} {nm : fictionet_interface_streams.tcp.TcpName}

theorem late_ack_put_off (stood : Stood codeOffsets s n state m g r) (rest : AtRest state t)
    (late : ConnectionNow codeOffsets s r nm fun c log =>
      TcpProtoSpec.ended (proj (entries log)) = false ∧
        ∃ (i : Nat) (x : Rx) (more : RecvMore), (entries log)[i]? = some (.received x more) ∧
          needsAck c.agreed (proj ((entries log).take i)) x = true ∧ x.t + 500 ≤ t ∧
          ∀ j y how, i < j → (entries log)[j]? = some (.sent y how) →
            acksRx c.agreed (proj ((entries log).take i)) x y = false) :
    TcpTop.PutOff p.tcp.fictionet_layer_tcpmemoryMemoryInst (tcpAtMtu state.sockets.tcp.host m.base.mtu)
      (tcpNameId nm) := by
  refine not_due_at_rest stood rest late fun run named reads now_ _ ⟨live, i, x, more, came, owes, over, none_⟩ => ?_
  refine (TcpTop.wake_by_late_ack stood.with_.reached.tcp.1 (TcpTop.row_wakes stood.with_.reached.tcp.1 run) reads named now_ live came owes none_).imp_left
    fun by_ => ?_
  have came : x.t ≤ state.sockets.tcp.host.clock.val :=
    (TcpTop.log_by_clock stood.with_.reached.tcp.1 reads named now_).2.1 x more (List.mem_of_getElem? came)
  have clock := stood.tcp_clock
  have early := stood.clock_early
  have delay : ackDelayMs = 500 := rfl
  omega

theorem late_keep_alive_put_off (stood : Stood codeOffsets s n state m g r) (rest : AtRest state t)
    (late : ConnectionNow codeOffsets s r nm fun c log =>
      TcpProtoSpec.ended (proj (entries log)) = false ∧
        (keepAliveNow tcpEndpointConfig (entries log)).1 = true ∧
        established c.agreed (proj (entries log)) = true ∧
        ((sndState c.agreed (proj (entries log))).una = (sndState c.agreed (proj (entries log))).nxt ∧
          queued c.agreed (entries log) = 0) ∧
        (((entries log).any fun | .user _ .close => true | _ => false) = false ∧
          peerFinSeq c.agreed (proj (entries log)) = none) ∧
        keepAlivesUnanswered c.agreed (entries log) = 0 ∧
        lastMoved (entries log) + (keepAliveNow tcpEndpointConfig (entries log)).2 + 2 ≤ t) :
    TcpTop.PutOff p.tcp.fictionet_layer_tcpmemoryMemoryInst (tcpAtMtu state.sockets.tcp.host m.base.mtu)
      (tcpNameId nm) := by
  refine not_due_at_rest stood rest late fun {_ _ _ log} run named reads now_ took
    ⟨live, on, up, idle, ends, unanswered, over⟩ => ?_
  refine (TcpTop.wake_by_keep_alive stood.with_.reached.tcp.1 run reads named now_ live on up idle.1
    idle.2 (closeCall_eq ▸ ends.1) unanswered (option := codeOffsets.option) (fun _ _ => rfl)
    (fun syn others came => (took syn others came).2) (fun _ _ => sent_le_lastMoved) (fun _ _ => received_le_lastMoved)
    (fun _ _ => user_le_lastMoved)).imp_left fun by_ => ?_
  obtain ⟨sent, received, called, -⟩ := TcpTop.log_by_clock stood.with_.reached.tcp.1 reads named now_
  have moved : lastMoved (entries log) ≤ state.sockets.tcp.host.clock.val := lastMoved_le sent received called
  have short := TcpTop.keep_alive_interval_short stood.with_.reached.tcp.1 reads named now_ on
  have clock := stood.tcp_clock
  have early := stood.clock_early
  omega

end StackAccept
