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

A deadline a bounded wait after TCP's clock is a time (`log_by_clock`, `Stood.tcp_clock_early`,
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
  obtain ⟨cs, c, log, named, reads, now_, -, live, i, x, more, came, owes, over, none_⟩ := late
  obtain ⟨named, reads, now_⟩ := reads_at_model stood.with_.holds stood.with_.records named reads now_
  obtain ⟨w, run, past⟩ := rest.tcp_wake stood.with_.reached stood.with_.table.ready
  rcases TcpTop.wake_by_late_ack stood.with_.reached.tcp.1 run reads named now_ live came owes none_ with by_ | put
  · have came : x.t ≤ state.sockets.tcp.host.clock.val :=
      (TcpTop.log_by_clock stood.with_.reached.tcp.1 reads named now_).2.1 x more (List.mem_of_getElem? came)
    have early := stood.tcp_clock_early
    have delay : ackDelayMs = 500 := rfl
    omega
  · exact put

theorem late_keep_alive_put_off (stood : Stood codeOffsets s n state m g r) (rest : AtRest state t)
    (late : ConnectionNow codeOffsets s r nm fun c log =>
      TcpProtoSpec.ended (proj (entries log)) = false ∧
        (keepAliveNow tcpEndpointConfig (entries log)).1 = true ∧
        established c.agreed (proj (entries log)) = true ∧
        ((sndState c.agreed (proj (entries log))).una = (sndState c.agreed (proj (entries log))).nxt ∧
          queued c.agreed (entries log) = 0) ∧
        (((entries log).any fun | .user _ .close => true | _ => false) = false ∧
          peerFinSeq c.agreed (proj (entries log)) = none) ∧
        keepAlivesUnanswered c.agreed (proj (entries log)) = 0 ∧
        lastMoved (entries log) + (keepAliveNow tcpEndpointConfig (entries log)).2 + 2 ≤ t) :
    TcpTop.PutOff p.tcp.fictionet_layer_tcpmemoryMemoryInst (tcpAtMtu state.sockets.tcp.host m.base.mtu)
      (tcpNameId nm) := by
  obtain ⟨cs, c, log, named, reads, now_, -, live, on, up, idle, ends, first, over⟩ := late
  obtain ⟨named, reads, now_⟩ := reads_at_model stood.with_.holds stood.with_.records named reads now_
  obtain ⟨w, run, past⟩ := rest.tcp_wake stood.with_.reached stood.with_.table.ready
  rcases TcpTop.wake_by_keep_alive stood.with_.reached.tcp.1 run reads named now_ live on up idle.1
    (closeCall_eq ▸ ends.1) first (fun _ _ => sent_le_lastMoved) (fun _ _ => received_le_lastMoved)
    (fun _ _ => user_le_lastMoved) with by_ | put
  · obtain ⟨sent, received, called, -⟩ := TcpTop.log_by_clock stood.with_.reached.tcp.1 reads named now_
    have moved : lastMoved (entries log) ≤ state.sockets.tcp.host.clock.val := lastMoved_le sent received called
    have short := TcpTop.keep_alive_interval_short stood.with_.reached.tcp.1 reads named now_ on
    have early := stood.tcp_clock_early
    omega
  · exact put

end StackAccept
