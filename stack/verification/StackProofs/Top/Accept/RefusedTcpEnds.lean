import StackProofs.Top.Accept.FinalDone
import StackProofs.Top.Accept.TcpAtRest
import TcpLayer.Top.Wake.InTime
import TcpLayer.Top.Wake.UserTimeout

/-! # After a poll that sends, no connection is over, whatever the device refused

TCP wakes after the poll, or the device was full and `Tcp::run_timers` ended what was over (`tcp_after_sending_poll`). In
both no connection is past its two MSL (RFC 9293 3.6.1, `CallRan.time_wait_not_over`) or its user timeout (3.10.8,
`CallRan.user_timeout_not_over`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept.CallRan

open StackGlue.Poll StackAccept StackAcceptJoin

variable {p : PublicProfile} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {crossed : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}
  {nm : fictionet_interface_streams.tcp.TcpName}

/-- The clock the poll left is the poll's. -/
private theorem last_now (c : CallRan codeOffsets s n call m next seen crossed calls items g r step) :
    after.ifaceState.stack.last_now.val = msOf step.now := by
  rw [last_now_eq_msOf c.there.lower.maxTime c.there.lower.timeRead, ← c.ran.shown.clock_after]

/-- TCP's wake is past the poll, or no connection is over at it. -/
private theorem tcp_after (c : CallRan codeOffsets s n call m next seen crossed calls items g r step)
    (sending : sends step.call = true) :
    (∃ w, (StackHeadlineJoin.tcpTakes p.tcp.fictionet_layer_tcpmemoryMemoryInst).LayerInst.wake
        (tcpAtMtu after.sockets.tcp.host next.base.mtu) = ok w ∧ msOf step.now < w.val) ∨
      TcpTop.NoneOver p.tcp.fictionet_layer_tcpmemoryMemoryInst after.ifaceState.stack.last_now
        (tcpAtMtu after.sockets.tcp.host next.base.mtu) := by
  refine (tcp_after_sending_poll c.stood.with_.tcpDue c.stood.with_.reached c.there c.ran sending).imp (fun later => ?_) id
  obtain ⟨w, run, -⟩ := c.there.tcp_wake_before
  exact ⟨w, (TcpLayerTop.wake_mtu _ next.base.mtu).trans run, c.last_now ▸ later w run⟩

theorem time_wait_not_over (c : CallRan codeOffsets s n call m next seen crossed calls items g r step)
    (sending : sends step.call = true) :
    ¬ ConnectionNow codeOffsets s (r.and (recordsSeen seen items)) nm fun c log =>
      TcpProtoSpec.ended (proj (entries log)) = false ∧ timeWait c.agreed (proj (entries log)) = true ∧
        twAnchor c.agreed (proj (entries log)) + 2 * mslMs + 2 ≤ msOf step.now := by
  rintro ⟨cs, _, log, named, reads, now_, -, live, waits, over⟩
  obtain ⟨named, reads, now_⟩ := reads_at_model c.holds c.records named reads now_
  rcases c.tcp_after sending with ⟨w, run, later⟩ | none_
  · have := TcpTop.wake_by_time_wait c.there.tcp.1 run reads named now_ live waits
    omega
  · have := none_.time_wait c.there.tcp.1 reads named now_ live waits
    have := c.last_now
    omega

theorem user_timeout_not_over (c : CallRan codeOffsets s n call m next seen crossed calls items g r step)
    (sending : sends step.call = true) :
    ¬ ConnectionNow codeOffsets s (r.and (recordsSeen seen items)) nm fun c log =>
      TcpProtoSpec.ended (proj (entries log)) = false ∧
        userTimeoutExpiredAt c.agreed (entries log) (msOf step.now - 2) = true := by
  rintro ⟨cs, _, log, named, reads, now_, took, live, over⟩
  obtain ⟨named, reads, now_⟩ := reads_at_model c.holds c.records named reads now_
  have scale := fun syn others came => (took syn others came).2
  have clock := c.tcp_clock sending
  rcases c.tcp_after sending with ⟨w, run, later⟩ | none_
  · have by_ := TcpTop.wake_by_user_timeout c.there.tcp.1 run reads named now_ live
      (option := codeOffsets.option) (fun _ _ => rfl) scale over
    rw [Machines.Rfc.clock, show Machines.callTime 0#u64 = 0 from rfl, Nat.zero_max,
      TcpTop.latest_eq_host_clock c.there.tcp.1] at by_
    exact Nat.not_le_of_lt later (by_.trans (max_le clock (Nat.sub_le ..)))
  · have most : after.ifaceState.stack.last_now.val ≤ facade.MAX_INSTANT_MS.val := c.there.lower.maxTime
    have far := fictionet_layer_tcp.seq.FAR_val
    rw [max_instant_ms_val] at most
    have not_ := none_.user_timeout c.there.tcp.1 reads named now_ live (c.last_now ▸ clock) (by scalar_tac)
      (option := codeOffsets.option) (fun _ _ => rfl) scale
    rw [TcpLayerLetGo.unexpired_before not_ (c.last_now ▸ Nat.sub_le ..)] at over
    cases over

end StackAccept.CallRan

