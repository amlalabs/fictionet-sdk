import IpLayer.Lemmas.Arrive.ClockMoves
import IpLayer.Lemmas.Queue.Pop
import IpLayer.Top.Ready
import IpLayer.Top.Rfc.IpProgressAux

/-! # IP's wake is later than the clock when no message is ready

`WaitsAfter` holds after `prepare` (`RoutedAt.prepare_waits`), and a call at the same time that leaves the routes, the
wake asked for and the reassemblies keeps it (`WaitsAfter.host`). With it, and no message ready, `wake` answers a time
after the clock of the call. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerExpire IpLayerMoves Machines

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

/-- The wake IP asked for, the end of each reassembly and of each static route that has not ended are after the clock
of a call at `now`. -/
structure WaitsAfter (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) : Prop where
  want : max (callNow now).val s.host.now.val < s.host.want_wake.val
  reassembly : max (callNow now).val s.host.now.val < s.reasm.earliest.val
  readable : IpEffect.RoutesReadable mem s.host
  routes : max (callNow now).val s.host.now.val < IpEffect.routeEnd mem s.host

/-- When no message is ready, IP's wake is after the clock. -/
theorem WaitsAfter.wake_later (waits : WaitsAfter mem s now) (quiet : Ip.ready mem s now = ok false)
    (early : max (callNow now).val s.host.now.val < U64.max - 1) {w : U64}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.wake mem s = ok w) :
    max (callNow now).val s.host.now.val < w.val := by
  obtain ⟨_, read, first⟩ := IpEffect.of_not_ready quiet
  obtain ⟨timers, run, -, least⟩ := IpEffect.ip_wake_timers run
  obtain ⟨value, front⟩ := wake_after_prepare mem s now timers read first early run
  have := waits.want; have := waits.reassembly; have := waits.routes
  have := least waits.readable
  omega

/-- A call at `now` that leaves the routes, the wake asked for and the reassemblies. -/
theorem WaitsAfter.host (waits : WaitsAfter mem s now) (small : now.val < U64.max)
    (moves : ClockMoves now s.host s'.host) (reasm : s'.reasm.earliest = s.reasm.earliest) : WaitsAfter mem s' now := by
  have same : max (callNow now).val s'.host.now.val = max (callNow now).val s.host.now.val := by
    rw [callNow_of_lt small]
    have := moves.clock; have := moves.late
    omega
  exact ⟨by rw [same, moves.want]; exact waits.want, by rw [same, reasm]; exact waits.reassembly,
    moves.readable waits.readable, by rw [same]; exact moves.lt_routeEnd waits.routes⟩

end IpLayerTop
