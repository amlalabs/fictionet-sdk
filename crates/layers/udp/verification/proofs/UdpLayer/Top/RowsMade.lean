import UdpLayer.Top.Form.Sizes

/-! # The rows after a run

There are the rows of the start and those the events made. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp
open UdpLayerSim Machines

set_option autoImplicit false

namespace UdpLayerTop

@[simp] theorem rowsMade_append (first next : List RetainedUdpEvent) :
    rowsMade (first ++ next) = rowsMade first + rowsMade next := List.countP_append ..

theorem octetsNow_length (start : Udp.Host.Sockets) (run : List RetainedUdpEvent) :
    (octetsNow start run).length = start.length + rowsMade run := by
  have after (octets : List Nat) (event : RetainedUdpEvent) :
      (octetsAfter octets event).length = octets.length + rowsMade [event] := by
    unfold octetsAfter
    split <;> simp_all [rowsMade]
  induction run using List.reverseRecOn with
  | nil => simp [octetsNow, rowsMade]
  | append_singleton run event ih =>
    rw [octetsNow, List.foldl_append, List.foldl_cons, List.foldl_nil, ← octetsNow, after, ih, rowsMade_append,
      Nat.add_assoc]

/-- A run has as many sockets as it began with and made. -/
theorem sockets_of_run {facts₀ : Udp.Host.Facts} {c₀ : Cfg} {run : List RetainedUdpEvent} {q : RunWithConfig}
    (runs : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) run q) :
    q.res.udp.sockets.length = facts₀.sockets.length + rowsMade run := by
  rw [← octetsNow_length, ← octets_of_run runs, List.length_map]

end UdpLayerTop
