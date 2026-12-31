import UdpLayer.Top.Form.Retained

/-! # Initial recoverability of UDP's retained-source form

`udp_recoverable_start`: the empty log of `retainedUdpForm` is recoverable from time 0 whenever
the initial host facts are coherent. `udp_recoverable_start_of_allowed`: any allowed log of
`retainedUdpForm` witnesses coherent initial facts, so the empty log is recoverable from time 0. -/

open UdpLayerSim Machines

set_option autoImplicit false

namespace UdpLayerTop

/-- The empty log of `retainedUdpForm` is recoverable from time 0 under any coherent initial facts:
UDP starts with nothing queued or waiting to report and sets no initial deadline. -/
theorem udp_recoverable_start {facts : Udp.Host.Facts} {cfg : Cfg} (hc : facts.Coherent) :
    (retainedUdpForm facts cfg).Recoverable [] 0 :=
  Rfc.Recoverable.of_finished (r := retainedUdpForm facts cfg)
    ⟨{ res := { udp := { host := { ports := [] }, sockets := facts.sockets } }, live := none },
      Rfc.Runs.nil ⟨hc, rfl⟩, rfl, rfl⟩ 0

/-- Any allowed log of `retainedUdpForm` witnesses coherent initial facts, so the empty log is
recoverable from time 0. -/
theorem udp_recoverable_start_of_allowed {facts : Udp.Host.Facts} {cfg : Cfg}
    {l : List RetainedUdpEvent} (allowed : (retainedUdpForm facts cfg).Allowed l) :
    (retainedUdpForm facts cfg).Recoverable [] 0 := by
  obtain ⟨q, runs⟩ := allowed
  have hc : facts.Coherent := by
    induction runs with
    | nil h0 => exact h0.1
    | snoc _ _ ih => exact ih
  exact udp_recoverable_start hc

#print axioms udp_recoverable_start
#print axioms udp_recoverable_start_of_allowed

end UdpLayerTop
