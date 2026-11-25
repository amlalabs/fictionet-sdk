import IpPaths

/-!
# Witnesses: the local representation of an IPv6 path (RFC 8201 4, 5.2)

RFC 8201 5.2 leaves the local representation of a path to the node
(`HostConfig.pmtuPath6`, `pmtuKey`). These witnesses check the Packet Too Big
rule (`TooBigReceived6`) under a representation that keeps one estimate per
destination, and its RFC 8201 4 checks:

* a Packet Too Big lowers the estimate of the path it names, and of every path
  sharing its representation, and of no other (`perDestination_lowers`);
* the estimate kept under the path's own key instead of its representation is
  not what the rule allows (`perDestination_wrongKey_rejected`);
* a report below 1280 octets changes nothing (`perDestination_below1280_kept`,
  `perDestination_below1280_lowered_rejected`);
* a report above the estimate never raises it
  (`perDestination_raise_rejected`);
* a message whose quote matches no packet this node sent may be discarded, and
  one that does may not (`perDestination_forged_kept`,
  `perDestination_sent_kept_rejected`).
-/

namespace FictionetSpec.Ip.Host
namespace Witness

/-- `cfg0` keeping one PMTU estimate per IPv6 destination (RFC 8201 5.2: "An
implementation could use the destination address as the local representation
of a path"). -/
def cfgDest : HostConfig := { cfg0 with pmtuPath6 := fun k => ⟨true, [], k.destination, 0⟩ }

theorem cfgDest_valid : cfgDest.Valid :=
  { cfg0_valid with pmtuPath6 := fun _ _ => rfl }

/-- Another source and Traffic Class to the destination of `k6`. -/
def k6b : PathKey := ⟨true, [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3], k6.destination, 40⟩

/-- A path to another destination. -/
def k6c : PathKey := ⟨true, me6, [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10], 0⟩

/-- The state after a Packet Too Big reporting 1400 about `k6` at time 7. -/
def stDest : HostPaths := tooBig6Step cfgDest st0 7 k6 1400

/-- Positive witness (RFC 8201 4, 5.2): a Packet Too Big reporting 1400 about
`k6` meets the rule, and lowers the estimate of `k6` and of `k6b`, which shares
its destination, from the link's 1500 to 1400, while `k6c` stays at 1500. -/
theorem perDestination_lowers :
    TooBigReceived6 cfgDest st0 7 k6 1400 true stDest ∧
      st0.estimate cfgDest k6 = 1500 ∧ stDest.estimate cfgDest k6 = 1400 ∧
      stDest.estimate cfgDest k6b = 1400 ∧ stDest.estimate cfgDest k6c = 1500 := by
  refine ⟨tooBig6Step_ok cfgDest st0 7 k6 1400 true, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The estimate recorded under the path's own key, not its representation. -/
def stOwnKey : HostPaths := putPath st0 ⟨k6, 1400, some 7, none⟩

/-- Negative witness (RFC 8201 5.2): with one estimate per destination, a
Packet Too Big about `k6` that records the estimate under `k6` itself, leaving
the destination's estimate at 1500, is not what the rule allows. -/
theorem perDestination_wrongKey_rejected : ¬ TooBigReceived6 cfgDest st0 7 k6 1400 true stOwnKey := by
  intro h
  have := (tooBig6_estimate rfl rfl (by decide) h).1
  revert this
  decide +kernel

/-- Positive witness (RFC 8201 4: "If a node receives a Packet Too Big message
reporting a next-hop MTU that is less than the IPv6 minimum link MTU, it must
discard it"): a report of 1000 keeps the state. -/
theorem perDestination_below1280_kept : TooBigReceived6 cfgDest st0 7 k6 1000 true st0 := by
  unfold TooBigReceived6
  rw [ite_eq_right (by decide)]

/-- Negative witness (same rule): lowering the estimate on a report of 1000 is
not allowed. -/
theorem perDestination_below1280_lowered_rejected :
    ¬ TooBigReceived6 cfgDest st0 7 k6 1000 true stDest := by
  unfold TooBigReceived6
  rw [ite_eq_right (by decide)]
  intro h
  have := congrArg (fun st : HostPaths => st.estimate cfgDest k6) h
  revert this
  decide +kernel

/-- A state with the estimate raised back to 1450. -/
def stRaised : HostPaths := putPath stDest ⟨pmtuKey cfgDest k6, 1450, some 9, none⟩

/-- Negative witness (RFC 8201 4: "A node must not increase its estimate of the
Path MTU in response to the contents of a Packet Too Big message"): a report of
1450 at an estimate of 1400 does not raise it to 1450. -/
theorem perDestination_raise_rejected : ¬ TooBigReceived6 cfgDest stDest 9 k6 1450 true stRaised := by
  intro h
  have := tooBigReceived6_not_raised h
  revert this
  decide +kernel

/-- Positive witness (RFC 8201 4: "Nodes should appropriately validate the
payload of ICMPv6 PTB messages to ensure these are received in response to
transmitted traffic"): a Packet Too Big quoting no packet this node sent may
be discarded. -/
theorem perDestination_forged_kept : TooBigReceived6 cfgDest st0 7 k6 1400 false st0 := by
  unfold TooBigReceived6
  rw [ite_eq_left (by decide)]
  exact Or.inl ⟨rfl, rfl⟩

/-- Negative witness (RFC 8201 4: "When a node receives a Packet Too Big
message, it must reduce its estimate of the PMTU for the relevant path"): one
quoting a packet this node sent may not be ignored. -/
theorem perDestination_sent_kept_rejected : ¬ TooBigReceived6 cfgDest st0 7 k6 1400 true st0 := by
  intro h
  have := (tooBig6_estimate rfl rfl (by decide) h).1
  revert this
  decide +kernel

end Witness
end FictionetSpec.Ip.Host
