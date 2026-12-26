import StackProofs.Top.Glue.PollReturnsAsk
import StackProofs.Effect.Iface.AddressingSame
import StackProofs.Effect.SetReassemblyTimeout
import StackProofs.Top.Glue.PollPublicClockContextObservationsContext
import StackProofs.Top.Glue.PollNativeHardwareSetterFrame
import IpLayer.Top.Given.Routing
import IpLayer.Top.Given.Split
import StackProofs.Top.Glue.PollEgressState

/-! # The interface's setters and reads return -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State}

/-- The setters and reads of the interface return at any state. -/
theorem PublicAsk.setReceiveLimit_returns (limit : Usize) :
    (PublicAsk.setReceiveLimit limit : PublicAsk p).Returns before := by
  unfold PublicAsk.Returns Stack.set_receive_limit fictionet_layer_link.Link.set_receive_limit
  simp only [Std.bind_ok]
  exact ⟨_, rfl⟩

theorem PublicAsk.setReassemblyTimeout_returns (timeout : time.Duration) :
    (PublicAsk.setReassemblyTimeout timeout : PublicAsk p).Returns before :=
  StackEffect.set_reassembly_timeout_returns _ _

theorem PublicAsk.readMedium_returns : (PublicAsk.readMedium : PublicAsk p).Returns before := ⟨_, rfl⟩

theorem PublicAsk.readReceiveLimit_returns : (PublicAsk.readReceiveLimit : PublicAsk p).Returns before := ⟨_, rfl⟩

theorem PublicAsk.readReassemblyTimeout_returns : (PublicAsk.readReassemblyTimeout : PublicAsk p).Returns before :=
  let ⟨read, run, _⟩ := StackEffect.reassembly_timeout_eq before.ifaceState.stack
  ⟨read, run⟩

theorem PublicAsk.readAnyIp_returns : (PublicAsk.readAnyIp : PublicAsk p).Returns before := ⟨_, rfl⟩

theorem PublicAsk.deviceIpMtu_returns : (PublicAsk.deviceIpMtu : PublicAsk p).Returns before := ⟨_, rfl⟩

theorem PublicAsk.readNow_returns : (PublicAsk.readNow : PublicAsk p).Returns before := ⟨_, rfl⟩

theorem PublicAsk.readAddressing_returns : (PublicAsk.readAddressing : PublicAsk p).Returns before := ⟨_, rfl⟩

/-- The lists kept read back on every list (IP's I3). -/
theorem PublicAsk.readIpAddrs_returns : (PublicAsk.readIpAddrs : PublicAsk p).Returns before := by
  change ∃ answer, iface.InterfaceOf.ip_addrs before.ifaceState = ok answer
  unfold iface.InterfaceOf.ip_addrs
  exact (IpGiven.given_addrs_as_slice _).imp fun _ read => read.1

theorem PublicAsk.readRoutes_returns : (PublicAsk.readRoutes : PublicAsk p).Returns before := by
  change ∃ answer, iface.InterfaceOf.routes before.ifaceState = ok answer
  unfold iface.InterfaceOf.routes
  exact (IpGiven.given_routes_as_slice _).imp fun _ read => read.1

theorem PublicAsk.readHardwareAddr_returns : (PublicAsk.readHardwareAddr : PublicAsk p).Returns before :=
  stack_hardware_addr_returns before.ifaceState.stack

/-- `set_routes` returns at any state, for any list: `of`, `split` and `routing` return on every
list (IP's I2, I5, I6). -/
theorem PublicAsk.setRoutes_returns (routes : Slice fictionet_layer_ip.given.GivenRoute) :
    (PublicAsk.setRoutes routes : PublicAsk p).Returns before := by
  change ∃ answer next, iface.InterfaceOf.set_routes before.ifaceState routes = ok (answer, next)
  obtain ⟨made, listed⟩ : ∃ made, fictionet_layer_ip.given.GivenRoutes.of routes = ok made := by
    obtain ⟨refused, taken⟩ := IpGiven.given_routes_of_spec routes
    by_cases why : 8 < routes.length ∨ ∃ r ∈ routes.val, IpGiven.RefusedGateway r.via_router
    · exact ⟨_, refused.mpr why⟩
    · rw [not_or] at why
      obtain ⟨_, kept, -⟩ := taken (Nat.not_lt.mp why.1) fun r inside group => why.2 ⟨r, inside, group⟩
      exact ⟨_, kept⟩
  unfold iface.InterfaceOf.set_routes iface.InterfaceOf.set_addressing
  rw [listed, Std.bind_ok]
  cases made with
  | none => exact ⟨_, _, rfl⟩
  | some list =>
    obtain ⟨v4, n4, v6, n6, split, -⟩ := IpGiven.given_addrs_split_spec before.ifaceState.cx.given_addrs
    obtain ⟨routing, routed⟩ : ∃ routing, fictionet_layer_ip.given.GivenRoutes.routing list
        before.ifaceState.cx.given_addrs = ok routing := ⟨_, IpGiven.given_routes_routing_spec _ _⟩
    obtain ⟨other, compares, -⟩ := StackEffect.addressing_other
      { v4, n4, v6, n6, routing } before.ifaceState.cx.addressing
    simp only [split, routed, compares, Std.bind_ok, Std.uncurry_apply_pair]
    cases other <;> exact ⟨_, _, rfl⟩

theorem PublicAsk.sourceFor_returns (remote : addresses.Address) :
    (PublicAsk.sourceFor remote : PublicAsk p).Returns before := by
  have reads := public_context_reads before.ifaceState
  cases remote with
  | V4 octets => exact ⟨_, reads.source4 octets⟩
  | V6 octets =>
    by_cases zero : core.num.U128.from_be_bytes octets = 0#u128
    · exact ⟨_, reads.source6Unspecified octets zero⟩
    · obtain ⟨_, run, _⟩ := reads.source6 octets zero
      exact ⟨_, run⟩

theorem PublicAsk.directedBroadcast_returns (remote : U32) :
    (PublicAsk.directedBroadcast remote : PublicAsk p).Returns before :=
  ⟨_, (public_context_reads before.ifaceState).broadcast remote⟩

/-- Any address, on either medium. -/
theorem PublicAsk.setHardwareAddr_returns (address : Option (Std.Array U8 6#usize)) :
    (PublicAsk.setHardwareAddr address : PublicAsk p).Returns before :=
  stack_set_hardware_addr_returns before.ifaceState.stack address

#print axioms PublicAsk.setReceiveLimit_returns
#print axioms PublicAsk.setReassemblyTimeout_returns
#print axioms PublicAsk.readMedium_returns
#print axioms PublicAsk.readReceiveLimit_returns
#print axioms PublicAsk.readReassemblyTimeout_returns
#print axioms PublicAsk.readAnyIp_returns
#print axioms PublicAsk.deviceIpMtu_returns
#print axioms PublicAsk.readNow_returns
#print axioms PublicAsk.readAddressing_returns
#print axioms PublicAsk.readIpAddrs_returns
#print axioms PublicAsk.readRoutes_returns
#print axioms PublicAsk.readHardwareAddr_returns
#print axioms PublicAsk.setRoutes_returns
#print axioms PublicAsk.sourceFor_returns
#print axioms PublicAsk.directedBroadcast_returns
#print axioms PublicAsk.setHardwareAddr_returns

end StackGlue.Poll
