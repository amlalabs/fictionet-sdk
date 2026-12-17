import StackProofs.Top.Glue.PollNetTraceStationCallStep

/-! # `net`'s hardware address setter at a reached state

`NetStationCall` has every way `set_hardware_addr` in `net/src/iface.rs` returns. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}
variable {before after : p.State} {model : PublicModel p} {hardware wanted next : NetHardwareAddress}
  {answer : NetHardwareAnswer}

/-- What every call from a reached state does, whatever it is given. -/
inductive NetStationLaw (p : PublicProfile) (before : p.State) (model : PublicModel p) (hardware : NetHardwareAddress) :
    NetHardwareAddress → NetHardwareAnswer → p.State → NetHardwareAddress → Prop where
  /-- One native field moved, and the model has the event that says so. -/
  | taken {address : Std.Array U8 6#usize} {native : Stack p.R p.MB}
      (ethernet : before.ifaceState.stack.link.medium = .Ethernet) (allowed : StationAddressAllowed address)
      (ran : Stack.set_ethernet_addr before.ifaceState.stack address = ok (true, native))
      (state : before.withStack native = EgressState.withStation before address)
      (valid : ∀ {after : p.State} (call : PublicCall p before after), call.DeviceCalls [] → call.IpSteps [] → call.Valid p model
        (model.withStation address allowed.individual) [.linkStep (setAddressEv address allowed.individual)])
      (reached : PublicReached p (before.withStack native) (model.withStation address allowed.individual)) :
      NetStationLaw p before model hardware (.ethernet address) (.Ok ()) (before.withStack native) (.ethernet address)
  | ip (bare : before.ifaceState.stack.link.medium = .Ip) (reached : PublicReached p before model) :
      NetStationLaw p before model hardware .ip (.Ok ()) before .ip
  | refused {wanted : NetHardwareAddress} (misfit : ¬ wanted.Fits before.ifaceState.stack.link.medium)
      (reached : PublicReached p before model) :
      NetStationLaw p before model hardware wanted (.Err .refused) before hardware

theorem NetStationCall.law (reached : PublicReached p before model)
    (call : NetStationCall p before hardware wanted answer after next) :
    NetStationLaw p before model hardware wanted answer after next := by
  cases call with
  | taken fits ran =>
    rcases stack_set_ethernet_addr_moves reached ran fits.2.individual with
      ⟨ethernet, _, state, after⟩ | ⟨_, no, _⟩
    · exact .taken ethernet fits.2 ran state (station_valid fits.2.individual) after
    · cases no
  | declined fits ran =>
    rcases stack_set_ethernet_addr_moves reached ran fits.2.individual with ⟨_, yes, _⟩ | ⟨bare, _⟩
    · cases yes
    · exact nomatch bare.symm.trans fits.1
  | ip bare => exact .ip bare reached
  | refused misfit => exact .refused misfit reached

/-- The call returns, whatever the state and the address. -/
theorem netStationCall_returns (before : p.State) (hardware wanted : NetHardwareAddress) :
    ∃ answer after next, NetStationCall p before hardware wanted answer after next := by
  by_cases fits : wanted.Fits before.ifaceState.stack.link.medium
  · cases wanted with
    | ip => exact ⟨_, _, _, .ip fits⟩
    | ethernet address =>
      have ran : Stack.set_ethernet_addr before.ifaceState.stack address =
          ok (true, (EgressState.withStation before address).ifaceState.stack) := by
        unfold Stack.set_ethernet_addr
        simp only [fits.1, Std.bind_ok, ↓reduceIte, EgressState.withStation, withStationAddress]
      exact ⟨_, _, _, .taken fits ran⟩
  · exact ⟨_, _, _, .refused fits⟩

/-- It succeeds exactly for an address that fits. -/
theorem NetStationCall.ok_iff (call : NetStationCall p before hardware wanted answer after next) :
    answer = .Ok () ↔ wanted.Fits before.ifaceState.stack.link.medium := by
  cases call with
  | taken fits _ => exact ⟨fun _ => fits, fun _ => rfl⟩
  | declined fits ran =>
    rcases stack_set_ethernet_addr_reached ran (stationAddressReached_start _) with ⟨_, yes, _⟩ | ⟨bare, _⟩
    · cases yes
    · exact nomatch bare.symm.trans fits.1
  | ip bare => exact ⟨fun _ => bare, fun _ => rfl⟩
  | refused misfit => exact ⟨nofun, fun fits => absurd fits misfit⟩

/-- What `hardware_addr` reads is the station's address. -/
def NetHardwareAddress.Reads (hardware : NetHardwareAddress) (state : p.State) : Prop :=
  hardware = match state.ifaceState.stack.link.medium with
    | .Ip => .ip
    | .Ethernet => .ethernet state.ifaceState.stack.link.address

theorem NetStationCall.reads (call : NetStationCall p before hardware wanted answer after next)
    (read : hardware.Reads before) : next.Reads after := by
  cases call with
  | taken fits ran =>
    rcases stack_set_ethernet_addr_reached ran (stationAddressReached_start _) with ⟨ethernet, _, rfl, _⟩ | ⟨bare, _⟩
    · simp only [NetHardwareAddress.Reads, ethernet]
    · exact nomatch bare.symm.trans fits.1
  | declined fits ran =>
    rcases stack_set_ethernet_addr_reached ran (stationAddressReached_start _) with ⟨_, yes, _⟩ | ⟨bare, _⟩
    · cases yes
    · exact nomatch bare.symm.trans fits.1
  | ip bare =>
    have medium : before.ifaceState.stack.link.medium = .Ip := bare
    simp only [NetHardwareAddress.Reads, medium]
  | refused _ => exact read

#print axioms NetStationCall.law
#print axioms netStationCall_returns
#print axioms NetStationCall.ok_iff
#print axioms NetStationCall.reads

end StackGlue.Poll
