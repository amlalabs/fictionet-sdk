import LinkLayer.Top.Untried
import StackProofs.Top.Accept.AssignedStand
import StackProofs.Top.Accept.SourceHeldNow

/-! # An IPv6 address just given is not IP's while Link tests it

On Ethernet Link tests an address it did not hold before, and `set_ip_addrs` returns before a probe is sent
(`set_ip_addrs_untried`). IP has an IPv6 address only once Link has assigned it (`AssignedStand`), so it does not have
this one (`untried_lacks`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerWire LinkLayerTop StackAccept StackGlue.Poll

set_option autoImplicit false

namespace StackAcceptJoin

variable {p : PublicProfile} {state : p.State} {m : PublicModel p} {a : Std.Array U8 16#usize}
  {s : Settings}

/-- **An address that the interface did not show** is untried after the call that gives it. -/
theorem set_ip_addrs_untried (reached : PublicReached p state m) (ethernet : m.base.medium = .Ethernet)
    (new : ¬ HoldsNow state.ifaceState.cx.addressing (.V6 a)) {cidrs : Slice fictionet_core.addresses.Cidr} {next : p.Iface}
    {told : p.Sockets} (ran : iface.InterfaceOf.set_ip_addrs p.link.mem p.ip.mem p.tcp p.udp state.ifaceState cidrs state.sockets =
      ok (true, next, told)) : Untried (core.num.U128.from_be_bytes a) next.stack.link := by
  have start : Untried (core.num.U128.from_be_bytes a) state.ifaceState.stack.link := by
    refine .of_absent reached.lower.called (reached.lower.medium.trans ethernet) fun own held is => new ?_
    obtain ⟨cidr, asked, same⟩ := List.mem_map.mp ((reached.lower.held.shown.1.addrs6 _).mp (List.mem_map_of_mem held))
    exact ⟨_, List.mem_map_of_mem asked, congrArg UScalar.val (same.trans is)⟩
  obtain ⟨given, gives, ⟨no, -⟩ | ⟨-, tells⟩⟩ := StackEffect.set_ip_addrs_ran ran
  · cases no
  have given_ : Untried (core.num.U128.from_be_bytes a) given.stack.link := by
    rcases set_ip_addrs_made gives with ⟨-, no, -⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, takes, rfl⟩
    · cases no
    rcases takes with ⟨-, -, rfl⟩ | ⟨-, configured⟩
    · exact start
    unfold iface.InterfaceOf.configure at configured
    obtain ⟨⟨applied, _⟩, stack, made⟩ := Library.bind_ok_inv configured
    cases applied with
    | false => cases (Library.ok_pair_inj made).1
    | true =>
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj made
      exact stack_configure_keeps_link .address4 .set_ipv4_broadcasts (fun plain untried => untried.request plain) stack start
  obtain ⟨_, _, -, pull⟩ := tell_ip_addrs_ran tells
  exact pull_phase_keeps_link (Kept := fun _ => Untried _) .pull pull given_

/-- **IP does not have an address that is untried at Link.** -/
theorem untried_lacks (reached : PublicReached p state m) (ip : s.ip = m.base.ipCfg) (stand : AssignedStand state m)
    (untried : Untried (core.num.U128.from_be_bytes a) state.ifaceState.stack.link) :
    ¬ IpHas state.ifaceState.stack.ip (.V6 a) := by
  intro has
  obtain ⟨_, _, _, _, _, st, at_⟩ := reached_ip reached
  have own := (ipHas_six (s := s) reached ip (ip ▸ (at_.control.reasons reached.covered).control.any_start) a).mp has
  rw [ip, show RfcFormIpReading.ipAddrOf (.V6 a) = _ from (u128_from_be_bytes_wire a).symm] at own
  obtain ⟨_, held, is, assigned⟩ := stand.of_own6 reached at_.runsInit own
  exact untried.not_assigned held is assigned

#print axioms set_ip_addrs_untried
#print axioms untried_lacks

end StackAcceptJoin
