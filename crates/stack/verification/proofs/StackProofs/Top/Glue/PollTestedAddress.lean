import IpLayer.Top.Given.Routing
import IpLayer.Top.Given.Split
import IpLayer.Top.IdleNotice
import LinkLayer.Top.ReceiveLimit
import LinkLayer.Top.TestsPulled
import StackProofs.Top.Glue.PollDeadlineLink
import StackProofs.Top.Glue.PollIpIdle
import StackProofs.Top.Glue.PollNativeGivenSetters
import StackProofs.Top.Glue.PollNetTraceLinkHeld
import StackProofs.Top.Glue.PollNativeIpv6OnlyConfigure
import StackProofs.Top.Glue.PollPublicReachedSettingsIpPolls
import StackProofs.Top.Glue.PollPublicReachedSettingsLinkPolls

/-! # An Ethernet interface given its first IPv6 address

`testedDevice` is an Ethernet device with nothing to receive. Given `fe80::1/64`, a new interface over
it tests the address, and its IP has nothing to wait for (`tested_set_ip_addrs`). The pull that follows at time 0
leaves both so (`PublicReached.told_tested`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines Machines.Calls LinkLayerForm

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}

namespace StackGlue.Poll

/-- An Ethernet device that receives nothing and never has room to send. -/
def testedDevice : device.Device Unit where
  capabilities := fun _ => ok ⟨.Ethernet, 1514#usize, false⟩
  receive := fun _ _ => ok (none, ())
  release := fun _ => ok ()
  transmit := fun _ _ _ => ok (none, fun _ => ())
  send := fun _ => ok ()

/-- Its station address. -/
def testedStation : Std.Array U8 6#usize := Array.make 6#usize [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8] (by decide)

private def octets : Std.Array U8 16#usize :=
  Array.make 16#usize [254#u8, 128#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8]
    (by decide)

private def held : fictionet_layer_ip.Cidr6 := ⟨core.num.U128.from_be_bytes octets, 64#u8⟩

private theorem held_value : held.address.val = 338288524927261089654018896841347694593 := by
  change (core.num.U128.from_be_bytes octets).val = _
  rw [CodecMeaning.u128_from_be_bytes]
  decide

/-- `fe80::1/64`, as `set_ip_addrs` takes it. -/
def testedCidrs : Slice fictionet_core.addresses.Cidr := Slice.from [⟨.V6 octets, 64#u8⟩] (by scalar_tac)

private theorem cidrs_val : testedCidrs.val = [⟨.V6 octets, 64#u8⟩] := by simp [testedCidrs]

variable {im : IpMemory} {ipArenas : im.Arenas}

/-- What a run of `set_ip_addrs` with that address leaves, on a Link of 1280 bytes or more that holds
no IPv6 address, when the interface has no addressing yet and no route was given. -/
theorem tested_set_ip_addrs {s next : ifaceOn! lm im} {answer : Bool} {c₀ : _root_.Link.Calls.Config}
    {l : List LinkConfigEv} {h : LinkCrossed} (run : iface.InterfaceOf.give_ip_addrs lm.mem im.mem s testedCidrs = ok (answer, next))
    (six : 1280 ≤ s.stack.link.device_mtu.val) (rel : LinkConfigRel c₀ s.stack.link l h)
    (none_ : s.cx.asked = StackEffect.noAddressing) (clock : s.stack.last_now = s.stack.link.now)
    (empty : s.stack.link.nd.own_len = 0#usize)
    (given : s.cx.given_routes = fictionet_layer_ip.given.GivenRoutes.NONE) (idle : IpLayerTop.Idle s.stack.ip) :
    answer = true ∧ TestsAddress next.stack.link ∧ IpLayerTop.Idle next.stack.ip ∧
      next.stack.last_now = s.stack.last_now ∧ next.stack.link.medium = s.stack.link.medium ∧
      next.cx.device_ip_mtu = s.cx.device_ip_mtu := by
  obtain ⟨kept, of, -, list⟩ := (IpGiven.given_addrs_of_spec testedCidrs).2 (by simp [Slice.length, cidrs_val])
  obtain ⟨v4, n4, v6, n6, split, -, -, count4, take6, -, count6⟩ := IpGiven.given_addrs_split_spec kept
  have fours : IpGiven.fours kept.list = [] := by rw [list, cidrs_val]; rfl
  have sixes : IpGiven.sixes kept.list = [held] := by rw [list, cidrs_val]; rfl
  have none_ : n4 = 0#usize := UScalar.eq_of_val_eq (by rw [count4, fours]; rfl)
  have one : n6 = 1#usize := UScalar.eq_of_val_eq (by rw [count6, sixes]; rfl)
  subst none_ one
  rw [sixes] at take6
  have take6 : v6.val.take 1 = [held] := take6
  rcases set_ip_addrs_made run with ⟨refused, _⟩ | ⟨_, _, _, _, _, _, mid, of', split', _, routed, taken, same⟩
  · exact (refused.not_taken of split ⟨by decide, by decide, fun _ => six⟩).elim
  cases Library.ok_inj (of'.symm.trans of)
  cases Library.ok_inj (split'.symm.trans split)
  rw [given, IpGiven.routing_none] at routed
  cases Library.ok_inj routed
  rcases taken with ⟨⟨-, holds⟩, -⟩ | ⟨-, configured⟩
  · rw [none_] at holds
    exact absurd (congrArg (·.n6) holds) (by simp [StackEffect.noAddressing])
  unfold iface.InterfaceOf.configure at configured
  obtain ⟨⟨taken, stack⟩, ran, configured⟩ := Library.bind_ok_inv configured
  cases taken with
  | false =>
    obtain ⟨len4, len6, asked4, asked6, length4, length6, prefix4, prefix6, refused⟩ :=
      stack_configure_refused_addresses ran
    have zero : len4 = 0#usize := UScalar.eq_of_val_eq (by rw [StackEffect.address_count_val length4]; rfl)
    have single : len6 = 1#usize := UScalar.eq_of_val_eq (by rw [StackEffect.address_count_val length6]; rfl)
    subst zero single
    have none4 : asked4 = initEmptySlice fictionet_layer_ip.Cidr4 := by
      obtain ⟨part, part_run, value⟩ := Library.ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := 0#usize }
          v4.to_slice (by simp [Slice.length, Array.val_to_slice]))
      cases Library.ok_inj (part_run.symm.trans prefix4)
      apply Slice.ext
      rw [value.1]
      simp [initEmptySlice, List.slice]
    have one6 : asked6.val = [held] := by
      obtain ⟨part, part_run, value⟩ := Library.ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := 1#usize }
          v6.to_slice (by simp [Slice.length, Array.val_to_slice]))
      cases Library.ok_inj (part_run.symm.trans prefix6)
      rw [value.1, ← take6]
      simp [List.slice]
    rw [none4, native_addrs_valid_ipv6_only asked6 (by
      intro e inside
      rw [one6, List.mem_singleton] at inside
      subst inside
      rw [held_value]
      exact ⟨by decide, by decide, by decide, by decide⟩)] at refused
    cases Library.ok_inj refused
  | true =>
    simp only [Std.uncurry_apply_pair, ↓reduceIte] at configured
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj configured
    subst same
    obtain ⟨⟨stages⟩, link, _, _, last⟩ := stack_configure_factor ran
    have first : Array.index_usize v6 0#usize = ok held := by
      obtain ⟨x, read, value⟩ := Library.ok_of_spec (Array.index_usize_spec v6 0#usize (by simp))
      rw [read]
      congr 1
      have head : (v6.val.take 1)[0]? = some held := by rw [take6]; rfl
      rw [value]
      simpa using head
    exact ⟨rfl, stages.tests rel clock empty first
      (fun eq => by have := congrArg UScalar.val eq; rw [held_value] at this; exact absurd this (by decide))
      (fun eq => by have := congrArg UScalar.val eq; rw [held_value] at this; exact absurd this (by decide))
      (by rw [held_value]; decide), stages.ip_idle { idle with }, last, link.1, rfl⟩

private theorem idle_keeper : IpPullKeeper (im := im) IpLayerTop.Idle where
  notice up ran idle := idle.notice up ran
  take_failed_v6 ran idle := idle.take_failed_v6 (mem := StackEffect.Tx.ipMem im) ran

/-- The word of new addresses at time 0 ends no test and gives IP nothing to wait for. -/
theorem PublicReached.told_tested {p : PublicProfile} {state : p.State} {m : PublicModel p} {next : p.Iface}
    {told : p.Sockets} (reached : PublicReached p state m)
    (tells : iface.InterfaceOf.tell_ip_addrs p.link.mem p.ip.mem p.tcp p.udp state.ifaceState state.sockets = ok (next, told))
    (zero : state.ifaceState.stack.last_now = 0#u64) (tests : TestsAddress state.ifaceState.stack.link)
    (idle : IpLayerTop.Idle state.ifaceState.stack.ip) :
    TestsAddress next.stack.link ∧ IpLayerTop.Idle next.stack.ip ∧ next.stack.last_now = 0#u64 ∧
      next.stack.link.medium = state.ifaceState.stack.link.medium ∧ next.cx = state.ifaceState.cx := by
  obtain ⟨_, _, -, pull⟩ := tell_ip_addrs_ran tells
  obtain ⟨_, ⟨low, early⟩, -⟩ := reached.link_log_held
  have clock : LinkLayerTop.callClock 0#u64 state.ifaceState.stack.link = 0 := by
    have : state.ifaceState.stack.last_now.val = 0 := congrArg UScalar.val zero
    simp only [LinkLayerTop.callClock]
    scalar_tac
  obtain ⟨at_, -, still⟩ := pull_phase_keeps_link
    (Kept := fun now link => now = 0#u64 ∧ LinkLayerTop.TestsRest now True link ∧ TestsAddress link)
    (fun ⟨at_, rests, tests⟩ ran => ⟨at_, rests.pull ran, rests.still_tests ran tests⟩) pull
    ⟨zero, by rw [zero]; exact .at_zero reached.lower.called.ready.1 clock, tests⟩
  obtain ⟨kept, context, -⟩ := pull_phase_keeps_ip_property idle_keeper _ _ pull
  exact ⟨still, kept idle, at_, pull_phase_keeps_medium _ _ pull, context⟩

/-- A new interface over that device at time 0. -/
theorem tested_interface (room : StackEffect.LinkRoom arenas) (ipRoom : StackDifftest.ArenasSuit ipArenas 1500) (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) :
    ∃ s : ifaceOn! lm im,
      iface.InterfaceOf.new lm.mem im.mem testedDevice arenas ipArenas (some testedStation) sources ports ipv4Ids 1500#usize () ⟨0#u64⟩ =
        ok (some s, ()) ∧
      s.stack.last_now = 0#u64 ∧ s.stack.link.medium = .Ethernet ∧ s.stack.link.device_mtu = 1500#u32 ∧
      s.cx.device_ip_mtu = 1500#u32 ∧ s.stack.link.nd.own_len = 0#usize ∧
      fictionet_layer_link.Link.impl.receive_limit lm.mem s.stack.link = ok core.num.Usize.MAX ∧ IpLayerTop.Idle s.stack.ip := by
  obtain ⟨s, make, mtu⟩ := standard_ethernet_interface_constructor room ipRoom testedDevice () false testedStation sources ports ipv4Ids
    ⟨0#u64⟩ rfl (by decide)
  have made := iface_new_initial_facts testedDevice (some testedStation) sources ports ipv4Ids _ _ _ s make
  have zero : s.stack.last_now = 0#u64 := by
    have read := made.ifaceInvariants.clockMicros
    rw [made.nowEq] at read
    obtain ⟨ms, run, value⟩ := Machines.as_millis_spec ⟨0#u64⟩
    rw [Library.ok_inj (read.symm.trans run)]
    exact UScalar.eq_of_val_eq value
  obtain ⟨_, medium, _, _, link, _, _, _, caps, ⟨_, linkOf⟩, linkNew, _, same, _⟩ := made.readback
  cases Library.ok_inj caps
  have ethernet : medium = .Ethernet := by
    simp only [iface.link_of, lift, Std.bind_ok] at linkOf
    exact (congrArg Prod.fst (Option.some.inj (Library.ok_inj linkOf))).symm
  obtain ⟨linkMedium, linkMtu, _, _, _, _, _, noOwn, _⟩ := link_new_initial_fields _ _ _ _ _ _ linkNew
  have same := same zero
  exact ⟨s, make, zero, by rw [same]; exact linkMedium.trans ethernet, by rw [same]; exact linkMtu.trans mtu, mtu,
    by rw [same]; exact noOwn, by rw [same]; exact LinkLayerTop.new_receive_limit linkNew,
    made.ip_idle⟩

#print axioms tested_set_ip_addrs
#print axioms PublicReached.told_tested
#print axioms tested_interface

end StackGlue.Poll
