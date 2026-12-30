import AddressOctets
import NetProofs.Top.Network.Addresses.Given
import NetProofs.Top.Network.Addresses.Usable
import StackProofs.Top.Accept.GivenAsked
import StackProofs.Top.Accept.ProgramSetKept

/-! # The addresses of a list that was taken are the host's, and no others

The interface shows the list (`given_iff`). So the program can use its IPv4 addresses at once (`held_four`), and while
`any_ip` is off no address that the list leaves out (`addresses_left_out`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll StackAccept NetCalls

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {n next : NetOf p} {cidrs : Slice Cidr} {address : addresses.Address}

private theorem valueOf_inj {a b : addresses.Address} (family : isV6 a = isV6 b) (same : valueOf a = valueOf b) : a = b := by
  cases a <;> cases b <;> cases family
  · next a b => rw [← AddressOctets.u32_to_from a, UScalar.eq_of_val_eq same, AddressOctets.u32_to_from]
  · next a b => rw [← AddressOctets.u128_to_from a, UScalar.eq_of_val_eq same, AddressOctets.u128_to_from]

/-- The network after the call is one of the program's too. -/
theorem standing_next (standing : Standing n) (ran : nativeNetwork.setIpAddrs p n cidrs = ok (.Ok (), next)) :
    Standing next := by
  obtain ⟨_, _, _, _, dev, _, _⟩ := id standing
  exact standing.step (dev := dev) (.setIpAddrs _ _ _ _ (took_addrs ran))

/-- The addresses of the interface are those of the list the program reads. -/
theorem holdsNow_iff {shown : Slice Cidr} (standing : Standing n) (asked : nativeNetwork.ipAddrs p n = ok shown) :
    HoldsNow n.iface.core.cx.addressing address ↔ ∃ cidr ∈ shown.val, cidr.address = address := by
  obtain ⟨_, _, _, _, _, _, stood⟩ := standing
  obtain ⟨list, again, given⟩ := StackEffect.interface_ip_addrs_reads n.iface.core
  obtain rfl : list = shown := Library.ok_inj (again.symm.trans asked)
  obtain ⟨four, six⟩ := split_takes stood.settings.addresses.asGiven
  have held : heldBy n.iface.core.cx.addressing (isV6 address) = askedOf list.val (isV6 address) := by
    rw [given]
    cases isV6 address
    · exact (congrArg (List.map _) four).trans (fours_asked _)
    · exact (congrArg (List.map _) six).trans (sixes_asked _)
  unfold HoldsNow
  rw [held]
  constructor
  · rintro ⟨_, asked, value⟩
    obtain ⟨cidr, among, rfl⟩ := List.mem_map.mp asked
    obtain ⟨inside, family⟩ := List.mem_filter.mp among
    exact ⟨cidr, inside, valueOf_inj (of_decide_eq_true family) value⟩
  · rintro ⟨cidr, inside, rfl⟩
    exact ⟨_, List.mem_map.mpr ⟨cidr, List.mem_filter.mpr ⟨inside, decide_eq_true rfl⟩, rfl⟩, rfl⟩

/-- After the call they are those of its list. -/
theorem given_iff (standing : Standing n) (ran : nativeNetwork.setIpAddrs p n cidrs = ok (.Ok (), next)) :
    HoldsNow next.iface.core.cx.addressing address ↔ ∃ cidr ∈ cidrs.val, cidr.address = address := by
  have after := standing_next standing ran
  obtain ⟨_, asked, same⟩ := addresses_shown ran
  rw [holdsNow_iff after asked, same]

/-- `any_ip` stays as the program set it. -/
theorem any_ip_kept (standing : Standing n) (ran : nativeNetwork.setIpAddrs p n cidrs = ok (.Ok (), next))
    (off : nativeNetwork.anyIp p n = ok false) : next.iface.core.stack.ip.host.config.any_ip = false := by
  obtain ⟨_, _, _, _, dev, _, stood⟩ := standing
  exact (PublicCall.any_ip_after (.setIpAddrs (before := stateOf n dev) _ _ _ _ (took_addrs ran)) stood.with_.reached).trans
    (Library.ok_inj off)

/-- `AddressesMeetTheirUse.held` for an IPv4 address. -/
theorem held_four (standing : Standing n) (ran : nativeNetwork.setIpAddrs p n cidrs = ok (.Ok (), next)) {cidr : Cidr}
    (given : cidr ∈ cidrs.val) (four : IsIpv4 cidr.address) : Usable next cidr.address := by
  have after := standing_next standing ran
  refine usable_of_ipHas after ?_
  obtain ⟨_, _, _, _, _, _, stood⟩ := after
  have here := (given_iff standing ran).mpr ⟨cidr, given, rfl⟩
  generalize cidr.address = address at four here ⊢
  cases address with
  | V4 a => exact (ipHas_four stood.with_.reached a).mpr here
  | V6 => cases four

/-- `AddressesMeetTheirUse.leftOut` for the call that runs. -/
theorem addresses_left_out (standing : Standing n) (ran : nativeNetwork.setIpAddrs p n cidrs = ok (.Ok (), next))
    (off : nativeNetwork.anyIp p n = ok false) (out : ∀ cidr ∈ cidrs.val, cidr.address ≠ address) : Unusable next address := by
  have after := standing_next standing ran
  refine unusable_of_lacks after (any_ip_kept standing ran off) fun has => ?_
  obtain ⟨_, _, _, _, _, _, stood⟩ := after
  obtain ⟨cidr, given, is⟩ := (given_iff standing ran).mp (holdsNow_of_ipHas stood.with_.reached has)
  exact out cidr given is

#print axioms held_four
#print axioms addresses_left_out

end NetAccept
