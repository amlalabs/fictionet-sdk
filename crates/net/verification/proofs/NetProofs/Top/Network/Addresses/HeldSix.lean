import NetProofs.Top.Network.Addresses.Held

/-! # An IPv6 address the program just gave is the host's at once on a link that tests none

Such a link is one on bare IP: on Ethernet every link tests its addresses. IP was told of the address in the call
(`BareStand`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll StackAccept NetCalls

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {n next : NetOf p} {cidrs : Slice Cidr}

/-- `AddressesMeetTheirUse.held` for an IPv6 address. -/
theorem held_six (standing : Standing n) (ran : nativeNetwork.setIpAddrs p n cidrs = ok (.Ok (), next)) (untested : ¬ Tests n)
    {cidr : Cidr} (given : cidr ∈ cidrs.val) (six : ¬ IsIpv4 cidr.address) : Usable next cidr.address := by
  have after := standing_next standing ran
  refine usable_of_ipHas after ?_
  have here := (given_iff standing ran).mpr ⟨cidr, given, rfl⟩
  obtain ⟨_, _, _, _, dev, _, stood⟩ := standing
  obtain ⟨_, _, _, _, _, _, stood'⟩ := after
  have bare : n.iface.core.stack.link.medium = .Ip := by
    cases medium : n.iface.core.stack.link.medium with
    | Ip => rfl
    | Ethernet => exact absurd ⟨medium, by rw [stood.with_.reached.lower.called.probes]; decide⟩ untested
  have kept : next.iface.core.stack.link.medium = n.iface.core.stack.link.medium := by
    obtain ⟨_, _, _, _, _, ordered, there⟩ :=
      public_call_saw stood.with_.reached (.setIpAddrs (before := stateOf n dev) _ _ _ _ (took_addrs ran)) rfl
    exact there.lower.medium.trans ((congrArg (·.medium) ordered.valid.follows.base).trans stood.with_.reached.lower.medium.symm)
  generalize cidr.address = address at six here ⊢
  cases address with
  | V4 => exact absurd trivial six
  | V6 =>
    exact (stood'.bare (stood'.with_.reached.lower.medium.symm.trans (kept.trans bare))).has stood'.with_.reached
      stood'.with_.holds.ip here

#print axioms held_six

end NetAccept
