import NetProofs.Top.Network.Addresses.Held
import StackProofs.Top.Accept.AddressUntried

/-! # An IPv6 address the program just gave is not usable while the link tests it

IP does not have it yet (`untried_lacks`), so it is `Unusable`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll StackAccept StackAcceptJoin NetCalls

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {n next : NetOf p} {cidrs before : Slice Cidr}

/-- `AddressesMeetTheirUse.tested` for the call that runs. -/
theorem addresses_tested (standing : Standing n) (ran : nativeNetwork.setIpAddrs p n cidrs = ok (.Ok (), next))
    (off : nativeNetwork.anyIp p n = ok false) (tests : Tests n) (asked : nativeNetwork.ipAddrs p n = ok before) {cidr : Cidr}
    (six : ¬ IsIpv4 cidr.address) (new : ∀ old ∈ before.val, old.address ≠ cidr.address) : Unusable next cidr.address := by
  have after := standing_next standing ran
  refine unusable_of_lacks after (any_ip_kept standing ran off) ?_
  have absent : ¬ HoldsNow n.iface.core.cx.addressing cidr.address := fun here =>
    have ⟨old, inside, is⟩ := (holdsNow_iff standing asked).mp here
    new old inside is
  obtain ⟨_, _, _, _, _, _, stood⟩ := standing
  obtain ⟨_, _, _, _, _, _, stood'⟩ := after
  generalize cidr.address = address at six absent ⊢
  cases address with
  | V4 => exact absurd trivial six
  | V6 a =>
    have untried := set_ip_addrs_untried stood.with_.reached (stood.with_.reached.lower.medium.symm.trans tests.1) absent
      (took_addrs ran)
    exact untried_lacks stood'.with_.reached stood'.with_.holds.ip
      (stood'.assigned (stood'.with_.reached.lower.medium.symm.trans untried.ethernet)) untried

#print axioms addresses_tested

end NetAccept
