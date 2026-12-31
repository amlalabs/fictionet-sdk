import NetProofs.Lemmas.Calls.Stands
import NetProofs.Top.Network.Lists
import StackProofs.Top.Accept.GivenHeld
import StackProofs.Top.Glue.PollPublicPollJoinCalls

/-! # What a list of addresses that was taken leaves

The call is one of the stack's (`took_addrs`). The program reads the list it gave, and no record of the link waits
for IP. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll StackAccept NetCalls

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {n next : NetOf p} {cidrs : Slice Cidr}

/-- The stack's own call that took the list. -/
theorem took_addrs (ran : nativeNetwork.setIpAddrs p n cidrs = ok (.Ok (), next)) :
    iface.InterfaceOf.set_ip_addrs p.link.mem p.ip.mem p.tcp p.udp n.iface.core cidrs n.sockets =
      ok (true, next.iface.core, next.sockets) := by
  obtain ⟨⟨taken, core, sockets⟩, set, rest⟩ := Library.bind_ok_inv ((set_ip_addrs_eq n cidrs).symm.trans ran)
  obtain ⟨answer, rfl⟩ := Library.ok_pair_inj rest
  cases taken with
  | true => exact set
  | false => cases answer

/-- `AddressesMeetTheirUse.shown` for the call that runs. -/
theorem addresses_shown (ran : nativeNetwork.setIpAddrs p n cidrs = ok (.Ok (), next)) :
    ∃ shown, nativeNetwork.ipAddrs p next = ok shown ∧ shown.val = cidrs.val := by
  obtain ⟨shown, asked, held⟩ := StackEffect.interface_ip_addrs_reads next.iface.core
  exact ⟨shown, asked, held.trans (set_ip_addrs_lists (took_addrs ran)).1⟩

/-- `AddressesMeetTheirUse.told` for the call that runs. -/
theorem addresses_told (standing : Standing n) (ran : nativeNetwork.setIpAddrs p n cidrs = ok (.Ok (), next)) :
    next.iface.core.stack.link.owed_up_len = 0#usize := by
  obtain ⟨_, _, _, _, dev, _, stood⟩ := standing
  obtain ⟨_, gives, ⟨no, -⟩ | ⟨-, tells⟩⟩ := StackEffect.set_ip_addrs_ran (took_addrs ran)
  · cases no
  obtain ⟨_, there⟩ := stood.with_.reached.given gives
  obtain ⟨_, _, _, _, _, ⟨⟨-, ⟨-, empty⟩, -⟩, -⟩, _⟩ := public_told_ran (public_poll_step_laws p) there tells
  exact empty

#print axioms took_addrs
#print axioms addresses_shown
#print axioms addresses_told

end NetAccept
