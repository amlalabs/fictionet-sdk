import IpLayer.Top.AddressesTaken
import NetProofs.Lemmas.Calls.Live
import NetProofs.Top.Network.Lists
import StackProofs.Top.Accept.GivenAsked
import StackProofs.Top.Glue.PollNativeConfigureRefusedAddresses

/-! # Which lists `set_ip_addrs` takes

It refuses a list that does not fit (`addresses_fit`) and takes one that fits, of addresses a host may have
(`addresses_taken`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

section
open Classical

/-- The stack is given as many IPv4 addresses as the list has. -/
private theorem fours_count (cidrs : List Cidr) :
    (IpGiven.fours cidrs).length = (cidrs.filter fun c => IsIpv4 c.address).length := by
  rw [IpGiven.fours, List.length_filterMap_eq_countP, ← List.countP_eq_length_filter]
  exact List.countP_congr fun c _ => by rw [decide_eq_true_iff]; obtain ⟨_ | _, _⟩ := c <;> simp [IsIpv4]

private theorem sixes_count (cidrs : List Cidr) :
    (IpGiven.sixes cidrs).length = (cidrs.filter fun c => ¬ IsIpv4 c.address).length := by
  rw [IpGiven.sixes, List.length_filterMap_eq_countP, ← List.countP_eq_length_filter]
  exact List.countP_congr fun c _ => by obtain ⟨_ | _, _⟩ := c <;> simp [IsIpv4]

end

variable {p : PublicProfile} {n : NetOf p} {cidrs : Slice Cidr}

/-- A list of eight addresses or fewer is split by family, and fits when the stack has room for both parts. -/
private theorem fits_iff (short : cidrs.length ≤ 8) :
    ∃ addrs v4 n4 v6 n6, fictionet_layer_ip.given.GivenAddrs.of cidrs = ok (some addrs) ∧
      fictionet_layer_ip.given.GivenAddrs.split addrs = ok (v4, n4, v6, n6) ∧ addrs.list = cidrs.val ∧
      (ListFits n cidrs ↔ n4.val ≤ 4 ∧ n6.val ≤ 4 ∧ (0 < n6.val → 1280 ≤ n.iface.core.stack.link.device_mtu.val)) := by
  obtain ⟨addrs, listed, -, held⟩ := (IpGiven.given_addrs_of_spec cidrs).2 short
  obtain ⟨v4, n4, v6, n6, split, -, -, count4, -, -, count6⟩ := IpGiven.given_addrs_split_spec addrs
  rw [held, fours_count] at count4
  rw [held, sixes_count] at count6
  refine ⟨addrs, v4, n4, v6, n6, listed, split, held, ?_⟩
  unfold ListFits
  rw [count4, count6, List.length_pos_iff_exists_mem]
  simp [short]

/-- `AddressesMeetTheirUse.fits` for the call that runs. -/
theorem addresses_fit (past : ¬ ListFits n cidrs) : nativeNetwork.setIpAddrs p n cidrs = ok (.Err (), n) := by
  by_cases long : 8 < cidrs.length
  · exact addrs_not_given (set_ip_addrs_of_none ((IpGiven.given_addrs_of_spec cidrs).1 long))
  obtain ⟨_, _, _, _, _, listed, split, -, fits⟩ := fits_iff (n := n) (Nat.le_of_not_lt long)
  exact addrs_not_given (set_ip_addrs_of_refused listed split (by rw [fits] at past; omega))

/-- `AddressesMeetTheirUse.taken` for the call that runs. -/
theorem addresses_taken (set : AddressesSet p) (reached : Reached n) (fits : ListFits n cidrs) (may : HostMayHold cidrs) :
    ∃ next, nativeNetwork.setIpAddrs p n cidrs = ok (.Ok (), next) := by
  obtain ⟨dev, live⟩ := reached.live
  obtain ⟨answer, core, sockets, ran⟩ := live.returns (.setIpAddrs cidrs) rfl set
  replace ran : iface.InterfaceOf.set_ip_addrs p.link.mem p.ip.mem p.tcp p.udp n.iface.core cidrs n.sockets =
    ok (answer, core, sockets) := ran
  cases answer with
  | true => exact ⟨{ iface := { core }, sockets }, (set_ip_addrs_eq n cidrs).trans (by rw [ran, Std.bind_ok]; rfl)⟩
  | false =>
    exfalso
    obtain ⟨_, _, _, _, _, listed, split, held, room⟩ := fits_iff (n := n) fits.1
    obtain ⟨_, gives, -⟩ := StackEffect.set_ip_addrs_ran ran
    rcases set_ip_addrs_made gives with
      ⟨refused, -, -⟩ | ⟨_, _, _, _, _, _, _, listed', split', -, -, ⟨-, no, -⟩ | ⟨-, configured⟩, -⟩
    · exact refused.not_taken listed split (room.mp fits)
    · cases no
    · cases Library.ok_inj (listed'.symm.trans listed)
      cases Library.ok_inj (split'.symm.trans split)
      obtain ⟨_, configured, -⟩ := StackEffect.iface_configure_context configured
      obtain ⟨asked4, asked6, four, six, no⟩ := native_configure_tested configured
      obtain ⟨fours, sixes⟩ := StackAccept.split_takes split
      rw [fours, held] at four
      rw [sixes, held] at six
      obtain ⟨interface4, unicast6, prefix4, prefix6, limited4⟩ := may n.iface.core.stack.ip.host.config [] []
      cases (IpLayerHost.addrs_valid_taken no n.iface.core.stack.ip.host.config (IpGiven.sixes cidrs.val) [] []).2
        (by rw [four, six]; exact ⟨interface4, unicast6, prefix4, prefix6, limited4⟩)

#print axioms addresses_fit
#print axioms addresses_taken

end NetAccept
