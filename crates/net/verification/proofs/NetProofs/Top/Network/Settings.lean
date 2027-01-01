import NetProofs.Acceptance.NetworkCalls
import StackProofs.Effect.HardwareAddress
import StackProofs.Effect.InterfaceSettings
import StackProofs.Effect.SetReassemblyTimeout

/-! # The settings of a network are the stack's

`SettingsMeet` for the calls that run. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

/-- The setter is the stack's, whose answer the program gets. -/
private theorem set_hardware_addr_eq {p : PublicProfile} (n : NetOf p) (address : Option (Std.Array U8 6#usize)) :
    nativeNetwork.setHardwareAddr p n (hardware address) = (do
      let (taken, core) ← iface.settings.InterfaceOf.set_hardware_addr p.link.mem p.ip.mem n.iface.core address
      ok (accepted taken, withInterface n core)) := by
  cases address <;>
  · simp only [nativeNetwork, hardware, fictionet_net.net.Net.set_hardware_addr, fictionet_net.iface.InterfaceOf.set_hardware_addr,
      Std.bind_ok, Std.bind_assoc]
    congr 1
    funext ⟨taken, core⟩
    cases taken <;> simp [accepted, withInterface]

/-- The setter is the stack's, whose answer the program gets. -/
private theorem set_reassembly_timeout_eq {p : PublicProfile} (n : NetOf p) (timeout : core.time.Duration) :
    nativeNetwork.setReassemblyTimeout p n timeout = (do
      let (taken, core) ← iface.settings.InterfaceOf.set_reassembly_timeout p.link.mem p.ip.mem n.iface.core timeout
      ok (accepted taken, withInterface n core)) := by
  simp only [nativeNetwork, fictionet_net.net.Net.set_reassembly_timeout, fictionet_net.iface.InterfaceOf.set_reassembly_timeout,
    Std.bind_assoc]
  congr 1
  funext ⟨taken, core⟩
  cases taken <;> simp [accepted, withInterface]

/-- What the setter did: it took the time, or the time was zero and nothing changed. -/
private theorem set_reassembly_timeout_cases {p : PublicProfile} {n next : NetOf p} {timeout : core.time.Duration} {answer}
    (ran : nativeNetwork.setReassemblyTimeout p n timeout = ok (answer, next)) :
    answer = .Ok () ∧ ¬ (timeout.secs.val = 0 ∧ timeout.nanos.val = 0) ∨
      answer = .Err () ∧ (timeout.secs.val = 0 ∧ timeout.nanos.val = 0) ∧ next = n := by
  obtain ⟨⟨taken, core⟩, set, rest⟩ := Library.bind_ok_inv ((set_reassembly_timeout_eq n timeout).symm.trans ran)
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj rest
  obtain ⟨_, did, rfl⟩ := StackEffect.interface_set_reassembly_timeout_iff.1 set
  rcases StackEffect.set_reassembly_timeout_cases did with ⟨rfl, fits, -⟩ | ⟨rfl, fits, rfl⟩ <;>
    simp only [StackEffect.millis_val, ClockEnd.micros, RfcFormIpReading.reassemblyTimeoutOk, U64.max_eq,
      decide_eq_true_eq, decide_eq_false_iff_not] at fits
  · exact .inl ⟨rfl, by omega⟩
  · exact .inr ⟨rfl, by omega, rfl⟩

theorem settings_meet : SettingsMeet nativeNetwork where
  setHardwareAddr _ n address := set_hardware_addr_eq n address
  refusedHardware p n next address ran := by
    obtain ⟨given, rfl⟩ : ∃ given, address = hardware given := by
      cases address with
      | Ethernet octets => exact ⟨some octets, rfl⟩
      | Ip => exact ⟨none, rfl⟩
    obtain ⟨⟨taken, core⟩, set, rest⟩ := Library.bind_ok_inv ((set_hardware_addr_eq n given).symm.trans ran)
    obtain ⟨refused, rfl⟩ := Library.ok_pair_inj rest
    cases taken with
    | true => cases refused
    | false =>
      obtain ⟨_, same, rfl⟩ := StackEffect.interface_set_hardware_addr_iff.1 set
      rw [StackEffect.set_hardware_addr_refused same]
      rfl
  setAnyIp p n on := by
    simp only [nativeNetwork, fictionet_net.net.Net.set_any_ip, fictionet_net.iface.InterfaceOf.set_any_ip, Std.bind_assoc]
    congr 1
    funext ⟨core, sockets⟩
    simp
  setReceiveLimit p n limit := by
    simp only [nativeNetwork, fictionet_net.net.Net.set_receive_limit, fictionet_net.iface.InterfaceOf.set_receive_limit, Std.bind_assoc,
      Std.bind_ok, withInterface]
  setReassemblyTimeout _ n timeout := set_reassembly_timeout_eq n timeout
  refusesZero p n next timeout answer ran := by
    rcases set_reassembly_timeout_cases ran with ⟨rfl, some_⟩ | ⟨rfl, zero, -⟩
    · simp [some_]
    · simp [zero]
  refusedTimeout p n next timeout ran := by
    rcases set_reassembly_timeout_cases ran with ⟨no, -⟩ | ⟨-, -, same⟩
    · cases no
    · exact same
  learnNeighbor p n address link := by
    simp only [nativeNetwork, fictionet_net.net.Net.learn_neighbor, fictionet_net.iface.InterfaceOf.learn_neighbor,
      fictionet_net.core.net.ip_addr.Ipv4Addr.to_bits, Std.bind_ok, Std.bind_assoc]
    congr 1
    funext ⟨core, sockets⟩
    simp [withInterface]
  joinGroup p A names n group := by
    simp only [nativeNetwork, fictionet_net.net.Net.join_multicast_group, fictionet_net.iface.InterfaceOf.join_multicast_group,
      Std.bind_assoc]
    congr 1
    funext address
    cases address <;>
    · simp only [lift, Std.bind_ok, Std.bind_assoc, number4, number6]
      congr 1
      funext ⟨joined, core⟩
      cases joined <;> simp [accepted, withInterface]
  leaveGroup p A names n group := by
    simp only [nativeNetwork, fictionet_net.net.Net.leave_multicast_group, fictionet_net.iface.InterfaceOf.leave_multicast_group,
      Std.bind_assoc]
    congr 1
    funext address
    cases address <;>
    · simp only [lift, Std.bind_ok, Std.bind_assoc, number4, number6]
      congr 1
      funext ⟨had, core⟩
      cases had <;> simp [accepted, withInterface]

#print axioms settings_meet

end NetAccept
