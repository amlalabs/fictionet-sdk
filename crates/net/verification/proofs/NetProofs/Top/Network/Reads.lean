import NetProofs.Acceptance.NetworkCalls

/-! # The reads of an interface are the stack's

`InterfaceReadsMeet` for the calls that run. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace NetAccept

theorem interface_reads_meet : InterfaceReadsMeet nativeNetwork where
  hasGroup p A names n group := by
    simp only [nativeNetwork, fictionet_net.net.Net.has_multicast_group, fictionet_net.iface.InterfaceOf.has_multicast_group]
    congr 1
    funext address
    cases address <;> simp only [lift, Std.bind_ok, number4, number6]
  hardwareAddr p n := by
    simp only [nativeNetwork, fictionet_net.net.Net.hardware_addr, fictionet_net.iface.InterfaceOf.hardware_addr]
    congr 1
    funext address
    cases address <;> rfl
  anyIp _ _ := rfl
  receiveLimit _ _ := rfl
  reassemblyTimeout _ _ := rfl
  udpMaxSizes _ _ _ _ _ := rfl
  sourceAddress _ _ _ := rfl

#print axioms interface_reads_meet

end NetAccept
