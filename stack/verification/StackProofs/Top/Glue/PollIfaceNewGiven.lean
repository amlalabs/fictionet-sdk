import StackProofs.Top.Glue.PollInitialIface

/-! # The IPv4 settings of a new interface

It holds no address and no route, and has room for four addresses and eight routes. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip

set_option autoImplicit false

namespace StackGlue.Poll

theorem iface_new_given4 {R MB : Usize} {D : Type} {driver : device.Device D} {address sources ports}
    {dev dev' : D} {now : time.Instant} {made : iface.InterfaceOf R MB}
    (ran : iface.InterfaceOf.new R MB driver address sources ports dev now = ok (some made, dev')) :
    made.stack.ip.host.v4_len = 0#usize ∧ made.stack.ip.host.routes4_len = 0#usize ∧
      made.stack.ip.host.config.gateway4 = 0#u32 ∧ made.stack.ip.host.address_limits.1 = 4#usize ∧
      made.stack.ip.host.route_limits.1 = 8#usize := by
  obtain ⟨_, _, _, _, _, _, limits, ip0, ipCfg, _, _, _, _, _, _, _, _, asked, _, ipNew, set, ipEq, _⟩ :=
    (iface_new_initial_facts _ _ _ _ _ _ _ _ ran).readback
  obtain ⟨_, configured⟩ := IpEffect.configured_to_run (StackEffect.Tx.ipMem R MB) ip0 ipCfg set
  obtain ⟨_, _, asked⟩ := Library.bind_ok_inv asked
  obtain ⟨_, _, asked⟩ := Library.bind_ok_inv asked
  unfold memory.Limits.new at asked
  cases Library.ok_inj asked
  cases (IpEffect.ip_new_effect (StackEffect.Tx.ipMem R MB) _ _ _ _).mp ipNew with
  | created _ laid _ _ hostNew _ hostEq _ =>
    obtain ⟨_, layout⟩ := IpEffect.layout_to_run _ _ laid
    obtain ⟨_, host⟩ := (IpEffect.host_new_effect (StackEffect.Tx.ipMem R MB) _ _ _ _ _ _ _ _).mp hostNew
    rw [ipEq, configured.outEq, hostEq, host.outEq]
    simp [IpEffect.clearedHost, IpEffect.hostNewState, initStackIpConfig, layout.addresses4Eq, layout.routes4Eq, ADDRESSES,
      routes.ROUTES]

#print axioms iface_new_given4

end StackGlue.Poll
