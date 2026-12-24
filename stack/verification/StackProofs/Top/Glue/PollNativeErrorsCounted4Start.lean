import StackProofs.Top.Glue.PollNativeErrorsCounted4
import StackProofs.Top.Glue.PollInitialIface

/-! # A stack as it is made has counted no IPv4 error -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

/-- The interface's constructor makes the limit on the rate of IPv4 errors anew. -/
theorem errorsCounted_of_iface_new {R MB : Usize} {D : Type} {driver : device.Device D}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB}
    (made : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (clock : Nat) : ErrorsCounted s.stack.ip.host.limit4 clock [] := by
  have f := iface_new_initial_facts driver address linkSources ports dev dev' now s made
  obtain ⟨_, _, _, _, _, _, limits, ip0, config, _, _, _, _, _, _, _, _, _, _, ipNew, configured, ipIs, _, _⟩ :=
    f.readback
  obtain ⟨_, after⟩ := (IpEffect.configured_effect (ipMem R MB) ip0 config).mp configured
  have newRun := IpEffect.ip_new_to_run (ipMem R MB) _ limits (StackEffect.stackIpArenas R MB) (some ip0) ipNew
  cases newRun with
  | @created layout _ _ _ _ _ _ _ _ hostNew _ hostIs _ _ _ _ =>
    obtain ⟨_, host⟩ := (IpEffect.host_new_effect _ _ _ _ _ _ _ _ _).mp hostNew
    refine .new ?_ clock
    rw [host.limitCall, ipIs]
    dsimp only
    rw [after.outEq]
    dsimp only [IpEffect.clearedHost]
    rw [hostIs]
    dsimp only
    rw [host.outEq]
    rfl

#print axioms errorsCounted_of_iface_new

end StackGlue.Poll
