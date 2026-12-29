import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollConfiguredPublicApplicationsStorage
import StackProofs.Top.Glue.PollInterfaceConstructor

/-! # Arenas of 1,024 bytes are refused by `InterfaceOf.new` -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim

set_option autoImplicit false

open LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}

namespace StackGlue.Poll

section ConcreteCompileTimeApplications

variable {D : Type} {driver : device.Device D}

/-- With 1,024 bytes in each IP arena, no device can yield a successful
`InterfaceOf.new`. The reassembly arena cannot meet the IPv4 minimum. -/
theorem compile_time_applications_small_arenas_rejected
    (address : Option (Std.Array U8 6#usize)) (sources : fictionet_layer_link.Sources)
    (ports : fictionet_core.entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (dev dev' : D) (now : time.Instant)
    (s : ifaceOn! lm 1024#usize 1024#usize) :
    iface.InterfaceOf.new 1024#usize 1024#usize lm.mem driver arenas address sources ports ipv4Ids dev now ≠ ok (some s, dev') := by
  intro made
  obtain ⟨_, _, suits, _⟩ := interface_new_some made
  have least := suits.room.reassembled
  have data : StackDifftest.arenaData 1024#usize 1024#usize = 112 := by decide
  omega

end ConcreteCompileTimeApplications

end StackGlue.Poll
