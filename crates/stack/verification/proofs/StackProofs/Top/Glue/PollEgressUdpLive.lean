import StackProofs.Top.Glue.PollEntryPrefix
import StackProofs.Top.Glue.PollCachedGuardsCore
import StackProofs.Top.Glue.PollUdpUnblocked
import UdpLayer.Effect.ResolutionFailure
import UdpLayer.Top.UnsendableDropped

/-! UDP report draining keeps the readable table and the scheduler's
empty-queue and reservation guards. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
variable {mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Udp" => fictionet_layer_udp.Udp UM U P Rows Addr
local notation "UdpSockets" => sockets.udp.UdpSockets UM UE U P Rows Addr

namespace PrefixUdp

theorem checked_source_keeps_tx {s next : fictionet_layer_udp.Socket U P}
    {s4 : U32} {s6 : U128} {addresses : Addr}
    (run : fictionet_layer_udp.Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst s s4 s6 addresses = ok next) :
    next.tx.len = s.tx.len := by
  unfold fictionet_layer_udp.Socket.check_source at run
  obtain ⟨⟨_, _, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨q, ran, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  unfold fictionet_layer_udp.Queue.check_sources at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  rfl

end PrefixUdp

end StackGlue.Poll
