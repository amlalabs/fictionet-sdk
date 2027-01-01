import StackProofs.Top.Glue.PollEntryUdpSizeReplay
import UdpLayer.Top.Form.Configured
import UdpLayer.Top.Form.PullProjection
import UdpLayer.Top.Form.RetainedProjects
import UdpLayer.Top.ResolutionDeferral

/-! The laws of UDP's rows, from the laws the storage gives. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ConfiguredSizeStep

variable {UM U P Rows Addr : Type}

private abbrev uRows (mem : memory.Memory UM U P Rows Addr) := mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Construct `RowsOk` from `RowsLawful` for UDP socket tables. -/
theorem udpRowsOkOfLawful {mem : memory.Memory UM U P Rows Addr}
    (hRows : RowsLawful (uRows mem)) : RowsOk (uRows mem) :=
  ⟨UdpLayerRfc.RowsLaw.of_chain _ ⟨hRows.1, hRows.2.1⟩, hRows.2.2.1, hRows.2.2.2⟩

end ConfiguredSizeStep

#print axioms udpRowsOkOfLawful
end StackGlue.Poll
