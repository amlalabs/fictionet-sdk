import FictionetLayerUdp.Groups.memory_Memory

/-! # The builder of `fictionet_layer_udp.memory.Memory`

The one place proofs and checks build a `Memory` from nothing
(the fields that matter as arguments, the rest defaulted), so a field the Rust
code adds changes this builder, not every proof. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpBuild

/-- A memory dictionary from its views of the queues, rows and addresses (no bootstrap mode by default). -/
@[simp] abbrev memoryDict
    {X M P R AD : Type}
    (coreconvertAsRefSelf_MetaSliceMetaInst : core.convert.AsRef M (Slice Meta))
    (coreconvertAsMutSelf_MetaSliceMetaInst : core.convert.AsMut M (Slice Meta))
    (coreconvertAsRefSelf_PayloadSliceU8Inst : core.convert.AsRef P (Slice U8))
    (coreconvertAsMutSelf_PayloadSliceU8Inst : core.convert.AsMut P (Slice U8))
    (fictionet_corelayerRowsSelf_RowsSocketInst : fictionet_core.layer.Rows R (Socket M P))
    (coreconvertAsRefSelf_AddressesAddressesInst : core.convert.AsRef AD memory.Addresses)
    (BOOTSTRAP : Result Bootstrap := ok Bootstrap.Off) :
    memory.Memory X M P R AD :=
  { BOOTSTRAP := BOOTSTRAP,
    coreconvertAsRefSelf_MetaSliceMetaInst := coreconvertAsRefSelf_MetaSliceMetaInst,
    coreconvertAsMutSelf_MetaSliceMetaInst := coreconvertAsMutSelf_MetaSliceMetaInst,
    coreconvertAsRefSelf_PayloadSliceU8Inst := coreconvertAsRefSelf_PayloadSliceU8Inst,
    coreconvertAsMutSelf_PayloadSliceU8Inst := coreconvertAsMutSelf_PayloadSliceU8Inst,
    fictionet_corelayerRowsSelf_RowsSocketInst := fictionet_corelayerRowsSelf_RowsSocketInst,
    coreconvertAsRefSelf_AddressesAddressesInst := coreconvertAsRefSelf_AddressesAddressesInst }

end UdpBuild
