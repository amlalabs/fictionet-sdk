module

public import FictionetLayerTcp.Groups.memory_Memory
public import FictionetLayerTcp.Groups.RESETS
public import StorageLaws

@[expose] public section

/-! # The slice laws of `net`'s TCP reset queue

`net`'s TCP arena (`net/src/socket/tcp/rows.rs`, `TcpArena`) keeps the resets
it owes in `[Owed; RESETS]` and views them through the array's own `AsRef`
and `AsMut`. Such a memory meets the slice laws the open-API top theorems
take as `tOwed`.
-/

open Aeneas Aeneas.Std Result

namespace NetTop

/-- A TCP memory whose reset queue is `[Owed; RESETS]`, viewed through the
array's own `AsRef` and `AsMut`, meets `SliceLawful` for it. -/
theorem tcp_owed_array_lawful {M Bf Rn Rw : Type}
    (tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw
      (Std.Array fictionet_layer_tcp.Owed fictionet_layer_tcp.RESETS))
    (href : tmem.coreconvertAsRefSelf_OwedSliceOwedInst =
      Std.Array.Insts.CoreConvertAsRefSlice _ _)
    (hmut : tmem.coreconvertAsMutSelf_OwedSliceOwedInst =
      Std.Array.Insts.CoreConvertAsMutSlice _ _) :
    Machines.Storage.SliceLawful tmem.coreconvertAsRefSelf_OwedSliceOwedInst
      tmem.coreconvertAsMutSelf_OwedSliceOwedInst := by
  rw [href, hmut]
  exact Machines.Storage.sliceLawful_array _ _

end NetTop
