import FictionetLayerTcp.Groups.Tcp_owed_matches_ends_loop

/-! Read the result of `Tcp.owed_matches_ends` through its translation. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem Tcp.owed_matches_ends_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (ends : conn.Ends) :
    fictionet_layer_tcp.Tcp.owed_matches_ends memoryMemoryInst self ends =
      ((do
      let places ←
        memoryMemoryInst.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref self.owed
      let size := Slice.len places
      if size = 0#usize
      then ok false
      else
        let «at» ←
          if self.owed_start < size
          then ok self.owed_start
          else ok 0#usize
        let limit ← if self.owed_len < size
                      then ok self.owed_len
                      else ok size
        Tcp.owed_matches_ends_loop ends places size «at» 0#usize limit
      ) : Result Bool) := rfl

end TcpEffect
