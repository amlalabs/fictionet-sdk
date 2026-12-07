import FictionetLayerTcp.Groups.Tcp_choose_len_loop0

/-! Read the result of `Tcp.choose_len` through its translation. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem Tcp.choose_len_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (now : Std.U64) :
    fictionet_layer_tcp.Tcp.choose_len memoryMemoryInst self now =
      ((do
      let now1 ← seq.clock_at now
      if (self.owed_len > 0#usize) || (self.deferred_mask != 0#u8)
      then
        let (eff, self1) ← Tcp.step_clock memoryMemoryInst self now1
        let self2 ←
          if self1.deferred_mask != 0#u8
          then Tcp.maybe_clear_deferred memoryMemoryInst self1 eff
          else ok self1
        if self2.owed_len > 0#usize
        then
          let i ← lift (self2.deferred_mask &&& DEFERRED_OWED)
          if i != 0#u8
          then
            let (o, self3) ← Tcp.choose_rows_cold memoryMemoryInst self2 eff
            match o with
            | none =>
              let s ←
                memoryMemoryInst.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref
                  self3.owed
              let o1 ← Slice.index_usize s self3.owed_start
              if o1.ts_present
              then
                let i1 ← fictionet_proto_tcp.segment.FIXED_LEN + 12#usize
                ok (some i1, { self3 with prepared := Prepared.Reset })
              else
                ok (some fictionet_proto_tcp.segment.FIXED_LEN,
                  { self3 with prepared := Prepared.Reset })
            | some p =>
              let («at», len) := p
              ok (some len, { self3 with prepared := (Prepared.Row «at») })
          else
            let s ←
              memoryMemoryInst.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref
                self2.owed
            let o ← Slice.index_usize s self2.owed_start
            if o.ts_present
            then
              let i1 ← fictionet_proto_tcp.segment.FIXED_LEN + 12#usize
              ok (some i1, { self2 with prepared := Prepared.Reset })
            else
              ok (some fictionet_proto_tcp.segment.FIXED_LEN,
                { self2 with prepared := Prepared.Reset })
        else
          let count ←
            memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
              self2.rows
          if count > 0#usize
          then
            let start ← if self2.turn < count
                          then ok self2.turn
                          else ok 0#usize
            Tcp.choose_len_loop0 memoryMemoryInst now1 self2 count start start
          else ok (none, { self2 with prepared := Prepared.Nothing })
      else
        let count ←
          memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
            self.rows
        if count > 0#usize
        then
          let start ← if self.turn < count
                        then ok self.turn
                        else ok 0#usize
          Tcp.choose_len_loop1 memoryMemoryInst now1 self count start start
        else ok (none, { self with prepared := Prepared.Nothing })
      ) : Result ((Option Std.Usize) × (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed))) := rfl

end TcpEffect
