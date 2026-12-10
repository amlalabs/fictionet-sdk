import FictionetLayerTcp.Groups.Tcp_choose_rows_cold_loop

/-! Read one iteration of `Tcp.choose_rows_cold_loop` through its translation. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem Tcp.choose_rows_cold_loop_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (now : Std.U64) (count : Std.Usize) («at» : Std.Usize) (seen : Std.Usize) :
    fictionet_layer_tcp.Tcp.choose_rows_cold_loop memoryMemoryInst self now count «at» seen =
      ((do
      if seen < count
      then
        let (o, self1) ← Tcp.offer memoryMemoryInst self «at» now
        match o with
        | none =>
          let seen1 ← seen + 1#usize
          let at1 ← «at» + 1#usize
          if at1 = count
          then
            Tcp.choose_rows_cold_loop memoryMemoryInst self1 now count 0#usize
              seen1
          else Tcp.choose_rows_cold_loop memoryMemoryInst self1 now count at1 seen1
        | some len =>
          match self1.prepared with
          | Prepared.Nothing => ok (none, self1)
          | Prepared.Reset =>
            let (o1, self2) ←
              Tcp.offer memoryMemoryInst
                { self1 with prepared := Prepared.Nothing } «at» now
            match o1 with
            | none =>
              let seen1 ← seen + 1#usize
              let at1 ← «at» + 1#usize
              if at1 = count
              then
                Tcp.choose_rows_cold_loop memoryMemoryInst self2 now count 0#usize
                  seen1
              else
                Tcp.choose_rows_cold_loop memoryMemoryInst self2 now count at1
                  seen1
            | some len1 =>
              match self2.prepared with
              | Prepared.Nothing =>
                let seen1 ← seen + 1#usize
                let at1 ← «at» + 1#usize
                if at1 = count
                then
                  Tcp.choose_rows_cold_loop memoryMemoryInst self2 now count
                    0#usize seen1
                else
                  Tcp.choose_rows_cold_loop memoryMemoryInst self2 now count at1
                    seen1
              | Prepared.Reset =>
                let seen1 ← seen + 1#usize
                let at1 ← «at» + 1#usize
                if at1 = count
                then
                  Tcp.choose_rows_cold_loop memoryMemoryInst
                    { self2 with prepared := Prepared.Nothing } now count 0#usize
                    seen1
                else
                  Tcp.choose_rows_cold_loop memoryMemoryInst
                    { self2 with prepared := Prepared.Nothing } now count at1 seen1
              | Prepared.Row row => ok (some (row, len1), self2)
          | Prepared.Row row => ok (some (row, len), self1)
      else ok (none, self)
      ) : Result ((Option (Std.Usize × Std.Usize)) × (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed))) := fictionet_layer_tcp.Tcp.choose_rows_cold_loop.eq_def memoryMemoryInst self now count «at» seen

end TcpEffect
