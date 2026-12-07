import FictionetLayerTcp.Groups.Tcp_choose_len_loop0

/-! Read one iteration of `Tcp.choose_len_loop1` through its translation. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem Tcp.choose_len_loop1_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (now : Std.U64) (count : Std.Usize) («at» : Std.Usize) (seen : Std.Usize) :
    fictionet_layer_tcp.Tcp.choose_len_loop1 memoryMemoryInst self now count «at» seen =
      ((do
      if seen < count
      then
        let (o, self1) ← Tcp.offer memoryMemoryInst self «at» now
        match o with
        | none =>
          let seen1 ← seen + 1#usize
          let at1 ← «at» + 1#usize
          if at1 = count
          then Tcp.choose_len_loop1 memoryMemoryInst self1 now count 0#usize seen1
          else Tcp.choose_len_loop1 memoryMemoryInst self1 now count at1 seen1
        | some _ => ok (o, self1)
      else ok (none, { self with prepared := Prepared.Nothing })
      ) : Result ((Option Std.Usize) × (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed))) := fictionet_layer_tcp.Tcp.choose_len_loop1.eq_def memoryMemoryInst self now count «at» seen

end TcpEffect
