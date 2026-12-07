import FictionetLayerTcp.Groups.Tcp_choose_len_loop0

/-! Read one iteration of `Tcp.choose_len_loop1` through its translation. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem Tcp.choose_len_loop1_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (now : Std.U64) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (count : Std.Usize) (start : Std.Usize) («at» : Std.Usize) :
    fictionet_layer_tcp.Tcp.choose_len_loop1 memoryMemoryInst now self count start «at» =
      ((do
      let (o, self1) ← Tcp.offer memoryMemoryInst self «at» now
      match o with
      | none =>
        let at1 ← «at» + 1#usize
        let at2 ← if at1 = count
                    then ok 0#usize
                    else ok at1
        if at2 = start
        then ok (none, { self1 with prepared := Prepared.Nothing })
        else Tcp.choose_len_loop1 memoryMemoryInst now self1 count start at2
      | some _ => ok (o, self1)
      ) : Result ((Option Std.Usize) × (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed))) := fictionet_layer_tcp.Tcp.choose_len_loop1.eq_def memoryMemoryInst now self count start «at»

end TcpEffect
