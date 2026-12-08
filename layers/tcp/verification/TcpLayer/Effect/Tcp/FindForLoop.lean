import FictionetLayerTcp.Groups.Match

/-! Read one row of the search for a matching connection or listener. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem Tcp.find_for_loop_eq
  {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows
  : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (t : Clause0_Rows)
  (network : fictionet_proto_tcp.segment.Network) (source_port : Std.U16)
  (destination_port : Std.U16) (count : Std.Usize) (listener : Std.Usize)
  («at» : Std.Usize) :
    fictionet_layer_tcp.Tcp.find_for_with_loop false memoryMemoryInst t network source_port destination_port count listener «at» =
      ((do
      if «at» < count
      then
        let o ←
          memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
            t «at»
        match o with
        | none =>
          let at1 ← «at» + 1#usize
          Tcp.find_for_with_loop false memoryMemoryInst t network source_port destination_port
            count listener at1
        | some row =>
          let m ← matches_peer row network source_port destination_port
          match m with
          | Match.Connection => ok (some «at»)
          | Match.Listener =>
            let listener1 ← if listener = count
                              then ok «at»
                              else ok listener
            let at1 ← «at» + 1#usize
            Tcp.find_for_with_loop false memoryMemoryInst t network source_port
              destination_port count listener1 at1
          | Match.No =>
            let at1 ← «at» + 1#usize
            Tcp.find_for_with_loop false memoryMemoryInst t network source_port
              destination_port count listener at1
      else if listener < count
           then ok (some listener)
           else ok none
      ) : Result (Option Std.Usize)) := by
  conv_lhs => rw [fictionet_layer_tcp.Tcp.find_for_with_loop.eq_def]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rfl

end TcpEffect
